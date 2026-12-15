module

public import Undec.Network.FiniteEqualities
public import Undec.Network.PresentationHardness
public import Undec.Statement.Complexity
public import Undec.Core.Holant.Bridge.PaletteLabelTableHardness

/-! Moving a reduction from listed equality tensors to implicit equalities. -/

@[expose] public section

namespace Undec

open Undec.Core.Holant
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured

variable {d : ℕ}

/-- List a bounded collection of equality tensors in the same exact field. -/
def Presentation.listEqualities (P : Presentation d) (bound : ℕ) : Presentation d :=
  P.withPalette (P.palette.listEqualities bound)

private def unlistEqualityInput (P : Presentation d) (bound : ℕ) (implicit : P.palette.equalities = true)
    (input : PlaneInput (P.listEqualities bound)) : PlaneInput P :=
  ⟨input.val.unlistEqualities P.palette.right.length, (Code.unlistEqualities_results implicit input.property).1⟩

private def leftImages (P : Presentation d) : List ℕ := List.range P.palette.left.length

private def rightImages (P : Presentation d) (bound : ℕ) : List ℕ :=
  (List.range (P.palette.right.length + bound)).map (fun i => min i P.palette.right.length)

set_option backward.isDefEq.respectTransparency false in
private theorem raw_eq_unlist (P : Presentation d) (bound : ℕ) (input : PlaneInput (P.listEqualities bound)) :
    input.val.toHolant.mapLabels (Statement.numericImage (leftImages P))
        (Statement.numericImage (rightImages P bound)) =
      (input.val.unlistEqualities P.palette.right.length).toHolant := by
  have left (row : Row input.val.edgeCount) (mem : row ∈ input.val.left) :
      Statement.numericImage (leftImages P) row.label = row.label := by
    have label : row.label < P.palette.left.length := (input.property.2.1.1 row mem).1
    simp [Statement.numericImage, leftImages, label]
  have right (row : Row input.val.edgeCount) (mem : row ∈ input.val.right) :
      Statement.numericImage (rightImages P bound) row.label = min row.label P.palette.right.length := by
    have valid : row.Valid (P.palette.listEqualities bound).right :=
      (input.property.2.1.2.1 row mem).resolve_right (by simp [Presentation.listEqualities,
        Presentation.withPalette, Palette.listEqualities])
    have label : row.label < P.palette.right.length + bound := by
      simpa [Palette.listEqualities] using valid.1
    simp [Statement.numericImage, rightImages, label]
  simp only [Statement.RawCode.mapLabels, Code.toHolant, Code.unlistEqualities, Code.labelStructural,
    List.map_map]
  congr 1
  · apply List.map_congr_left
    intro row mem
    simp [Statement.Row.mapLabel, Row.toHolant, left row mem]
  · apply List.map_congr_left
    intro row mem
    simp [Statement.Row.mapLabel, Row.toHolant, right row mem]

private theorem unlistQueries_polytime (P : Presentation d) (bound : ℕ) (implicit : P.palette.equalities = true)
    {source : List Bool → ℕ} (R : TruthTableReduction (P.listEqualities bound) source) :
    Nonempty (Turing.TM2ComputableInPolyTime encodeBits (encodeList (encodePlaneInput P))
      (fun x => (R.queries x).map (unlistEqualityInput P bound implicit))) := by
  let sourceP := P.listEqualities bound
  let Q := sourceP.toHolant
  let equiv := planeInputHolantEquiv sourceP rfl
  let old (x : List Bool) : List (Statement.PlaneInput Q) := (R.queries x).map equiv
  let oldWord := Statement.encodePlaneInput Q
  have encodeEquiv (input : PlaneInput sourceP) : oldWord (equiv input) = encodePlaneInput sourceP input :=
    encodePlaneInput_holantEquiv sourceP rfl input
  have publicSource (x : List Bool) : Statement.encodeList oldWord (old x) =
      encodeList (encodePlaneInput sourceP) (R.queries x) := by
    simp only [old, Statement.encodeList, encodeList, List.flatMap_map, encodeEquiv]
  have initial : Nonempty (Turing.TM2ComputableInPolyTime encodeBits (Statement.encodeList oldWord) old) := by
    obtain ⟨machine⟩ := R.queriesPolynomialTime
    exact ⟨⟨machine.toTM2ComputableAux, machine.time, fun x => by
      rw [publicSource]; exact machine.outputsFun x⟩⟩
  obtain ⟨firstBound, sizeBound⟩ := R.queryLengthBound
  have firstLength (x : List Bool) : (Statement.encodeList oldWord (old x)).length ≤
      firstBound.eval (encodeBits x).length := by rw [publicSource]; exact sizeBound x
  have framed : Nonempty (Turing.TM2ComputableInPolyTime encodeBits
      (listBitEncoding (Bridge.planeInputBitEncoding Q)).encode old) := by
    have parse := Bridge.statementWrappedListToFramedPolynomialTime oldWord
      (Statement.encodePlaneInput_injective Q) (Bridge.wrapped_encodePlaneInput Q)
    simpa only [oldWord, Bridge.planeInputBitEncoding, Function.comp_def, id_eq] using
      tm2Polytime_comp_of_output_length initial parse firstBound firstLength
  let single := Bridge.rawCodeOfficialSerializerProgram.comp
    ((Bridge.fixedPaletteLabelRawProgram (leftImages P) (rightImages P bound)).comp
      (Bridge.erasePlaneInputProgram Q))
  let writer := mapFramedList single
  have writes (input : PlaneInput sourceP) :
      single.run (equiv input) = (unlistEqualityInput P bound implicit input).val.toHolant := by
    change (Bridge.fixedPaletteLabelRawProgram (leftImages P) (rightImages P bound)).run input.val.toHolant = _
    rw [Bridge.fixedPaletteLabelRawProgram_run, raw_eq_unlist P bound input]
    rfl
  let lastBits := Bridge.bitizedEncoding Statement.encodeRawCode Statement.encodeRawCode_injective
  have formatted : Nonempty (Turing.TM2ComputableInPolyTime encodeBits
      (Statement.encodeList Statement.encodeRawCode) (writer.run ∘ old)) := by
    have written := TM2OutputSize.comp_polytime_witnesses framed writer.polytime
    simpa only [Function.comp_def, id_eq] using TM2OutputSize.comp_polytime_witnesses written
      (Bridge.framedListToStatementPolynomialTime lastBits Statement.encodeRawCode (fun _ => rfl))
  have publicTarget (x : List Bool) : Statement.encodeList Statement.encodeRawCode ((writer.run ∘ old) x) =
      encodeList (encodePlaneInput P) ((R.queries x).map (unlistEqualityInput P bound implicit)) := by
    change Statement.encodeList Statement.encodeRawCode (((R.queries x).map equiv).map single.run) = _
    simp only [List.map_map, Function.comp_def, writes, Statement.encodeList, encodeList,
      List.flatMap_map, encodeRawCode_toHolant, encodePlaneInput]
    rfl
  obtain ⟨machine⟩ := formatted
  exact ⟨⟨machine.toTM2ComputableAux, machine.time, fun x => by
    rw [← publicTarget]; exact machine.outputsFun x⟩⟩

/-- A reduction using a finite list of equality arities also works with
implicit equalities, with exactly the same oracle values and recovery. -/
theorem TruthTableHard.of_listEqualities {P : Presentation d} {bound : ℕ}
    (hard : TruthTableHard (P.listEqualities bound)) (implicit : P.palette.equalities = true) :
    TruthTableHard P := by
  intro problem
  obtain ⟨R⟩ := hard problem
  let queries (x : List Bool) := (R.queries x).map (unlistEqualityInput P bound implicit)
  have answers (x : List Bool) : (queries x).map (fun q => holant P.palette q.val) =
      (R.queries x).map (fun q => holant (P.listEqualities bound).palette q.val) := by
    simp only [queries, List.map_map]
    apply List.map_congr_left
    intro input _
    exact (Code.unlistEqualities_results implicit input.property).2
  have write := unlistQueries_polytime P bound implicit R
  refine ⟨⟨queries, R.recover, write, R.recoveryPolynomialTime, ?_, ?_, ?_⟩⟩
  · obtain ⟨machine⟩ := write
    refine ⟨Polynomial.X + machine.time * Polynomial.C (TM2OutputSize.machinePushBudget machine.tm), fun x => ?_⟩
    simpa only [queries, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C]
      using TM2OutputSize.witness_output_length_le machine x
  · obtain ⟨bound, covers⟩ := R.responseLengthBound
    refine ⟨bound, fun x => ?_⟩
    rw [answers]
    exact covers x
  · intro x
    rw [answers]
    exact R.correct x

end Undec
