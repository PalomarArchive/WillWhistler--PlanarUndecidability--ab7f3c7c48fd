module

public import Undec.Network.TileAlgorithm
public import Undec.Core.Holant.Statement.FieldListProductProgram
public import Undec.Core.Holant.Bridge.ChallengeFieldArithmetic

/-! The tile evaluator with field-valued structural factors of variable size. -/

@[expose] public section

namespace Undec.TileAlgorithm

open Undec.Core.Holant
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Bridge.ClosedPortTableUniform
open TileRouting

set_option allowUnsafeReducibility true in
attribute [local reducible] Presentation.toHolant

variable {q : ℕ} {Γ : Type} {P : Presentation q} {L : Lettering q Γ} {selected : ℕ → Bool}

/-- Sources for the exact tile evaluator with arbitrary presented-field structural values. -/
structure VariableData (P : Presentation q) (L : Lettering q Γ) (selected : ℕ → Bool) where
  words : List (List ℕ)
  scalars : List P.K
  right : Program FlatRow P.K flatRowEncoding P.toHolant.bitEncoding
  switch_zero : ∀ label, selected label → scalars[label]?.getD 0 = 0
  tile : ∀ j : Fin P.denotation.left.length, ¬selected j.val →
    ∃ certificate : L.TileCertificate (P.denotation.left.get j),
      words[j.val]?.getD [] = List.ofFn (fun i => (certificate.letters i).val) ∧
      P.intoQbar (scalars[j.val]?.getD 0) = certificate.scalar
  right_correct : ∀ (e : ℕ) (r : Row e), r.ValidStructural P.denotation →
    ∀ a : Fin e → Fin q,
      P.intoQbar (right.run (r.label, r.ports.map fun j => (a j).val)) =
        (r.structuralTensor P.denotation).onLetters (fun j => L.letter (r.onPorts a j))

namespace VariableData

variable (data : VariableData P L selected)

private noncomputable def leftValues :
    Program (List FlatRow) (List P.K) (listBitEncoding flatRowEncoding)
      (listBitEncoding P.toHolant.bitEncoding) :=
  mapFramedList ((constantLookup P.toHolant.bitEncoding 0 data.scalars).comp
    (projectFirst natBitEncoding wordsEncoding))

private noncomputable def factors :
    Program (List FlatRow × List FlatRow) (List P.K) flatSidesEncoding
      (listBitEncoding P.toHolant.bitEncoding) :=
  let rows := listBitEncoding flatRowEncoding
  let left := data.leftValues.comp (projectFirst rows rows)
  let right := (mapFramedList data.right).comp (readStructural data.words)
  (appendFramedList P.toHolant.bitEncoding).comp (left.fanout right)

/-- Read the pinned letters and multiply the exact field-valued factors. -/
@[no_expose] noncomputable def evaluator :
    Program (PlaneInput P) P.K (inputBits P) P.toHolant.bitEncoding :=
  (P.toHolant.fieldListProduct.comp data.factors).comp (flatRows.comp (readCode P))

private theorem evaluator_run (input : PlaneInput P) :
    data.evaluator.run input =
      (input.val.left.map fun r => data.scalars[r.label]?.getD 0).prod *
      (((readStructural data.words).run (flatRows.run input.val.toHolant)).map data.right.run).prod := by
  let sides := flatRows.run input.val.toHolant
  change P.toHolant.fieldListProduct.run (data.factors.run sides) = _
  rw [P.toHolant.fieldListProduct_run]
  have shape : data.factors.run sides =
      (input.val.left.map fun r => data.scalars[r.label]?.getD 0) ++
        ((readStructural data.words).run sides).map data.right.run := by
    change (((input.val.left.map Row.toHolant).map flattenRow).map
      (fun r => data.scalars[r.1]?.getD 0)) ++ ((readStructural data.words).run sides).map data.right.run = _
    simp only [List.map_map, Function.comp_def, flattenRow, Row.toHolant]
  rw [shape, List.prod_append]

private theorem row_tile {e : ℕ} (r : Row e) (valid : r.Valid P.denotation.left) (active : ¬selected r.label) :
    ∃ certificate : L.TileCertificate (r.listedTensor P.denotation.left),
      data.words[r.label]?.getD [] = List.ofFn (fun i => (certificate.letters i).val) ∧
      P.intoQbar (data.scalars[r.label]?.getD 0) = certificate.scalar := by
  obtain ⟨label, arity⟩ := valid
  let j : Fin P.denotation.left.length := ⟨r.label, label⟩
  let legal (S : Signature Qbar q) := ∃ T : L.TileCertificate S,
    data.words[r.label]?.getD [] = List.ofFn (fun i => (T.letters i).val) ∧
    P.intoQbar (data.scalars[r.label]?.getD 0) = T.scalar
  change legal (r.listedTensor P.denotation.left)
  rw [r.listedTensor_eq P.denotation.left label arity]
  exact data.tile j active

/-- The variable-value evaluator computes the same networks as the exact presentation. -/
theorem evaluator_correct
    (vanishes : ∀ i, selected i → P.denotation.Vanishes i) (input : PlaneInput P) :
    data.evaluator.run input = holant P.palette input.val := by
  classical
  let c := input.val
  have network : c.IsNetwork P.denotation :=
    (Code.isNetwork_map_iff P.intoQbar P.palette c).mpr input.property
  have embed : P.intoQbar (holant P.palette c) = holant P.denotation c :=
    (holant_map P.intoQbar P.palette c).symm
  rw [data.evaluator_run]
  by_cases switch : ∃ r ∈ c.left, selected r.label
  · obtain ⟨r, hr, hs⟩ := switch
    have hz : holant P.denotation c = 0 := vanishes r.label hs c network ⟨r, hr, rfl⟩
    have resultZero : holant P.palette c = 0 := by
      apply P.intoQbar.injective
      rw [embed, hz, map_zero]
    have prodZero : (c.left.map fun r => data.scalars[r.label]?.getD 0).prod = 0 :=
      List.prod_eq_zero_iff.mpr (List.mem_map.mpr ⟨r, hr, data.switch_zero r.label hs⟩)
    change _ * _ = holant P.palette c
    rw [prodZero, zero_mul, resultZero]
  · have row (i : Fin c.left.length) : ∃ cert : L.TileCertificate ((c.left.get i).listedTensor P.denotation.left),
        data.words[(c.left.get i).label]?.getD [] = List.ofFn (fun j => (cert.letters j).val) ∧
        P.intoQbar (data.scalars[(c.left.get i).label]?.getD 0) = cert.scalar :=
      data.row_tile (c.left.get i) (network.2.1.1 _ (List.get_mem _ _))
        (fun yes => switch ⟨_, List.get_mem _ _, yes⟩)
    choose cert words scale using row
    let a := c.tileAssignment L P.denotation network.2.1 network.1 cert
    have prescribed (r : Row c.edgeCount) (hr : r ∈ c.left) :
        data.words[r.label]?.getD [] = List.ofFn (fun j => (r.onPorts a j).val) := by
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hr
      rw [c.tileAssignment_onPorts L P.denotation network.2.1 network.1 cert i]
      exact words i
    have right := readStructural_of_assignment P.denotation c network.2.1 network.1 data.words a prescribed
    apply P.intoQbar.injective
    change P.intoQbar ((c.left.map fun r => data.scalars[r.label]?.getD 0).prod *
      (((readStructural data.words).run (flatRows.run c.toHolant)).map
        (fun row => data.right.run row)).prod) = P.intoQbar (holant P.palette c)
    rw [right, embed, c.holant_eq_tileProduct L P.denotation network.2.1 network.1 cert, map_mul]
    simp only [map_list_prod, List.map_map, Function.comp_def]
    congr 1
    · rw [← Fin.prod_univ_fun_getElem c.left (fun r => P.intoQbar (data.scalars[r.label]?.getD 0))]
      exact Finset.prod_congr rfl fun i _ => scale i
    · congr 1
      exact List.map_congr_left fun r hr => data.right_correct _ r (network.2.1.2.1 r hr) a

include data in
/-- Assemble the exact evaluator in the public encoding. -/
theorem hasPolynomialTimeAlgorithm (vanishes : ∀ i, selected i → P.denotation.Vanishes i) :
    HasPolynomialTimeAlgorithm P := by
  let adapters := Bridge.presentationValueEncodingAdapters P.toHolant
  let exactProgram := data.evaluator.transport _ (data.evaluator_correct vanishes)
  let program := adapters.toStatementProgram.comp exactProgram
  have fromPublic : Nonempty (Turing.TM2ComputableInPolyTime (encodePlaneInput P)
      (inputBits P).encode (id : PlaneInput P → PlaneInput P)) :=
    ⟨Bridge.AlphabetMachine.bitizeOutputWitness (encodePlaneInput P) (encodePlaneInput_injective P)⟩
  have toPublic : Nonempty (Turing.TM2ComputableInPolyTime (Bridge.valueBitEncoding P.toHolant).encode
      (encodeValue P) (id : P.K → P.K)) :=
    ⟨Bridge.AlphabetDecodeMachine.unbitizeInputWitness (encodeValue P) (encodeValue_injective P)⟩
  have run : program.run = fun input => holant P.palette input.val := by
    funext input
    simp [program, exactProgram, Bridge.ValueEncodingAdapters.toStatementProgram]
  have composed := TM2OutputSize.comp_polytime_witnesses
    (TM2OutputSize.comp_polytime_witnesses fromPublic program.polytime) toPublic
  simpa only [HasPolynomialTimeAlgorithm, run, Function.comp_def, id_eq] using composed

end VariableData
end Undec.TileAlgorithm
