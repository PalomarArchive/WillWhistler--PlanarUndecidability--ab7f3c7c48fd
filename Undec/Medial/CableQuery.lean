module

public import Undec.Medial.CableValue
public import Undec.Medial.LoopHardness
public import Undec.Statement.Planarity
public import Undec.Core.Holant.Complexity.Structured.FramedListFlatten

/-! The physical query writer for the restricted two-state medial cables. -/

@[expose] public section

namespace Undec.Medial.RestrictedCables

open Undec.Core.Holant
open Undec.Core.Holant.Statement
open Undec.Core.Holant.Problem
open Undec.Core.Holant.Problem.PottsMedial
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Bridge
open Undec.Core.Holant.Reduction.Exact

private def numericCablePorts (side : Bool) (edge : ℕ) : List ℕ :=
  if side then [2 * edge + 1, 2 * edge] else [2 * edge, 2 * edge + 1]

private def numericCableRow (side : Bool) (row : NumericRow) : NumericRow :=
  (row.1, row.2.flatMap (numericCablePorts side))

private def numericCableCode (code : NumericCode) : NumericCode :=
  (2 * code.1, code.2.1.map (numericCableRow false), code.2.2.map (numericCableRow true))

private theorem numericCablePorts_agrees {n : ℕ} (side : Bool) (ports : List (Fin n)) :
    (cablePorts side ports).map Fin.val = (ports.map Fin.val).flatMap (numericCablePorts side) := by
  simp only [cablePorts, List.map_flatMap, List.flatMap_map, List.map_cons, List.map_nil]
  apply congrArg (fun f : Fin n → List ℕ => ports.flatMap f)
  funext e
  cases side <;> simp [numericCablePorts, port, Nat.add_comm]

private theorem numericCableCode_agrees (c : Undec.Code) :
    numericCableCode c.toHolant.toNumeric = (cableCode c).toHolant.toNumeric := by
  have hrow (side : Bool) (r : Undec.Row c.edgeCount) :
      numericCableRow side r.toHolant.toNumeric =
        (⟨r.label, cablePorts side r.ports⟩ : Undec.Row (c.edgeCount * 2)).toHolant.toNumeric := by
    exact Prod.ext rfl (numericCablePorts_agrees side r.ports).symm
  simp only [numericCableCode, Undec.Code.toHolant, RawCode.toNumeric, cableCode,
    List.map_map, Function.comp_def]
  rw [Nat.mul_comm 2 c.edgeCount]
  exact congrArg₂ (fun l r => (c.edgeCount * 2, l, r))
    (List.map_congr_left fun r _ => hrow false r) (List.map_congr_left fun r _ => hrow true r)

private abbrev N := natBitEncoding
private abbrev Ports := listBitEncoding N
private abbrev Rows := listBitEncoding numericRowBitEncoding

private noncomputable def cablePortsProgram (side : Bool) : Program ℕ (List ℕ) N Ports :=
  let twice := Potts.numericDoubleProgram
  let next := add.comp (twice.fanout (constant N N 1))
  Potts.numericPairPortsProgram.comp (if side then next.fanout twice else twice.fanout next)

private theorem cablePortsProgram_run (side : Bool) (edge : ℕ) :
    (cablePortsProgram side).run edge = numericCablePorts side edge := by
  cases side <;> simp [cablePortsProgram, numericCablePorts, Potts.numericPairPortsProgram,
    Potts.numericDoubleProgram, two_mul]

private noncomputable def cableRowProgram (side : Bool) :
    Program NumericRow NumericRow numericRowBitEncoding numericRowBitEncoding :=
  (projectFirst N Ports).fanout
    ((flattenFramedList N).comp ((mapFramedList (cablePortsProgram side)).comp (projectSecond N Ports)))

private theorem cableRowProgram_run (side : Bool) (row : NumericRow) :
    (cableRowProgram side).run row = numericCableRow side row := by
  have hp : (cablePortsProgram side).run = numericCablePorts side := funext (cablePortsProgram_run side)
  simp [cableRowProgram, numericCableRow, hp, List.flatMap_def]

private noncomputable def cableCodeProgram :
    Program NumericCode NumericCode numericCodeBitEncoding numericCodeBitEncoding :=
  (Potts.numericDoubleProgram.comp (projectFirst N (prodBitEncoding Rows Rows))).fanout
    (((mapFramedList (cableRowProgram false)).parallel (mapFramedList (cableRowProgram true))).comp
      (projectSecond N (prodBitEncoding Rows Rows)))

private theorem cableCodeProgram_run (code : NumericCode) :
    cableCodeProgram.run code = numericCableCode code := by
  have hr (side : Bool) : (cableRowProgram side).run = numericCableRow side := funext (cableRowProgram_run side)
  change ((Potts.numericDoubleProgram).run code.1,
    code.2.1.map (cableRowProgram false).run, code.2.2.map (cableRowProgram true).run) = _
  simp [numericCableCode, hr, Potts.numericDoubleProgram, two_mul]

local notation:max "logicalPalette" K:arg =>
  Undec.Palette.mk [logicalPayload K] [Undec.equality K 2 2] false

private noncomputable def logicalPresentation (P : Statement.Presentation 2) : Statement.Presentation 2 :=
  P.withPalette (logicalPalette P.K).toHolant

/-- The actual four-cable payload and junction over the input presentation's coefficient field. -/
noncomputable def fixedPresentation (P : Statement.Presentation 2) : Statement.Presentation 2 :=
  P.withPalette (cablePalette (logicalPalette P.K)).toHolant

@[simp] theorem fixedPresentation_left (P : Statement.Presentation 2) :
    (fixedPresentation P).palette.left = [(payload P.K).toHolant] := rfl

@[simp] theorem fixedPresentation_right (P : Statement.Presentation 2) :
    (fixedPresentation P).palette.right = [(junction P.K).toHolant] := rfl

private noncomputable def labels (P : Statement.Presentation 2) : RowLabels (logicalPresentation P) 1 where
  positiveWidth := Nat.zero_lt_one
  siteLabel := ⟨0, Nat.zero_lt_one⟩
  turnLabel := ⟨0, Nat.zero_lt_one⟩
  siteArity := rfl
  turnArity := rfl

private theorem tables (P : Statement.Presentation 2) : RowTables (labels P) 1 1 where
  siteTable a := Undec.Medial.equalityLoopTensor_table a
  turnTable a := by
    change (if ∀ i j : Fin 2, a i = a j then (1 : P.K) else 0) = _
    have h : (∀ i j : Fin 2, a i = a j) ↔ a 0 = a 1 := by
      refine ⟨fun h => h 0 1, ?_⟩
      intro e i j
      fin_cases i <;> fin_cases j <;> simp [e]
    by_cases he : a 0 = a 1
    · exact (ite_eq_left (h.mpr he)).trans (ite_eq_left he).symm
    · exact (ite_eq_right (he ∘ h.mp)).trans (ite_eq_right he).symm

private noncomputable def logicalCode (P : Statement.Presentation 2) (input : PlanarPottsInput) : Undec.Code :=
  Undec.Code.ofHolant (weightedQuery (tables P) input).val

private theorem logicalCode_wellFormed (P : Statement.Presentation 2) (input : PlanarPottsInput) :
    (logicalCode P input).WellFormed (logicalPalette P.K) := by
  apply ((logicalCode P input).wellFormed_toHolant_iff rfl rfl).mp
  exact (Undec.Code.toHolant_ofHolant (weightedQuery (tables P) input).val).symm ▸
    (weightedQuery (tables P) input).property.1

private theorem logicalCode_isPlane (P : Statement.Presentation 2) (input : PlanarPottsInput) :
    (logicalCode P input).IsPlane := by
  apply ((logicalCode P input).isPlane_toHolant_iff rfl).mp
  exact (Undec.Code.toHolant_ofHolant (weightedQuery (tables P) input).val).symm ▸
    (weightedQuery (tables P) input).property.2

/-- The width-one logical medial query, written with two physical strands per edge. -/
@[no_expose]
noncomputable def query (P : Statement.Presentation 2) (input : PlanarPottsInput) :
    Statement.PlaneInput (fixedPresentation P) := by
  let c := logicalCode P input
  let t := cableCode c
  have ht : t.legs = [] := cableCode_closed c rfl
  have hc := logicalCode_wellFormed P input
  have hw := cableCode_wellFormed c hc rfl false (fun i => Fin.elim0 i)
  exact ⟨t.toHolant, (t.wellFormed_toHolant_iff ht rfl).mpr hw,
    (t.isPlane_toHolant_iff ht).mpr (cableCode_isPlane c hc (logicalCode_isPlane P input) hw)⟩

/-- The written physical query has the width-one value on the two permitted cable states. -/
theorem query_value (P : Statement.Presentation 2) (input : PlanarPottsInput) :
    (2 : (fixedPresentation P).K) ^ input.val.vertexCount *
        Statement.holant (fixedPresentation P).palette (query P input).val =
      planarPottsQPointValue P.K 4 2 input := by
  let c := logicalCode P input
  let t := cableCode c
  let source := weightedQuery (tables P) input
  have hv : Statement.holant (fixedPresentation P).palette (query P input).val =
      Statement.holant (logicalPresentation P).palette source.val := by
    have hphysical : Statement.holant (fixedPresentation P).palette (query P input).val =
        Undec.holant (cablePalette (logicalPalette P.K)) t :=
      Undec.holant_toHolant (p := cablePalette (logicalPalette P.K)) rfl t
    have hlogical : Statement.holant (logicalPresentation P).palette c.toHolant =
        Undec.holant (logicalPalette P.K) c := Undec.holant_toHolant (p := logicalPalette P.K) rfl c
    have hsource : c.toHolant = source.val := Undec.Code.toHolant_ofHolant source.val
    have hsame := cableCode_holant c (logicalPalette P.K) (logicalCode_wellFormed P input) rfl rfl
    exact hphysical.trans (hsame.trans (hlogical.symm.trans
      (congrArg (Statement.holant (logicalPresentation P).palette) hsource)))
  exact (congrArg ((2 : P.K) ^ input.val.vertexCount * ·) hv).trans (loopQuery_value (tables P) input)

private noncomputable def queryWriter :
    Program PlanarPottsInput (List Alphabet) pottsInputBitEncoding alphabetWordBitEncoding :=
  numericRawCodeSerializerProgram.comp (cableCodeProgram.comp (sourceCodeProgram 1 0 0))

private theorem queryWriter_run (P : Statement.Presentation 2) (input : PlanarPottsInput) :
    queryWriter.run input = Statement.encodePlaneInput (fixedPresentation P) (query P input) := by
  have hsource : (sourceCodeProgram 1 0 0).run input = (logicalCode P input).toHolant.toNumeric := by
    rw [logicalCode, Undec.Code.toHolant_ofHolant]
    exact sourceCodeProgram_eq_officialNumeric (fixedMedialPresentation P 1) 1
      (fixedMedialResources P 1 Nat.zero_lt_one) input
  have hwriter : (cableCodeProgram.comp (sourceCodeProgram 1 0 0)).run input = (query P input).val.toNumeric := by
    rw [Program.comp_run, cableCodeProgram_run, hsource]
    exact numericCableCode_agrees (logicalCode P input)
  change numericRawCodeStatementWord ((cableCodeProgram.comp (sourceCodeProgram 1 0 0)).run input) = _
  exact (congrArg numericRawCodeStatementWord hwriter).trans
    (numericRawCodeStatementWord_toNumeric (query P input).val)

/-- The standard TM2 writes the singleton physical query in the public code encoding. -/
theorem query_singleton_polytime (P : Statement.Presentation 2) :
    Nonempty (Turing.TM2ComputableInPolyTime encodePlanarPottsInput
      (Statement.encodeList (Statement.encodePlaneInput (fixedPresentation P))) (fun input => [query P input])) := by
  let Q := fixedPresentation P
  have hbit : PolytimeComputable pottsInputBitEncoding (planeInputBitEncoding Q) (query P) := by
    apply PolytimeComputable.transport_encoding (inputMap := id) (function := query P) (raw := queryWriter.polytime)
    · intro input
      rfl
    · intro input
      exact congrArg encodeAlphabetWord (queryWriter_run P input)
  have hsource : Nonempty (Turing.TM2ComputableInPolyTime encodePlanarPottsInput
      pottsInputBitEncoding.encode (id : PlanarPottsInput → PlanarPottsInput)) :=
    ⟨AlphabetMachine.bitizeOutputWitness encodePlanarPottsInput encodePlanarPottsInput_injective⟩
  have hplane := TM2OutputSize.comp_polytime_witnesses hsource hbit
  have hframed := TM2OutputSize.comp_polytime_witnesses hplane (singletonFramedList (planeInputBitEncoding Q)).polytime
  have hpublic := TM2OutputSize.comp_polytime_witnesses hframed
    (framedListToStatementPolynomialTime (planeInputBitEncoding Q) (Statement.encodePlaneInput Q) (fun _ => rfl))
  simpa only [singletonFramedList_run, Function.comp_def, id_eq] using hpublic

/-- The query and response cost bounds use the actual physical code and the fixed coefficient field. -/
noncomputable def encodedFiniteQuery (P : Statement.Presentation 2) :
    EncodedFiniteQuery encodePlanarPottsInput (Statement.encodeValue (fixedPresentation P))
      (Statement.encodePlaneInput (fixedPresentation P)) (Statement.encodeValue (fixedPresentation P))
      (planarPottsQPointValue P.K 4 2) (planarHolantTarget (fixedPresentation P)) where
  toFiniteQuery := {
    queries := fun input => [query P input]
    recover := fun input answers => (2 : (fixedPresentation P).K) ^ input.val.vertexCount * answers[0]?.getD 0
    correct := by
      intro input
      change (2 : (fixedPresentation P).K) ^ input.val.vertexCount *
        Statement.holant (fixedPresentation P).palette (query P input).val = _
      exact query_value P input }
  queriesPolynomialTime := query_singleton_polytime P
  recoveryPolynomialTime := loopRecovery_polytime (fixedPresentation P)
  queryLengthBound := by
    obtain ⟨machine⟩ := query_singleton_polytime P
    refine ⟨Polynomial.X + machine.time * Polynomial.C (TM2OutputSize.machinePushBudget machine.tm), ?_⟩
    intro input
    simpa only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C] using
      TM2OutputSize.witness_output_length_le machine input
  responseLengthBound := by
    obtain ⟨machine⟩ := query_singleton_polytime P
    let Q := fixedPresentation P
    let bound := Polynomial.X + machine.time * Polynomial.C (TM2OutputSize.machinePushBudget machine.tm)
    refine ⟨Polynomial.C Q.responseFactor * bound, fun input => ?_⟩
    change (Statement.encodeList (Statement.encodeValue Q)
      ([query P input].map (fun q => Statement.holant Q.palette q.val))).length ≤ _
    rw [Polynomial.eval_mul, Polynomial.eval_C]
    exact (Q.responseList_length_le [query P input]).trans
      (Nat.mul_le_mul_left _ (by
        simpa only [bound, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C] using
          TM2OutputSize.witness_output_length_le machine input))

/-- Compose the physical cable-query writer with the fixed planar Potts reduction. -/
theorem fixed_isSharpPHard (P : Statement.Presentation 2) : Statement.IsSharpPHard (fixedPresentation P) := by
  let Q := fixedPresentation P
  intro problem
  obtain ⟨initial⟩ := planarPartitionLoopPottsPointSharpPComplete_retarget Q 2 (le_refl 2) problem
  have queryReduction := EncodedFiniteQuery.comp initial (encodedFiniteQuery P)
    Statement.encodeBits_injective encodePlanarPottsInput_injective (Statement.encodePlaneInput_injective Q)
    Statement.encodeNat_injective (Statement.encodeValue_injective Q) (Statement.encodeValue_injective Q)
    (Statement.encodeValueList_injective Q) (Statement.encodeValueList_injective Q) wrapped_encodePlanarPottsInput
    (wrapped_encodePlaneInput Q) (wrapped_encodeValue Q)
    (by
      intro input symbol hsymbol
      obtain ⟨bit, _, rfl⟩ := List.mem_map.mp hsymbol
      cases bit <;> decide)
  exact ⟨(EncodedFiniteQuery.toPlanarFiniteQuery queryReduction).toTruthTableReduction⟩

end Undec.Medial.RestrictedCables
