module

public import Undec.Medial.LoopHardness
public import Undec.Core.Holant.Problem.PottsMedialNumericEdgeFormula

/-! Physical width-one medial queries, their port schedule, and transport
of the ordinary query machines along a checked value identity. -/

@[expose] public section

namespace Undec.Medial.WidthOne

open Core.Holant Core.Holant.Problem Core.Holant.Problem.PottsMedial
open Core.Holant.Source.FinitePairing Core.Holant.Reduction.Exact

variable {q : ℕ}

/-- Two width-one tables over the same exact coefficient field. -/
noncomputable def presentation (P : Statement.Presentation q)
    (site : (Fin 4 → Fin q) → P.K) (wire : (Fin 2 → Fin q) → P.K) : Statement.Presentation q :=
  P.withPalette ⟨[⟨4, site⟩], [⟨2, wire⟩]⟩

/-- The ordinary loop presentation on the same field used by the comparison. -/
noncomputable abbrev ordinary (P : Statement.Presentation q) := weightedMedialPresentation P 1 1 1

/-- The equality-wire query on the underlying medial code. -/
noncomputable abbrev equalityQuery (P : Statement.Presentation q) :=
  weightedQuery (weightedMedialTables P 1 1 1 Nat.zero_lt_one)

noncomputable abbrev siteSlots (input : PlanarPottsInput) :=
  siteRowEdgeEquiv input.val input.property.1 1

noncomputable abbrev turnSlots (input : PlanarPottsInput) :=
  turnRowEdgeEquiv input.val input.property.1 1

theorem siteSlots_even (input : PlanarPottsInput) (r : Fin input.val.edgeCount) (i : Fin 4) :
    (siteSlots input (r, i)).val % 2 = i.val % 2 := by
  obtain ⟨d, rfl⟩ := (siteRowNumbering input.val input.property.1).surjective r
  have port (i : Fin 4) : finProdFinEquiv (i, (0 : Fin 1)) = i := by
    apply Fin.ext
    change 0 + 1 * i.val = i.val
    simp
  have h0 : (siteSlots input (siteRowNumbering input.val input.property.1 d, 0)).val =
      2 * d.val.val := by
    simpa [numericCableEdge, siteSlots, port] using siteRowEdgeEquiv_side0_val input.val input.property.1 1 d 0
  have h1 : (siteSlots input (siteRowNumbering input.val input.property.1 d, 1)).val =
      2 * d.val.val + 1 := by
    simpa [numericCableEdge, siteSlots, port] using siteRowEdgeEquiv_side1_val input.val input.property.1 1 d 0
  have h2 : (siteSlots input (siteRowNumbering input.val input.property.1 d, 2)).val =
      2 * (input.val.pairing d.val).val := by
    simpa [numericCableEdge, siteSlots, port] using siteRowEdgeEquiv_side2_val input.val input.property.1 1 d 0
  have h3 : (siteSlots input (siteRowNumbering input.val input.property.1 d, 3)).val =
      2 * (input.val.pairing d.val).val + 1 := by
    simpa [numericCableEdge, siteSlots, port] using siteRowEdgeEquiv_side3_val input.val input.property.1 1 d 0
  fin_cases i
  · exact (congrArg (· % 2) h0).trans (show _ = 0 by omega)
  · exact (congrArg (· % 2) h1).trans (show _ = 1 by omega)
  · exact (congrArg (· % 2) h2).trans (show _ = 0 by omega)
  · exact (congrArg (· % 2) h3).trans (show _ = 1 by omega)

theorem turnSlots_even (input : PlanarPottsInput) (r : Fin (input.val.dartCount * 1)) (i : Fin 2) :
    (turnSlots input (r, i)).val % 2 = i.val % 2 := by
  obtain ⟨⟨d, s⟩, rfl⟩ := finProdFinEquiv.surjective r
  have s0 : s = 0 := Subsingleton.elim _ _
  subst s
  have h0 := turnRowEdgeEquiv_left_val input.val input.property.1 1 d 0
  have h1 := turnRowEdgeEquiv_right_val input.val input.property.1 1 d 0
  fin_cases i
  · exact (congrArg (· % 2) h0).trans (by simp [numericCableEdge])
  · exact (congrArg (· % 2) h1).trans (by simp [numericCableEdge])

theorem singletonRowValue {K : Type} [Zero K] {q e k : ℕ}
    (a : Fin e → Fin q) (f : (Fin k → Fin q) → K) (ports : Fin k → Fin e) :
    Statement.rowValue [⟨k, f⟩] a ⟨0, (List.finRange k).map ports⟩ = f (fun i => a (ports i)) := by
  simp [Statement.rowValue, List.get_eq_getElem]

/-- The width-one code over any literal tables of the two required arities. -/
noncomputable def query (P : Statement.Presentation q)
    (site : (Fin 4 → Fin q) → P.K) (wire : (Fin 2 → Fin q) → P.K) (input : PlanarPottsInput) :
    Statement.PlaneInput (presentation P site wire) := by
  let c := equalityQuery P input
  have well := c.property.1
  refine ⟨c.val, ⟨?_, ?_, well.2.2.1, well.2.2.2⟩, c.property.2⟩
  · intro row hr
    change row ∈ rowsFromEquiv 0 (siteRowEdgeEquiv input.val input.property.1 1) at hr
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
    exact ⟨Nat.zero_lt_one, (List.length_map _).trans List.length_finRange⟩
  · intro row hr
    change row ∈ rowsFromEquiv 0 (turnRowEdgeEquiv input.val input.property.1 1) at hr
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
    exact ⟨Nat.zero_lt_one, (List.length_map _).trans List.length_finRange⟩

open Core.Holant.Bridge

set_option maxHeartbeats 600000 in
/-- A width-one query with the ordinary loop value uses the same exact
recovery machines and size bounds. -/
noncomputable def encodedFiniteQuery (P : Statement.Presentation q)
    (site : (Fin 4 → Fin q) → P.K) (wire : (Fin 2 → Fin q) → P.K)
    (sameValue : ∀ input, Statement.holant (presentation P site wire).palette (query P site wire input).val =
      Statement.holant (ordinary P).palette (equalityQuery P input).val) :
    EncodedFiniteQuery encodePlanarPottsInput (Statement.encodeValue P)
      (Statement.encodePlaneInput (presentation P site wire)) (Statement.encodeValue (presentation P site wire))
      (planarPottsQPointValue P.K (q ^ 2) (q : P.K)) (planarHolantTarget (presentation P site wire)) := by
  let cert := loopEncodedFiniteQuery (weightedMedialTables P 1 1 1 Nat.zero_lt_one)
  refine {
    toFiniteQuery := {
      queries := fun input => [query P site wire input]
      recover := cert.recover
      correct := fun input => ?_ }
    queriesPolynomialTime := ?_
    recoveryPolynomialTime := cert.recoveryPolynomialTime
    queryLengthBound := ?_
    responseLengthBound := ?_ }
  · change (q : (presentation P site wire).K) ^ input.val.vertexCount *
      Statement.holant (presentation P site wire).palette (query P site wire input).val = _
    rw [sameValue input]
    exact loopQuery_value (weightedMedialTables P 1 1 1 Nat.zero_lt_one) input
  · obtain ⟨m⟩ := cert.queriesPolynomialTime
    exact ⟨⟨m.toTM2ComputableAux, m.time, m.outputsFun⟩⟩
  · exact cert.queryLengthBound
  · obtain ⟨bound, hb⟩ := cert.responseLengthBound
    refine ⟨bound, fun input => ?_⟩
    have value : planarHolantTarget (presentation P site wire) (query P site wire input) =
        planarHolantTarget (ordinary P) (equalityQuery P input) := sameValue input
    change (Statement.encodeList (Statement.encodeValue P)
      [planarHolantTarget (presentation P site wire) (query P site wire input)]).length ≤ _
    rw [value]
    exact hb input

theorem isSharpPHard (P : Statement.Presentation q)
    (site : (Fin 4 → Fin q) → P.K) (wire : (Fin 2 → Fin q) → P.K)
    (sameValue : ∀ input, Statement.holant (presentation P site wire).palette (query P site wire input).val =
      Statement.holant (ordinary P).palette (equalityQuery P input).val) (hq : 2 ≤ q) : Statement.IsSharpPHard (presentation P site wire) := by
  let Q := presentation P site wire
  intro problem
  obtain ⟨initial⟩ := planarPartitionLoopPottsPointSharpPComplete_retarget Q q hq problem
  let R := EncodedFiniteQuery.comp initial (encodedFiniteQuery P site wire sameValue)
    Statement.encodeBits_injective encodePlanarPottsInput_injective (Statement.encodePlaneInput_injective Q)
    Statement.encodeNat_injective (Statement.encodeValue_injective Q) (Statement.encodeValue_injective Q)
    (Statement.encodeValueList_injective Q) (Statement.encodeValueList_injective Q)
    wrapped_encodePlanarPottsInput (wrapped_encodePlaneInput Q) (wrapped_encodeValue Q)
    (by
      intro input symbol mem
      obtain ⟨bit, _, rfl⟩ := List.mem_map.mp mem
      cases bit <;> decide)
  exact ⟨(EncodedFiniteQuery.toPlanarFiniteQuery R).toTruthTableReduction⟩

end Undec.Medial.WidthOne
