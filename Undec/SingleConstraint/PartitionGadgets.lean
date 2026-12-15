module

public import Undec.SingleConstraint.CrossingIdentity
public import Undec.Core.Holant.Diagram.OrderedGadget

/-! The noncrossing terms of the local identity as certified planar gadgets. -/

@[expose] public section

namespace Undec.SingleConstraint

open Undec.Core.Holant.Diagram
open Undec.Core.Holant.Source (EmbeddedShapeCode)
open scoped BigOperators

private def blockPorts (partition : FourPartition) (block : Fin 4) : List (Fin 4) :=
  (List.finRange 4).reverse.filter (fun slot => partition slot = block)

private def partitionShape (partition : FourPartition) : ShapeCode where
  flagCount := 4 + 4
  vertexCount := 4
  boundaryCount := 4
  attach := Fin.addCases (fun i => Sum.inl (partition i)) Sum.inr
  pairing := Fin.addCases (Fin.natAdd 4) (Fin.castAdd 4)
  arity := fun block => (blockPorts partition block).length
  portFlag := fun block port => Fin.castAdd 4 ((blockPorts partition block).get port)
  boundaryFlag := Fin.natAdd 4
  circles := 0

private def previousInBlock (partition : FourPartition) (i : Fin 4) : Fin 4 :=
  let ports := blockPorts partition (partition i)
  ports.getD ((ports.idxOf i + ports.length - 1) % ports.length) i

private def partitionEmbedding (partition : FourPartition) : EmbeddedShapeCode where
  shape := partitionShape partition
  rotation := Fin.addCases (Fin.castAdd 4 ∘ previousInBlock partition)
    (Fin.natAdd 4 ∘ (finRotate 4).symm)

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1200000 in
/-- Each of the fourteen terms uses a planar embedding of the declared cyclic slots. -/
private theorem partitionEmbedding_planar (term : ℤ × FourPartition) (h : term ∈ crossingExpansion) :
    (partitionEmbedding term.2).IsComponentwiseOuterPlane := by
  simp only [crossingExpansion, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide

/-- A block term becomes a gadget consisting of equality vertices, one per nonempty block.
An unused block name contributes only a nullary unit. -/
@[no_expose] noncomputable def partitionGadget (K : Type) [CommSemiring K] (q : ℕ)
    (term : ℤ × FourPartition) (h : term ∈ crossingExpansion) : OrderedGadget K q 4 where
  shape := partitionShape term.2
  boundaryCount_eq := rfl
  wellFormed := (partitionEmbedding_planar term h).1.shape_wellFormed
  signature := fun _ a => if ∀ i j, a i = a j then 1 else 0

/-- Each vertex of a partition gadget carries the equality of its arity. -/
theorem partitionGadget_signature (K : Type) [CommSemiring K] (q : ℕ)
    (term : ℤ × FourPartition) (h : term ∈ crossingExpansion)
    (v : Fin (partitionGadget K q term h).shape.vertexCount) :
    (partitionGadget K q term h).signature v =
      (Undec.equality K q ((partitionGadget K q term h).shape.arity v)).table := by
  simp only [partitionGadget, Undec.equality]

theorem partitionGadget_planar (K : Type) [CommSemiring K] (q : ℕ)
    (term : ℤ × FourPartition) (h : term ∈ crossingExpansion) :
    (partitionGadget K q term h).IsComponentwiseOuterPlane :=
  (Undec.Core.Holant.Source.isComponentwiseOuterPlane_iff_canonicalMap
    (partitionEmbedding term.2) (partitionEmbedding_planar term h).1).mp
      (partitionEmbedding_planar term h)

private theorem blockPorts_mem (partition : FourPartition) (block i : Fin 4) :
    i ∈ blockPorts partition block ↔ partition i = block := by
  simp [blockPorts]

/-- Evaluation of the planar equality-block gadget is the indicator used in the crossing identity. -/
theorem partitionGadget_value (K : Type) [CommSemiring K] (q : ℕ)
    (term : ℤ × FourPartition) (h : term ∈ crossingExpansion) (a : Fin 4 → Fin q) :
    (partitionGadget K q term h).evaluate a = partitionIndicator K term.2 a := by
  classical
  let gadget := partitionGadget K q term h
  let unique : Fin 8 → Fin q := fun flag => Fin.addCases a a flag
  have assignment_eq (state : Fin 8 → Fin q) :
      (gadget.shape.denote gadget.wellFormed gadget.signature).Compatible state
        (a ∘ gadget.boundaryEquiv) ↔ state = unique := by
    change ((∀ flag, state (Fin.addCases (Fin.natAdd 4) (Fin.castAdd 4) flag) = state flag) ∧
      ∀ i, state (Fin.natAdd 4 i) = a i) ↔ state = unique
    constructor
    · rintro ⟨paired, fixed⟩
      funext flag
      refine Fin.addCases (m := 4) (n := 4) ?_ ?_ flag
      · intro i
        have pair := paired (Fin.castAdd 4 i)
        rw [Fin.addCases_left] at pair
        simpa only [Fin.addCases_left, unique] using pair.symm.trans (fixed i)
      · intro i
        simpa only [Fin.addCases_right, unique] using fixed i
    · rintro rfl
      constructor
      · intro flag
        refine Fin.addCases (m := 4) (n := 4) ?_ ?_ flag
        all_goals intro i; simp only [unique, Fin.addCases_left, Fin.addCases_right]
      · intro i
        simp only [unique, Fin.addCases_right]
  change (gadget.shape.denote gadget.wellFormed gadget.signature).evaluate (a ∘ gadget.boundaryEquiv) = _
  rw [HalfEdge.evaluate]
  have circles : (gadget.shape.denote gadget.wellFormed gadget.signature).circles = 0 := rfl
  refine (Finset.sum_eq_single unique (fun state _ different =>
    ite_eq_right ((assignment_eq state).not.mpr different))
    (fun absent => (absent (Finset.mem_univ _)).elim)).trans ?_
  rw [ite_eq_left ((assignment_eq unique).mpr rfl), circles, pow_zero, one_mul]
  let entries (block : Fin 4) := blockPorts term.2 block
  let constant (block : Fin 4) : Prop := ∀ i j : Fin (entries block).length,
    a ((entries block).get i) = a ((entries block).get j)
  change (∏ block : Fin 4,
    if ∀ i j : Fin (entries block).length,
      unique (Fin.castAdd 4 ((entries block).get i)) = unique (Fin.castAdd 4 ((entries block).get j))
      then 1 else 0) = _
  simp only [unique, Fin.addCases_left]
  have same : (∀ block, constant block) ↔ ∀ i j, term.2 i = term.2 j → a i = a j := by
    constructor
    · intro hold i j eq
      have hi : i ∈ entries (term.2 i) := (blockPorts_mem term.2 (term.2 i) i).mpr rfl
      have hj : j ∈ entries (term.2 i) := (blockPorts_mem term.2 (term.2 i) j).mpr eq.symm
      obtain ⟨u, hu⟩ := List.mem_iff_get.mp hi
      obtain ⟨v, hv⟩ := List.mem_iff_get.mp hj
      exact (congrArg a hu).symm.trans ((hold (term.2 i) u v).trans (congrArg a hv))
    · intro hold block i j
      have hi := (blockPorts_mem term.2 block _).mp (List.get_mem (entries block) i)
      have hj := (blockPorts_mem term.2 block _).mp (List.get_mem (entries block) j)
      exact hold _ _ (hi.trans hj.symm)
  change (∏ block : Fin 4, if constant block then (1 : K) else 0) = partitionIndicator K term.2 a
  rw [partitionIndicator]
  simp only [← same]
  by_cases hold : ∀ block, constant block
  · simp [hold]
  · obtain ⟨block, bad⟩ := not_forall.mp hold
    rw [ite_eq_right hold]
    exact Finset.prod_eq_zero (Finset.mem_univ block) (ite_eq_right bad)

end Undec.SingleConstraint
