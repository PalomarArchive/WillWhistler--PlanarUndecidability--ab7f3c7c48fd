module

public import Undec.Core.Holant.Problem.PlanarPottsSubsetComponents
public import Undec.Core.Holant.Problem.PlanarPottsFlowTransform
public import Undec.Core.Holant.Problem.FiniteMultigraphGraphicRankBounds
public import Undec.Core.Holant.Source.PermutationWalk
public import Undec.Core.Holant.Source.MapPermutations
public import Undec.Core.Holant.Source.PermutationOrbitQuotient

/-!
# Graphic rank of a selected public Potts edge set

The component quotient on public map darts starts at the vertex
rotation orbits. Adding one selected edge occurrence can merge at
most two components. This gives the rank bound needed for the
flow-support transform, including loops and parallel occurrences.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open Undec.Core.Holant.Source.Permutation
open EdgeOccurrenceGraph

private theorem pottsSubsetStep_empty_eq_orbitStep
    (input : PlanarPottsInput) :
    pottsSubsetStep input ∅ =
      OrbitStep (input.val.rotationPermutation input.property.1) := by
  funext x y
  simp [pottsSubsetStep, OrbitStep, eq_comm]

/-- With no selected edges, the component quotient consists exactly
of the vertex-rotation orbits. -/
theorem planarPottsSubsetComponentCount_empty
    (input : PlanarPottsInput) :
    planarPottsSubsetComponentCount input ∅ = input.val.vertexCount := by
  classical
  have hsetoid :
      pottsSubsetSetoid input ∅ =
        (Equiv.Perm.SameCycle.setoid
          (input.val.rotationPermutation input.property.1)) := by
    apply Setoid.ext
    intro x y
    change Relation.EqvGen (pottsSubsetStep input ∅) x y ↔ _
    rw [pottsSubsetStep_empty_eq_orbitStep]
    exact eqvGen_orbitStep_iff_sameCycle
      (input.val.rotationPermutation input.property.1) x y
  unfold planarPottsSubsetComponentCount
  rw [hsetoid]
  rw [← Nat.card_eq_fintype_card,
    card_orbitQuotient,
    input.val.vertexCount_eq_orbitCount input.property.1]

private theorem pottsSubsetStep_insert_iff
    (input : PlanarPottsInput)
    (selected : Finset (Fin input.val.dartCount))
    (edge x y : Fin input.val.dartCount) :
    pottsSubsetStep input (insert edge selected) x y ↔
      pottsSubsetStep input selected x y ∨
        (x = edge ∧ y = input.val.pairing edge) := by
  unfold pottsSubsetStep
  constructor
  · rintro (hrot | ⟨hmem, hpair⟩)
    · exact Or.inl (Or.inl hrot)
    · rcases Finset.mem_insert.mp hmem with rfl | hsel
      · exact Or.inr ⟨rfl, hpair⟩
      · exact Or.inl (Or.inr ⟨hsel, hpair⟩)
  · rintro ((hrot | ⟨hsel, hpair⟩) | ⟨rfl, hpair⟩)
    · exact Or.inl hrot
    · exact Or.inr ⟨Finset.mem_insert_of_mem hsel, hpair⟩
    · exact Or.inr ⟨Finset.mem_insert_self _ _, hpair⟩

/-- Inserting one selected edge occurrence joins only its endpoint
classes in the old selected-edge quotient. -/
theorem pottsSubsetSetoid_insert
    (input : PlanarPottsInput)
    (selected : Finset (Fin input.val.dartCount))
    (edge : Fin input.val.dartCount) :
    pottsSubsetSetoid input (insert edge selected) =
      backgroundPlusEdgeSetoid (pottsSubsetSetoid input selected)
        edge (input.val.pairing edge) := by
  classical
  apply Setoid.ext
  intro x y
  constructor
  · intro h
    apply (backgroundPlusEdge_generated_iff
      (pottsSubsetStep input selected) edge
      (input.val.pairing edge) x y).mpr
    have hsub :
        (pottsSubsetStep input (insert edge selected))
        ≤ (fun u v => pottsSubsetStep input selected u v ∨
          (u = edge ∧ v = input.val.pairing edge)) := by
      intro u v hstep
      exact (pottsSubsetStep_insert_iff input selected edge u v).mp hstep
    exact (Relation.EqvGen.eqvGen_mono hsub) x y h
  · intro h
    have hraw := (backgroundPlusEdge_generated_iff
      (pottsSubsetStep input selected) edge
      (input.val.pairing edge) x y).mp h
    have hsub :
        (fun u v => pottsSubsetStep input selected u v ∨
          (u = edge ∧ v = input.val.pairing edge))
        ≤ (pottsSubsetStep input (insert edge selected)) := by
      intro u v hstep
      exact (pottsSubsetStep_insert_iff input selected edge u v).mpr hstep
    exact (Relation.EqvGen.eqvGen_mono hsub) x y hraw

/-- Selecting one more named edge loses at most one component. -/
theorem planarPottsSubsetComponentCount_le_insert_add_one
    (input : PlanarPottsInput)
    (selected : Finset (Fin input.val.dartCount))
    (edge : Fin input.val.dartCount) :
    planarPottsSubsetComponentCount input selected ≤
      planarPottsSubsetComponentCount input (insert edge selected) + 1 := by
  unfold planarPottsSubsetComponentCount
  rw [pottsSubsetSetoid_insert]
  exact setoidComponentCount_le_plusEdge_add_one
    (pottsSubsetSetoid input selected) edge (input.val.pairing edge)

/-- Adding selected edge occurrences only coarsens the component
partition. -/
theorem planarPottsSubsetComponentCount_antitone
    (input : PlanarPottsInput)
    {selected larger : Finset (Fin input.val.dartCount)}
    (hsub : selected ⊆ larger) :
    planarPottsSubsetComponentCount input larger ≤
      planarPottsSubsetComponentCount input selected := by
  classical
  have hrel : ∀ x y : Fin input.val.dartCount,
      (pottsSubsetSetoid input selected) x y →
      (pottsSubsetSetoid input larger) x y := by
    intro x y hxy
    apply Relation.EqvGen.eqvGen_mono
      (r := pottsSubsetStep input selected)
      (r' := pottsSubsetStep input larger)
    · intro u v hstep
      rcases hstep with hrotation | ⟨hselected, hpair⟩
      · exact Or.inl hrotation
      · exact Or.inr ⟨hsub hselected, hpair⟩
    · exact hxy
  let forward : Quotient (pottsSubsetSetoid input selected) →
      Quotient (pottsSubsetSetoid input larger) := fun q =>
    Quotient.liftOn q (Quotient.mk _) (by
      intro u v huv
      exact Quotient.sound (hrel u v huv))
  have hsurj : Function.Surjective forward := by
    intro q
    induction q using Quotient.inductionOn with
    | _ dart => exact ⟨Quotient.mk _ dart, rfl⟩
  unfold planarPottsSubsetComponentCount
  exact Fintype.card_le_of_surjective forward hsurj

theorem planarPottsSubsetComponentCount_le_vertexCount
    (input : PlanarPottsInput)
    (selected : Finset (Fin input.val.dartCount)) :
    planarPottsSubsetComponentCount input selected ≤
      input.val.vertexCount := by
  calc
    _ ≤ planarPottsSubsetComponentCount input ∅ :=
      planarPottsSubsetComponentCount_antitone input
        (Finset.empty_subset selected)
    _ = input.val.vertexCount :=
      planarPottsSubsetComponentCount_empty input

/-- The intrinsic graphic rank of a selected set of named public
edge occurrences. -/
noncomputable def planarPottsSubsetGraphicRank
    (input : PlanarPottsInput)
    (selected : Finset (Fin input.val.dartCount)) : ℕ :=
  input.val.vertexCount -
    planarPottsSubsetComponentCount input selected

theorem planarPottsSubsetGraphicRank_add_componentCount
    (input : PlanarPottsInput)
    (selected : Finset (Fin input.val.dartCount)) :
    planarPottsSubsetGraphicRank input selected +
      planarPottsSubsetComponentCount input selected =
        input.val.vertexCount := by
  unfold planarPottsSubsetGraphicRank
  exact Nat.sub_add_cancel
    (planarPottsSubsetComponentCount_le_vertexCount input selected)

/-- Every selected edge occurrence raises rank by at most one, so
graphic rank is bounded by the number of selected occurrences. -/
theorem planarPottsSubsetGraphicRank_le_card
    (input : PlanarPottsInput)
    (selected : Finset (Fin input.val.dartCount)) :
    planarPottsSubsetGraphicRank input selected ≤ selected.card := by
  classical
  induction selected using Finset.induction_on with
  | empty =>
      simp [planarPottsSubsetGraphicRank,
        planarPottsSubsetComponentCount_empty]
  | @insert edge old hnot ih =>
      have hmerge :=
        planarPottsSubsetComponentCount_le_insert_add_one
          input old edge
      have hmono :=
        planarPottsSubsetComponentCount_antitone input
          (Finset.subset_insert edge old)
      have hold :=
        planarPottsSubsetComponentCount_le_vertexCount input old
      have hnew :=
        planarPottsSubsetComponentCount_le_vertexCount input
          (insert edge old)
      rw [Finset.card_insert_of_notMem hnot]
      unfold planarPottsSubsetGraphicRank at ih ⊢
      omega

/-- The public coefficient row determines the unscaled flow-support
polynomial with the intrinsic selected-edge rank. -/
theorem planarPottsQFlowSupport_map_eq_coeffRow_intrinsic
    (q : ℕ) (hq : q ≠ 0) (input : PlanarPottsInput) :
    Polynomial.map (Int.castRingHom ℚ)
        (flowSupportPolynomial (q : ℤ)
          (planarPottsEdgeRepresentatives input.val)
          (planarPottsSubsetGraphicRank input)) =
      flowSupportFromPottsRow (q : ℤ) input.val.vertexCount
        (planarPottsEdgeRepresentatives input.val).card
        (fun i => (planarPottsQPolynomial q input).coeff i) := by
  apply planarPottsQFlowSupport_map_eq_coeffRow q hq input
    (planarPottsSubsetGraphicRank input)
  intro selected _
  exact ⟨planarPottsSubsetGraphicRank_add_componentCount input selected,
    planarPottsSubsetGraphicRank_le_card input selected⟩

/-- The E5 selected coefficient is read from the same public Potts
coefficient row, using the intrinsic rank of the output map. -/
theorem planarPottsQFlowSupport_e5TargetCoeff_intrinsic
    (q : ℕ) (hq : q ≠ 0)
    (source output : PlanarPottsInput) (k : ℕ) :
    ((flowSupportPolynomial (q : ℤ)
      (planarPottsEdgeRepresentatives output.val)
      (planarPottsSubsetGraphicRank output)).coeff
        (pottsE5FlowTargetDegree k source.val.edgeCount) : ℚ) =
      (flowSupportFromPottsRow (q : ℤ) output.val.vertexCount
        (planarPottsEdgeRepresentatives output.val).card
        (fun i => (planarPottsQPolynomial q output).coeff i)).coeff
          (pottsE5FlowTargetDegree k source.val.edgeCount) := by
  apply planarPottsQFlowSupport_e5TargetCoeff
    q hq source output k (planarPottsSubsetGraphicRank output)
  intro selected _
  exact ⟨planarPottsSubsetGraphicRank_add_componentCount output selected,
    planarPottsSubsetGraphicRank_le_card output selected⟩

end Undec.Core.Holant.Problem
