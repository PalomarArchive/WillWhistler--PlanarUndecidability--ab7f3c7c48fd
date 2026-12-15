module

public import Undec.Core.Holant.Problem.PlanarPottsRepresentativeIndex
public import Undec.Core.Holant.Problem.PlanarPottsSubsetComponents
public import Undec.Core.Holant.Source.FiniteRelationSurjectiveQuotient

/-!
# Public Potts components versus edge-occurrence graph components

The public subset relation is generated on darts by vertex rotations
and selected paired-edge representatives. The sorted occurrence graph
has one vertex per rotation orbit and one edge per representative. This
module compares the two component quotients without discarding loops or
parallel edge occurrences.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source

/-- A sorted set of edge occurrence indices selects precisely its
distinguished darts in the public Potts subset relation. -/
def planarPottsSortedSelectedDarts (input : PlanarPottsInput)
    (selected : Finset
      (Fin (planarPottsSortedEdgeRepresentatives input.val).length)) :
    Finset (Fin input.val.dartCount) :=
  selected.image
    (fun edge => (planarPottsSortedEdgeRepresentatives input.val)[edge])

theorem planarPottsSortedRepresentative_injective
    (input : PlanarPottsInput) :
    Function.Injective
      (fun edge : Fin
        (planarPottsSortedEdgeRepresentatives input.val).length =>
          (planarPottsSortedEdgeRepresentatives input.val)[edge]) := by
  exact (Finset.sort_nodup
    (planarPottsEdgeRepresentatives input.val) (· ≤ ·)).injective_get

theorem planarPottsSortedRepresentative_image_univ
    (input : PlanarPottsInput) :
    (Finset.univ : Finset
      (Fin (planarPottsSortedEdgeRepresentatives input.val).length)).image
        (fun edge => (planarPottsSortedEdgeRepresentatives input.val)[edge]) =
      planarPottsEdgeRepresentatives input.val := by
  ext dart
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨edge, rfl⟩
    exact (Finset.mem_sort (· ≤ ·)).mp
      (List.getElem_mem edge.isLt)
  · intro hmem
    obtain ⟨edge, heq⟩ := List.mem_iff_get.mp
      ((Finset.mem_sort (· ≤ ·)).mpr hmem)
    exact ⟨edge, heq⟩

theorem planarPottsSortedSelectedDarts_card
    (input : PlanarPottsInput)
    (selected : Finset
      (Fin (planarPottsSortedEdgeRepresentatives input.val).length)) :
    (planarPottsSortedSelectedDarts input selected).card =
      selected.card := by
  exact Finset.card_image_of_injective selected
    (planarPottsSortedRepresentative_injective input)

theorem planarPottsSortedSelectedDarts_powerset
    (input : PlanarPottsInput) :
    (planarPottsEdgeRepresentatives input.val).powerset =
      (Finset.univ : Finset
        (Fin (planarPottsSortedEdgeRepresentatives input.val).length)).powerset.image
          (planarPottsSortedSelectedDarts input) := by
  rw [← planarPottsSortedRepresentative_image_univ input,
    Finset.powerset_image]
  rfl

private theorem planarPottsSorted_orbitIndex_surjective
    (input : PlanarPottsInput) :
    Function.Surjective
      (canonicalOrbitIndex
        (input.val.rotationPermutation input.property.1)) := by
  intro vertex
  exact ⟨(canonicalOrbitSeeds
    (input.val.rotationPermutation input.property.1)).get vertex,
    canonicalOrbitIndex_get _ vertex⟩

private theorem planarPottsSorted_fibre_connected
    (input : PlanarPottsInput)
    (selected : Finset
      (Fin (planarPottsSortedEdgeRepresentatives input.val).length))
    (first second : Fin input.val.dartCount)
    (heq : canonicalOrbitIndex
        (input.val.rotationPermutation input.property.1) first =
      canonicalOrbitIndex
        (input.val.rotationPermutation input.property.1) second) :
    Relation.EqvGen
      (pottsSubsetStep input (planarPottsSortedSelectedDarts input selected))
      first second := by
  let rotation := input.val.rotationPermutation input.property.1
  have hcycle : rotation.SameCycle first second :=
    (canonicalOrbitIndex_eq_iff_sameCycle rotation first second).mp heq
  have hwalk :=
    (Permutation.eqvGen_orbitStep_iff_sameCycle
      rotation first second).mpr hcycle
  exact Permutation.eqvGen_map_of_rel id
    (fun a b (hab : Permutation.OrbitStep rotation a b) =>
      Relation.EqvGen.rel _ _
      (Or.inl (by
        simpa [Permutation.OrbitStep, rotation] using hab.symm)))
    hwalk

private theorem planarPottsSorted_step_forward
    (input : PlanarPottsInput)
    (selected : Finset
      (Fin (planarPottsSortedEdgeRepresentatives input.val).length))
    (first second : Fin input.val.dartCount)
    (hstep : pottsSubsetStep input
      (planarPottsSortedSelectedDarts input selected) first second) :
    Relation.EqvGen
      ((planarPottsSortedOccurrenceGraph input).selectedStep selected)
      (canonicalOrbitIndex
        (input.val.rotationPermutation input.property.1) first)
      (canonicalOrbitIndex
        (input.val.rotationPermutation input.property.1) second) := by
  rcases hstep with hrotation | ⟨hselected, hpair⟩
  · subst second
    have hcycle :
        (input.val.rotationPermutation input.property.1).SameCycle
          first (input.val.rotation first) := by
      refine ⟨1, ?_⟩
      simp
    have heq := (canonicalOrbitIndex_eq_iff_sameCycle
      (input.val.rotationPermutation input.property.1)
        first (input.val.rotation first)).mpr hcycle
    rw [heq]
    exact Relation.EqvGen.refl _
  · subst second
    obtain ⟨edge, hedge, hrep⟩ := Finset.mem_image.mp hselected
    have hsource :
        canonicalOrbitIndex
          (input.val.rotationPermutation input.property.1) first =
        (planarPottsSortedOccurrenceGraph input).source edge := by
      exact congrArg
        (canonicalOrbitIndex
          (input.val.rotationPermutation input.property.1)) hrep.symm
    have htarget :
        canonicalOrbitIndex
          (input.val.rotationPermutation input.property.1)
            (input.val.pairing first) =
        (planarPottsSortedOccurrenceGraph input).target edge := by
      simpa [planarPottsSortedOccurrenceGraph] using
        congrArg
          (fun dart => canonicalOrbitIndex
            (input.val.rotationPermutation input.property.1)
            (input.val.pairing dart)) hrep.symm
    exact Relation.EqvGen.rel _ _
      ⟨edge, hedge, hsource, htarget⟩

private theorem planarPottsSorted_step_backward
    (input : PlanarPottsInput)
    (selected : Finset
      (Fin (planarPottsSortedEdgeRepresentatives input.val).length))
    (first second : Fin (planarPottsCanonicalVertexCount input))
    (hstep : (planarPottsSortedOccurrenceGraph input).selectedStep
      selected first second) :
    ∃ a b : Fin input.val.dartCount,
      canonicalOrbitIndex
        (input.val.rotationPermutation input.property.1) a = first ∧
      canonicalOrbitIndex
        (input.val.rotationPermutation input.property.1) b = second ∧
      Relation.EqvGen
        (pottsSubsetStep input
          (planarPottsSortedSelectedDarts input selected)) a b := by
  obtain ⟨edge, hedge, hsource, htarget⟩ := hstep
  let dart := (planarPottsSortedEdgeRepresentatives input.val)[edge]
  refine ⟨dart, input.val.pairing dart, ?_, ?_, ?_⟩
  · simpa [dart, planarPottsSortedOccurrenceGraph,
      planarPottsCanonicalVertexCount] using hsource.symm
  · simpa [dart, planarPottsSortedOccurrenceGraph,
      planarPottsCanonicalVertexCount] using htarget.symm
  · exact Relation.EqvGen.rel _ _
      (Or.inr ⟨Finset.mem_image.mpr ⟨edge, hedge, rfl⟩, rfl⟩)

/-- The public selected-dart quotient is the quotient of the graph on
rotation-orbit vertices and sorted edge occurrences. -/
@[no_expose]
noncomputable def planarPottsSortedComponentEquiv
    (input : PlanarPottsInput)
    (selected : Finset
      (Fin (planarPottsSortedEdgeRepresentatives input.val).length)) :
    Quotient (pottsSubsetSetoid input
      (planarPottsSortedSelectedDarts input selected)) ≃
    Quotient ((planarPottsSortedOccurrenceGraph input).selectedSetoid
      selected) :=
  FiniteRelation.closureQuotientEquivOfSurjective
    (pottsSubsetStep input
      (planarPottsSortedSelectedDarts input selected))
    ((planarPottsSortedOccurrenceGraph input).selectedStep selected)
    (canonicalOrbitIndex
      (input.val.rotationPermutation input.property.1))
    (planarPottsSorted_orbitIndex_surjective input)
    (planarPottsSorted_step_forward input selected)
    (planarPottsSorted_step_backward input selected)
    (planarPottsSorted_fibre_connected input selected)

/-- The public selected-dart component count agrees with the abstract
multigraph count for every selected occurrence set. -/
theorem planarPottsSorted_componentCount_eq_public
    (input : PlanarPottsInput)
    (selected : Finset
      (Fin (planarPottsSortedEdgeRepresentatives input.val).length)) :
    planarPottsSubsetComponentCount input
      (planarPottsSortedSelectedDarts input selected) =
    (planarPottsSortedOccurrenceGraph input).componentCount selected := by
  classical
  exact Fintype.card_congr
    (planarPottsSortedComponentEquiv input selected)

/-- The public Fortuin–Kasteleyn polynomial, reindexed by edge
occurrences and their graph-component quotient. Every paired edge is
retained separately, including loops and parallel edges. -/
theorem planarPottsQPolynomial_eq_sortedGraphComponentSum
    (q : ℕ) (input : PlanarPottsInput) :
    planarPottsQPolynomial q input =
      ∑ selected : Finset
          (Fin (planarPottsSortedEdgeRepresentatives input.val).length),
        Polynomial.C
          ((q ^ (planarPottsSortedOccurrenceGraph input).componentCount
              selected : ℕ) : ℤ) *
            Polynomial.X ^ selected.card := by
  classical
  rw [planarPottsQPolynomial_eq_componentSum,
    planarPottsSortedSelectedDarts_powerset]
  rw [Finset.sum_image]
  · simp only [Finset.powerset_univ]
    apply Finset.sum_congr rfl
    intro selected _
    rw [planarPottsSorted_componentCount_eq_public,
      planarPottsSortedSelectedDarts_card]
  · exact (Finset.image_injOn_powerset_of_injOn
      (fun _ _ _ _ heq =>
        planarPottsSortedRepresentative_injective input heq))

end Undec.Core.Holant.Problem
