module

public import Undec.Core.Holant.Problem.PlanarPottsSeriesOutputRotationClassifier
public import Undec.Core.Holant.Source.PermutationWalk

/-!
# Rotation-connected fibres of the series vertex classifier

The old part of a classifier fibre is one original rotation orbit,
transported into the output. Each new fibre is exactly one two-dart
rotation cycle. Thus the classifier can later be used in the generic
surjective component-quotient theorem for any selected edge set.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open EdgeOccurrenceGraph

private def outputBlockDart
    (input : PlanarPottsInput) (k : ℕ)
    (edge : Fin (planarPottsSortedEdgeRepresentatives input.val).length)
    (block : Fin k) (high : Bool) :
    Fin (seriesSubdivideAllPlanarPottsInput input k).val.dartCount :=
  if high then seriesOutputBlockLeaf input k edge block
  else seriesOutputBlockRoot input k edge block

private theorem outputBlockDart_classifier
    (input : PlanarPottsInput) (k : ℕ)
    (edge : Fin (planarPottsSortedEdgeRepresentatives input.val).length)
    (block : Fin k) (high : Bool) :
    seriesOutputDartVertex input k
      (outputBlockDart input k edge block high) =
        Sum.inr (edge, ⟨k - block.val - 1, by omega⟩) := by
  cases high <;> simp only [outputBlockDart, Bool.false_eq_true,
    ite_false, ite_true,
    seriesOutputDartVertex_blockRoot, seriesOutputDartVertex_blockLeaf]

private theorem outputBlockDart_same_fibre
    (input : PlanarPottsInput) (k : ℕ)
    (selected : Finset
      (Fin (seriesSubdivideAllPlanarPottsInput input k).val.dartCount))
    (firstEdge secondEdge : Fin
      (planarPottsSortedEdgeRepresentatives input.val).length)
    (firstBlock secondBlock : Fin k)
    (firstHigh secondHigh : Bool)
    (heq : seriesOutputDartVertex input k
        (outputBlockDart input k firstEdge firstBlock firstHigh) =
      seriesOutputDartVertex input k
        (outputBlockDart input k secondEdge secondBlock secondHigh)) :
    Relation.EqvGen
      (pottsSubsetStep (seriesSubdivideAllPlanarPottsInput input k)
        selected)
      (outputBlockDart input k firstEdge firstBlock firstHigh)
      (outputBlockDart input k secondEdge secondBlock secondHigh) := by
  rw [outputBlockDart_classifier, outputBlockDart_classifier] at heq
  have hpair := Sum.inr.inj heq
  have hedge : firstEdge = secondEdge :=
    congrArg (fun p : Fin _ × Fin k => p.1) hpair
  have hblock : firstBlock = secondBlock := by
    apply Fin.ext
    have hposition := congrArg
      (fun p : Fin _ × Fin k => p.2.val) hpair
    change k - firstBlock.val - 1 =
      k - secondBlock.val - 1 at hposition
    omega
  subst secondEdge
  subst secondBlock
  cases firstHigh <;> cases secondHigh
  · exact Relation.EqvGen.refl _
  · exact Relation.EqvGen.rel _ _
      (Or.inl (by
        simp only [outputBlockDart, ite_true]
        exact (seriesSubdivideAll_rotation_blockRoot
          input k firstEdge firstBlock).symm))
  · exact Relation.EqvGen.symm _ _
      (Relation.EqvGen.rel _ _
        (Or.inl (by
          simp only [outputBlockDart, ite_true]
          exact (seriesSubdivideAll_rotation_blockRoot
            input k firstEdge firstBlock).symm)))
  · exact Relation.EqvGen.refl _

/-- Two old darts with equal canonical rotation-orbit index are
connected by rotation steps after subdivision. -/
private theorem outputOldDarts_fibre
    (input : PlanarPottsInput) (k : ℕ)
    (selected : Finset
      (Fin (seriesSubdivideAllPlanarPottsInput input k).val.dartCount))
    (first second : Fin input.val.dartCount)
    (heq : canonicalOrbitIndex
        (input.val.rotationPermutation input.property.1) first =
      canonicalOrbitIndex
        (input.val.rotationPermutation input.property.1) second) :
    Relation.EqvGen
      (pottsSubsetStep (seriesSubdivideAllPlanarPottsInput input k)
        selected)
      ((seriesSubdivideAllState input k).oldDart first)
      ((seriesSubdivideAllState input k).oldDart second) := by
  let rotation := input.val.rotationPermutation input.property.1
  have hcycle : rotation.SameCycle first second :=
    (canonicalOrbitIndex_eq_iff_sameCycle rotation first second).mp heq
  have hwalk :=
    (Permutation.eqvGen_orbitStep_iff_sameCycle
      rotation first second).mpr hcycle
  exact Permutation.eqvGen_map_of_rel
    (seriesSubdivideAllState input k).oldDart
    (fun a b (hab : Permutation.OrbitStep rotation a b) =>
      Relation.EqvGen.rel _ _
        (Or.inl (by
          rw [seriesSubdivideAll_rotation_old]
          exact congrArg (seriesSubdivideAllState input k).oldDart
            (by simpa [Permutation.OrbitStep, rotation] using hab.symm))))
    hwalk

/-- Every classifier fibre is connected using output rotations alone;
the selected pairing edges are irrelevant to this property. -/
theorem seriesOutputDartVertex_fibre_connected
    (input : PlanarPottsInput) (k : ℕ)
    (selected : Finset
      (Fin (seriesSubdivideAllPlanarPottsInput input k).val.dartCount))
    (first second : Fin
      (seriesSubdivideAllPlanarPottsInput input k).val.dartCount)
    (heq : seriesOutputDartVertex input k first =
      seriesOutputDartVertex input k second) :
    Relation.EqvGen
      (pottsSubsetStep (seriesSubdivideAllPlanarPottsInput input k)
        selected) first second := by
  rcases seriesOutputDart_cases input k first with
    ⟨firstOld, rfl⟩ | ⟨firstEdge, firstBlock, hfirst⟩
  · rcases seriesOutputDart_cases input k second with
      ⟨secondOld, rfl⟩ | ⟨secondEdge, secondBlock, hsecond⟩
    · apply outputOldDarts_fibre input k selected
      rw [seriesOutputDartVertex_old,
        seriesOutputDartVertex_old] at heq
      exact Sum.inl.inj heq
    · rcases hsecond with rfl | rfl
      · rw [seriesOutputDartVertex_old,
          seriesOutputDartVertex_blockRoot] at heq
        exact (Sum.inl_ne_inr heq).elim
      · rw [seriesOutputDartVertex_old,
          seriesOutputDartVertex_blockLeaf] at heq
        exact (Sum.inl_ne_inr heq).elim
  · rcases seriesOutputDart_cases input k second with
      ⟨secondOld, rfl⟩ | ⟨secondEdge, secondBlock, hsecond⟩
    · rcases hfirst with rfl | rfl
      · rw [seriesOutputDartVertex_blockRoot,
          seriesOutputDartVertex_old] at heq
        exact (Sum.inr_ne_inl heq).elim
      · rw [seriesOutputDartVertex_blockLeaf,
          seriesOutputDartVertex_old] at heq
        exact (Sum.inr_ne_inl heq).elim
    · rcases hfirst with rfl | rfl <;>
        rcases hsecond with rfl | rfl
      · exact outputBlockDart_same_fibre input k selected
          firstEdge secondEdge firstBlock secondBlock false false heq
      · exact outputBlockDart_same_fibre input k selected
          firstEdge secondEdge firstBlock secondBlock false true heq
      · exact outputBlockDart_same_fibre input k selected
          firstEdge secondEdge firstBlock secondBlock true false heq
      · exact outputBlockDart_same_fibre input k selected
          firstEdge secondEdge firstBlock secondBlock true true heq

end Undec.Core.Holant.Problem
