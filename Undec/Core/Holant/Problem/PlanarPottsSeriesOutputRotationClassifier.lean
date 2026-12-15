module

public import Undec.Core.Holant.Problem.PlanarPottsSeriesOutputVertexClassifier

/-!
# Rotation compatibility of the public series vertex classifier

Every output dart is either an old numeric dart or one half of a unique
appended block. The output rotation retains old cycles and swaps the
two halves of each new block. This is independent of whether an old
edge is a loop, bridge, or parallel occurrence.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open EdgeOccurrenceGraph

/-- The old/new block decomposition covers every output dart. -/
theorem seriesOutputDart_cases
    (input : PlanarPottsInput) (k : ℕ)
    (dart : Fin (seriesSubdivideAllPlanarPottsInput input k).val.dartCount) :
    (∃ old : Fin input.val.dartCount,
        dart = (seriesSubdivideAllState input k).oldDart old) ∨
      (∃ edge : Fin (planarPottsSortedEdgeRepresentatives input.val).length,
        ∃ block : Fin k,
          dart = seriesOutputBlockRoot input k edge block ∨
          dart = seriesOutputBlockLeaf input k edge block) := by
  by_cases hold : dart.val < input.val.dartCount
  · left
    refine ⟨⟨dart.val, hold⟩, ?_⟩
    apply Fin.ext
    exact (seriesSubdivideAll_oldDart_val input k ⟨dart.val, hold⟩).symm
  · right
    have hcount :
        (seriesSubdivideAllPlanarPottsInput input k).val.dartCount =
          input.val.dartCount +
            2 * ((planarPottsSortedEdgeRepresentatives input.val).length * k) := by
      rw [seriesSubdivideAll_dartCount_sorted]
      ring
    have hdart : dart.val < input.val.dartCount +
        2 * ((planarPottsSortedEdgeRepresentatives input.val).length * k) := by
      simpa only [hcount] using dart.isLt
    let index : Fin
        ((planarPottsSortedEdgeRepresentatives input.val).length * k) :=
      ⟨(dart.val - input.val.dartCount) / 2, by omega⟩
    let edgeBlock := finProdFinEquiv.symm index
    have hindex : index.val = edgeBlock.2.val + k * edgeBlock.1.val := by
      have h := finProdFinEquiv.apply_symm_apply index
      have hv := congrArg Fin.val h
      change edgeBlock.2.val + k * edgeBlock.1.val = index.val at hv
      exact hv.symm
    have hparity : (dart.val - input.val.dartCount) % 2 < 2 :=
      Nat.mod_lt _ (by omega)
    by_cases heven : (dart.val - input.val.dartCount) % 2 = 0
    · refine ⟨edgeBlock.1, edgeBlock.2, Or.inl ?_⟩
      apply Fin.ext
      change dart.val = input.val.dartCount +
        2 * (edgeBlock.1.val * k + edgeBlock.2.val)
      have hcomm : k * edgeBlock.1.val = edgeBlock.1.val * k :=
        Nat.mul_comm _ _
      dsimp only [index] at hindex
      omega
    · refine ⟨edgeBlock.1, edgeBlock.2, Or.inr ?_⟩
      apply Fin.ext
      change dart.val = input.val.dartCount +
        2 * (edgeBlock.1.val * k + edgeBlock.2.val) + 1
      have hcomm : k * edgeBlock.1.val = edgeBlock.1.val * k :=
        Nat.mul_comm _ _
      dsimp only [index] at hindex
      omega

/-- The block number as an index into the writer's repeated site list. -/
def seriesOutputBlockSiteIndex
    (input : PlanarPottsInput) (k : ℕ)
    (edge : Fin (planarPottsSortedEdgeRepresentatives input.val).length)
    (block : Fin k) : Fin (seriesSubdivisionSites input k).length :=
  ⟨edge.val * k + block.val, by
    rw [seriesSubdivisionSites_length,
      ← planarPottsSortedEdgeRepresentatives_length]
    have hpair := (finProdFinEquiv (edge, block)).isLt
    change block.val + k * edge.val <
      (planarPottsSortedEdgeRepresentatives input.val).length * k at hpair
    have hcomm : k * edge.val = edge.val * k := Nat.mul_comm _ _
    omega⟩

/-- One appended low dart is the corresponding generic writer dart. -/
theorem seriesOutputBlockRoot_eq_runAppendedRoot
    (input : PlanarPottsInput) (k : ℕ)
    (edge : Fin (planarPottsSortedEdgeRepresentatives input.val).length)
    (block : Fin k) :
    seriesOutputBlockRoot input k edge block =
      OriginalSeriesState.runAppendedRoot
        (OriginalSeriesState.initial input)
        (seriesSubdivisionSites input k)
        (seriesOutputBlockSiteIndex input k edge block) := by
  apply Fin.ext
  rfl

/-- One appended high dart is the corresponding generic writer dart. -/
theorem seriesOutputBlockLeaf_eq_runAppendedLeaf
    (input : PlanarPottsInput) (k : ℕ)
    (edge : Fin (planarPottsSortedEdgeRepresentatives input.val).length)
    (block : Fin k) :
    seriesOutputBlockLeaf input k edge block =
      OriginalSeriesState.runAppendedLeaf
        (OriginalSeriesState.initial input)
        (seriesSubdivisionSites input k)
        (seriesOutputBlockSiteIndex input k edge block) := by
  apply Fin.ext
  rfl

/-- Output rotation swaps the two darts of every appended block. -/
theorem seriesSubdivideAll_rotation_blockRoot
    (input : PlanarPottsInput) (k : ℕ)
    (edge : Fin (planarPottsSortedEdgeRepresentatives input.val).length)
    (block : Fin k) :
    (seriesSubdivideAllPlanarPottsInput input k).val.rotation
        (seriesOutputBlockRoot input k edge block) =
      seriesOutputBlockLeaf input k edge block := by
  rw [seriesOutputBlockRoot_eq_runAppendedRoot,
    seriesOutputBlockLeaf_eq_runAppendedLeaf]
  exact OriginalSeriesState.run_rotation_appended_root_at
    (OriginalSeriesState.initial input) (seriesSubdivisionSites input k)
      (seriesOutputBlockSiteIndex input k edge block)

theorem seriesSubdivideAll_rotation_blockLeaf
    (input : PlanarPottsInput) (k : ℕ)
    (edge : Fin (planarPottsSortedEdgeRepresentatives input.val).length)
    (block : Fin k) :
    (seriesSubdivideAllPlanarPottsInput input k).val.rotation
        (seriesOutputBlockLeaf input k edge block) =
      seriesOutputBlockRoot input k edge block := by
  rw [seriesOutputBlockRoot_eq_runAppendedRoot,
    seriesOutputBlockLeaf_eq_runAppendedLeaf]
  exact OriginalSeriesState.run_rotation_appended_leaf_at
    (OriginalSeriesState.initial input) (seriesSubdivisionSites input k)
      (seriesOutputBlockSiteIndex input k edge block)

/-- Every rotation step preserves the abstract series vertex. -/
theorem seriesOutputDartVertex_rotation
    (input : PlanarPottsInput) (k : ℕ)
    (dart : Fin (seriesSubdivideAllPlanarPottsInput input k).val.dartCount) :
    seriesOutputDartVertex input k
        ((seriesSubdivideAllPlanarPottsInput input k).val.rotation dart) =
      seriesOutputDartVertex input k dart := by
  rcases seriesOutputDart_cases input k dart with
    ⟨old, rfl⟩ | ⟨edge, block, rfl | rfl⟩
  · rw [seriesSubdivideAll_rotation_old,
      seriesOutputDartVertex_old, seriesOutputDartVertex_old]
    congr 1
    apply (canonicalOrbitIndex_eq_iff_sameCycle
      (input.val.rotationPermutation input.property.1) _ _).2
    have hcycle :
        (input.val.rotationPermutation input.property.1).SameCycle
          old (input.val.rotation old) := ⟨1, by simp⟩
    exact hcycle.symm
  · rw [seriesSubdivideAll_rotation_blockRoot,
      seriesOutputDartVertex_blockRoot,
      seriesOutputDartVertex_blockLeaf]
  · rw [seriesSubdivideAll_rotation_blockLeaf,
      seriesOutputDartVertex_blockLeaf,
      seriesOutputDartVertex_blockRoot]

end Undec.Core.Holant.Problem
