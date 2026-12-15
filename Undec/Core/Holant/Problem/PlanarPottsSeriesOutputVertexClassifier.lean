module

public import Undec.Core.Holant.Problem.PlanarPottsSeriesRepresentativeMap
public import Undec.Core.Holant.Problem.FiniteMultigraphSeriesRank

/-!
# Classifying vertices in the public series output

Old numeric darts belong to their original rotation orbit. The two darts
in each appended block belong to one new vertex, indexed by the
original sorted edge occurrence and its path position. This file first
establishes the exact numeric classifier. Its compatibility with
rotation, pairing, and selected-component quotients is proved later.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open EdgeOccurrenceGraph

/-- The final dart count written using the sorted original edge list. -/
theorem seriesSubdivideAll_dartCount_sorted
    (input : PlanarPottsInput) (k : ℕ) :
    (seriesSubdivideAllPlanarPottsInput input k).val.dartCount =
      input.val.dartCount +
        2 * (planarPottsSortedEdgeRepresentatives input.val).length * k := by
  rw [seriesSubdivideAll_dartCount,
    planarPottsSortedEdgeRepresentatives_length]

/-- Convert an append-block number to its path vertex. -/
def seriesOutputBlockVertex
    (input : PlanarPottsInput) (k : ℕ)
    (block : Fin
      ((planarPottsSortedEdgeRepresentatives input.val).length * k)) :
    SeriesVertex
      (Fin (planarPottsCanonicalVertexCount input))
      (Fin (planarPottsSortedEdgeRepresentatives input.val).length) k :=
  let edgeBlock := finProdFinEquiv.symm block
  Sum.inr (edgeBlock.1,
    ⟨k - edgeBlock.2.val - 1, by omega⟩)

theorem seriesOutputBlockVertex_apply
    (input : PlanarPottsInput) (k : ℕ)
    (edge : Fin (planarPottsSortedEdgeRepresentatives input.val).length)
    (block : Fin k) :
    seriesOutputBlockVertex input k (finProdFinEquiv (edge, block)) =
      Sum.inr (edge, ⟨k - block.val - 1, by omega⟩) := by
  simp [seriesOutputBlockVertex]

/-- Classify an output dart as an old rotation-orbit vertex or an
appended two-dart vertex. Append order is opposite path order. -/
noncomputable def seriesOutputDartVertex
    (input : PlanarPottsInput) (k : ℕ)
    (dart : Fin (seriesSubdivideAllPlanarPottsInput input k).val.dartCount) :
    SeriesVertex
      (Fin (planarPottsCanonicalVertexCount input))
      (Fin (planarPottsSortedEdgeRepresentatives input.val).length) k :=
  if hold : dart.val < input.val.dartCount then
    Sum.inl (canonicalOrbitIndex
      (input.val.rotationPermutation input.property.1)
      ⟨dart.val, hold⟩)
  else
    let block : Fin
        ((planarPottsSortedEdgeRepresentatives input.val).length * k) :=
      ⟨(dart.val - input.val.dartCount) / 2, by
        have hcount :
            (seriesSubdivideAllPlanarPottsInput input k).val.dartCount =
              input.val.dartCount +
                2 * ((planarPottsSortedEdgeRepresentatives input.val).length * k) := by
          rw [seriesSubdivideAll_dartCount_sorted]
          ring
        have hdart : dart.val < input.val.dartCount +
            2 * ((planarPottsSortedEdgeRepresentatives input.val).length * k) := by
          simpa only [hcount] using dart.isLt
        omega⟩
    seriesOutputBlockVertex input k block

/-- The low dart of one appended block. -/
def seriesOutputBlockRoot
    (input : PlanarPottsInput) (k : ℕ)
    (edge : Fin (planarPottsSortedEdgeRepresentatives input.val).length)
    (block : Fin k) :
    Fin (seriesSubdivideAllPlanarPottsInput input k).val.dartCount :=
  ⟨input.val.dartCount + 2 * (edge.val * k + block.val), by
    have hcount :
        (seriesSubdivideAllPlanarPottsInput input k).val.dartCount =
          input.val.dartCount +
            2 * ((planarPottsSortedEdgeRepresentatives input.val).length * k) := by
      rw [seriesSubdivideAll_dartCount_sorted]
      ring
    rw [hcount]
    have hpair := (finProdFinEquiv (edge, block)).isLt
    change block.val + k * edge.val <
      (planarPottsSortedEdgeRepresentatives input.val).length * k at hpair
    have hcomm : k * edge.val = edge.val * k := Nat.mul_comm _ _
    omega⟩

/-- The high dart of one appended block. -/
def seriesOutputBlockLeaf
    (input : PlanarPottsInput) (k : ℕ)
    (edge : Fin (planarPottsSortedEdgeRepresentatives input.val).length)
    (block : Fin k) :
    Fin (seriesSubdivideAllPlanarPottsInput input k).val.dartCount :=
  ⟨input.val.dartCount + 2 * (edge.val * k + block.val) + 1, by
    have hcount :
        (seriesSubdivideAllPlanarPottsInput input k).val.dartCount =
          input.val.dartCount +
            2 * ((planarPottsSortedEdgeRepresentatives input.val).length * k) := by
      rw [seriesSubdivideAll_dartCount_sorted]
      ring
    rw [hcount]
    have hpair := (finProdFinEquiv (edge, block)).isLt
    change block.val + k * edge.val <
      (planarPottsSortedEdgeRepresentatives input.val).length * k at hpair
    have hcomm : k * edge.val = edge.val * k := Nat.mul_comm _ _
    omega⟩

/-- Original numeric darts retain their canonical old vertex. -/
theorem seriesOutputDartVertex_old
    (input : PlanarPottsInput) (k : ℕ)
    (dart : Fin input.val.dartCount) :
    seriesOutputDartVertex input k
      ((seriesSubdivideAllState input k).oldDart dart) =
        Sum.inl (canonicalOrbitIndex
          (input.val.rotationPermutation input.property.1) dart) := by
  unfold seriesOutputDartVertex
  have hval := seriesSubdivideAll_oldDart_val input k dart
  split_ifs with h
  · congr 1
    apply congrArg
      (canonicalOrbitIndex
        (input.val.rotationPermutation input.property.1))
    apply Fin.ext
    exact hval
  · omega

/-- Both darts of block `(edge, block)` classify to the internal
vertex at path index `k-block-1`. -/
theorem seriesOutputDartVertex_blockRoot
    (input : PlanarPottsInput) (k : ℕ)
    (edge : Fin (planarPottsSortedEdgeRepresentatives input.val).length)
    (block : Fin k) :
    seriesOutputDartVertex input k
      (seriesOutputBlockRoot input k edge block) =
        Sum.inr (edge, ⟨k - block.val - 1, by omega⟩) := by
  unfold seriesOutputDartVertex
  have hnot : ¬ (seriesOutputBlockRoot input k edge block).val <
      input.val.dartCount := by
    change ¬ input.val.dartCount + 2 * (edge.val * k + block.val) <
      input.val.dartCount
    omega
  simp only [dite_eq_right hnot]
  change seriesOutputBlockVertex input k
      ⟨((seriesOutputBlockRoot input k edge block).val -
          input.val.dartCount) / 2, by
        have hpair := (finProdFinEquiv (edge, block)).isLt
        change block.val + k * edge.val <
          (planarPottsSortedEdgeRepresentatives input.val).length * k at hpair
        have hcomm : k * edge.val = edge.val * k := Nat.mul_comm _ _
        change (input.val.dartCount + 2 * (edge.val * k + block.val) -
          input.val.dartCount) / 2 <
          (planarPottsSortedEdgeRepresentatives input.val).length * k
        omega⟩ = _
  have hblock :
      (⟨((seriesOutputBlockRoot input k edge block).val -
          input.val.dartCount) / 2, by
          have hpair := (finProdFinEquiv (edge, block)).isLt
          change block.val + k * edge.val <
            (planarPottsSortedEdgeRepresentatives input.val).length * k at hpair
          have hcomm : k * edge.val = edge.val * k := Nat.mul_comm _ _
          change (input.val.dartCount + 2 * (edge.val * k + block.val) -
            input.val.dartCount) / 2 <
            (planarPottsSortedEdgeRepresentatives input.val).length * k
          omega⟩ : Fin
        ((planarPottsSortedEdgeRepresentatives input.val).length * k)) =
      finProdFinEquiv (edge, block) := by
    apply Fin.ext
    change (input.val.dartCount + 2 * (edge.val * k + block.val) -
      input.val.dartCount) / 2 = block.val + k * edge.val
    have hcomm : k * edge.val = edge.val * k := Nat.mul_comm _ _
    omega
  rw [hblock]
  exact seriesOutputBlockVertex_apply input k edge block

/-- The high dart has the same internal-vertex classifier. -/
theorem seriesOutputDartVertex_blockLeaf
    (input : PlanarPottsInput) (k : ℕ)
    (edge : Fin (planarPottsSortedEdgeRepresentatives input.val).length)
    (block : Fin k) :
    seriesOutputDartVertex input k
      (seriesOutputBlockLeaf input k edge block) =
        Sum.inr (edge, ⟨k - block.val - 1, by omega⟩) := by
  unfold seriesOutputDartVertex
  have hnot : ¬ (seriesOutputBlockLeaf input k edge block).val <
      input.val.dartCount := by
    change ¬ input.val.dartCount + 2 * (edge.val * k + block.val) + 1 <
      input.val.dartCount
    omega
  simp only [dite_eq_right hnot]
  change seriesOutputBlockVertex input k
      ⟨((seriesOutputBlockLeaf input k edge block).val -
          input.val.dartCount) / 2, by
        have hpair := (finProdFinEquiv (edge, block)).isLt
        change block.val + k * edge.val <
          (planarPottsSortedEdgeRepresentatives input.val).length * k at hpair
        have hcomm : k * edge.val = edge.val * k := Nat.mul_comm _ _
        change (input.val.dartCount + 2 * (edge.val * k + block.val) + 1 -
          input.val.dartCount) / 2 <
          (planarPottsSortedEdgeRepresentatives input.val).length * k
        omega⟩ = _
  have hblock :
      (⟨((seriesOutputBlockLeaf input k edge block).val -
          input.val.dartCount) / 2, by
          have hpair := (finProdFinEquiv (edge, block)).isLt
          change block.val + k * edge.val <
            (planarPottsSortedEdgeRepresentatives input.val).length * k at hpair
          have hcomm : k * edge.val = edge.val * k := Nat.mul_comm _ _
          change (input.val.dartCount + 2 * (edge.val * k + block.val) + 1 -
            input.val.dartCount) / 2 <
            (planarPottsSortedEdgeRepresentatives input.val).length * k
          omega⟩ : Fin
        ((planarPottsSortedEdgeRepresentatives input.val).length * k)) =
      finProdFinEquiv (edge, block) := by
    apply Fin.ext
    change (input.val.dartCount + 2 * (edge.val * k + block.val) + 1 -
      input.val.dartCount) / 2 = block.val + k * edge.val
    have hcomm : k * edge.val = edge.val * k := Nat.mul_comm _ _
    omega
  rw [hblock]
  exact seriesOutputBlockVertex_apply input k edge block

/-- Every abstract series vertex has a dart in the certified public
output. The original vertex is represented by its canonical seed;
an internal vertex is represented by its low append-block dart. -/
theorem seriesOutputDartVertex_surjective
    (input : PlanarPottsInput) (k : ℕ) :
    Function.Surjective (seriesOutputDartVertex input k) := by
  intro vertex
  rcases vertex with old | ⟨edge, position⟩
  · refine ⟨(seriesSubdivideAllState input k).oldDart
      ((canonicalOrbitSeeds
        (input.val.rotationPermutation input.property.1)).get old), ?_⟩
    rw [seriesOutputDartVertex_old]
    exact congrArg Sum.inl
      (canonicalOrbitIndex_get
        (input.val.rotationPermutation input.property.1) old)
  · let block : Fin k := ⟨k - position.val - 1, by omega⟩
    refine ⟨seriesOutputBlockRoot input k edge block, ?_⟩
    rw [seriesOutputDartVertex_blockRoot]
    congr 2
    apply Fin.ext
    dsimp [block]
    omega

end Undec.Core.Holant.Problem
