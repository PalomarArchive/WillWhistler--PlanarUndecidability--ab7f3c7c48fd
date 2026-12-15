module

public import Undec.Core.Holant.Problem.PlanarPottsRadialBoundaryLeafFirstReturn
public import Undec.Core.Holant.Source.PermutationFirstReturnEmbeddingSum
public import Undec.Core.Holant.Source.PermutationFirstReturnEmbeddingComposition

/-!
# Boundary-leaf first returns across disjoint radial tiles

Repeated disjoint tile maps carry a recursively indexed boundary-port
section. Its first return acts by the tile's cyclic boundary order in
each summand.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open Undec.Core.Holant.Source.Permutation
open Equiv Equiv.Perm

/-- Recursive carrier of boundary ports for `count` tiles. -/
def RadialRepeatedBoundaryPort (k : ℕ) : ℕ → Type
  | 0 => Empty
  | count + 1 =>
      RadialRepeatedBoundaryPort k count ⊕ RadialBoundaryPort k

/-- The independent boundary successors of the tile copies. -/
def radialRepeatedBoundaryNext
    (k : ℕ) (hk : 0 < k) :
    (count : ℕ) → Equiv.Perm (RadialRepeatedBoundaryPort k count)
  | 0 => Equiv.refl Empty
  | count + 1 =>
      Equiv.Perm.sumCongr (radialRepeatedBoundaryNext k hk count)
        (radialBoundaryNext k)

/-- Embed each recursively indexed port at its actual numbered leaf
dart in the repeated disjoint tile map. -/
def radialRepeatedBoundaryLeaf
    (k : ℕ) (hk : 0 < k) :
    (count : ℕ) → RadialRepeatedBoundaryPort k count →
      Fin (repeatedRadialTileMapCode k hk count).dartCount
  | 0, port => nomatch port
  | count + 1, .inl port =>
      finSumFinEquiv (Sum.inl (radialRepeatedBoundaryLeaf k hk count port))
  | _count + 1, .inr port =>
      finSumFinEquiv (Sum.inr (radialLocalLeafDart k port))

/-- The face permutation of the disjoint tile map first returns to
its physical leaves by the independent boundary successors. -/
theorem radialRepeatedBoundaryLeaf_firstReturn
    (k : ℕ) (hk : 0 < k) (count : ℕ) :
    FirstReturnOnEmbedding
      ((repeatedRadialTileMapCode k hk count).facePermutation
        (repeatedRadialTileMapCode_isPlanar k hk count).1)
      (radialRepeatedBoundaryNext k hk count)
      (radialRepeatedBoundaryLeaf k hk count) := by
  induction count with
  | zero =>
      intro port
      exact port.elim
  | succ count ih =>
      let old := repeatedRadialTileMapCode k hk count
      let tile := radialTileArithmeticMapCode k hk
      let hOld := (repeatedRadialTileMapCode_isPlanar k hk count).1
      let hTile := (radialTileArithmeticMapCode_isPlane k hk).1
      let hJoined := (repeatedRadialTileMapCode_isPlanar k hk (count + 1)).1
      have hconj (dart : Fin old.dartCount ⊕ Fin tile.dartCount) :
          (old.disjointSum tile).facePermutation hJoined
              (finSumFinEquiv dart) =
            finSumFinEquiv
              ((Equiv.Perm.sumCongr
                (old.facePermutation hOld)
                (tile.facePermutation hTile)) dart) := by
        cases dart with
        | inl dart =>
            exact (old.disjointSum_facePermutation_left tile
              hOld hTile dart)
        | inr dart =>
            exact (old.disjointSum_facePermutation_right tile
              hOld hTile dart)
      have hsum := FirstReturnOnEmbedding.sumCongr
        (old.facePermutation hOld) (tile.facePermutation hTile)
        (radialRepeatedBoundaryNext k hk count)
        (radialBoundaryNext k)
        (radialRepeatedBoundaryLeaf k hk count)
        (radialLocalLeafDart k)
        ih (radialTileArithmeticMapCode_boundaryLeaf_firstReturn k hk)
      have htransport := FirstReturnOnEmbedding.transportAmbient
        (Equiv.Perm.sumCongr (old.facePermutation hOld)
          (tile.facePermutation hTile))
        ((old.disjointSum tile).facePermutation hJoined)
        (Equiv.Perm.sumCongr (radialRepeatedBoundaryNext k hk count)
          (radialBoundaryNext k))
        (Sum.elim
          (Sum.inl ∘ radialRepeatedBoundaryLeaf k hk count)
          (Sum.inr ∘ radialLocalLeafDart k))
        finSumFinEquiv hconj hsum
      change FirstReturnOnEmbedding
        ((old.disjointSum tile).facePermutation hJoined)
        (Equiv.Perm.sumCongr (radialRepeatedBoundaryNext k hk count)
          (radialBoundaryNext k))
        (radialRepeatedBoundaryLeaf k hk (count + 1))
      have hemb :
          radialRepeatedBoundaryLeaf k hk (count + 1) =
            (finSumFinEquiv ∘ Sum.elim
              (Sum.inl ∘ radialRepeatedBoundaryLeaf k hk count)
              (Sum.inr ∘ radialLocalLeafDart k)) := by
        funext port
        cases port <;> rfl
      rw [hemb]
      exact htransport


end Undec.Core.Holant.Problem
