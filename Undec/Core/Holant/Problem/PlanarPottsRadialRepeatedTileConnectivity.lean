module

public import Undec.Core.Holant.Problem.PlanarPottsRadialIndexedLeafPairs
public import Undec.Core.Holant.Source.MapDisjointSumConnectedSides

/-!
# Connectivity inside each repeated radial tile

Every numbered radial tile is a connected component of the repeated
base map. The statement uses the same block dart numbering as the
source-indexed leaf pairs.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source

theorem radialRepeatedDart_sameTile_connected
    (k : ℕ) (hk : 0 < k) (count : ℕ)
    (tile : Fin count)
    (first second : Fin (RadialTileDartCount k)) :
    ((repeatedRadialTileMapCode k hk count).componentPermutationSystem
      (repeatedRadialTileMapCode_isPlanar k hk count).1).Connected
      (radialRepeatedDart k hk count tile first)
      (radialRepeatedDart k hk count tile second) := by
  induction count with
  | zero => exact Fin.elim0 tile
  | succ count ih =>
      by_cases hlt : tile.val < count
      · let oldTile : Fin count := ⟨tile.val, hlt⟩
        have hfirst : radialRepeatedDart k hk (count + 1) tile first =
            finSumFinEquiv (Sum.inl
              (radialRepeatedDart k hk count oldTile first)) := by
          apply Fin.ext
          simp only [radialRepeatedDart_val, finSumFinEquiv_apply_left,
            Fin.val_castAdd]
          rfl
        have hsecond : radialRepeatedDart k hk (count + 1) tile second =
            finSumFinEquiv (Sum.inl
              (radialRepeatedDart k hk count oldTile second)) := by
          apply Fin.ext
          simp only [radialRepeatedDart_val, finSumFinEquiv_apply_left,
            Fin.val_castAdd]
          rfl
        rw [hfirst, hsecond]
        exact (MapCode.disjointSum_connected_left_iff
          (repeatedRadialTileMapCode k hk count)
          (radialTileArithmeticMapCode k hk)
          (repeatedRadialTileMapCode_isPlanar k hk count).1
          (radialTileArithmeticMapCode_isPlane k hk).1
          (radialRepeatedDart k hk count oldTile first)
          (radialRepeatedDart k hk count oldTile second)).2
          (ih oldTile)
      · have heq : tile.val = count := by omega
        have hfirst : radialRepeatedDart k hk (count + 1) tile first =
            finSumFinEquiv (Sum.inr first) := by
          apply Fin.ext
          simp only [radialRepeatedDart_val, finSumFinEquiv_apply_right,
            Fin.val_natAdd, repeatedRadialTileMapCode_dartCount]
          simp [heq]
        have hsecond : radialRepeatedDart k hk (count + 1) tile second =
            finSumFinEquiv (Sum.inr second) := by
          apply Fin.ext
          simp only [radialRepeatedDart_val, finSumFinEquiv_apply_right,
            Fin.val_natAdd, repeatedRadialTileMapCode_dartCount]
          simp [heq]
        rw [hfirst, hsecond]
        exact (MapCode.disjointSum_connected_right_iff
          (repeatedRadialTileMapCode k hk count)
          (radialTileArithmeticMapCode k hk)
          (repeatedRadialTileMapCode_isPlanar k hk count).1
          (radialTileArithmeticMapCode_isPlane k hk).1
          first second).2
          (((radialTileArithmeticMapCode k hk).mem_reachableFrom_iff_eqvGen
            (radialTileArithmeticMapCode_isPlane k hk).1 first second).1
            ((radialTileArithmeticMapCode_isPlane k hk).2.2.1 first second))

end Undec.Core.Holant.Problem
