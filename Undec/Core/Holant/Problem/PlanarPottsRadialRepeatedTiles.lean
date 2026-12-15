module

public import Undec.Core.Holant.Problem.PlanarPottsRadialArithmeticMapCode
public import Undec.Core.Holant.Source.MapDisjointSumPlanar

/-!
# Disjoint numbered radial tiles

The repeated map is a componentwise planar base for leaf joins. Each
copy occupies a consecutive dart interval and retains its certified
tile rotation and pairing.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source

/-- The empty closed map has no darts. -/
def emptyRadialMapCode : MapCode where
  dartCount := 0
  rotation := id
  pairing := id

theorem emptyRadialMapCode_isPlanar :
    emptyRadialMapCode.IsPlanar := by
  decide

/-- Numbered disjoint sum of `count` copies of the positive-width
radial tile. -/
def repeatedRadialTileMapCode (k : ℕ) (hk : 0 < k) :
    ℕ → MapCode
  | 0 => emptyRadialMapCode
  | count + 1 =>
      (repeatedRadialTileMapCode k hk count).disjointSum
        (radialTileArithmeticMapCode k hk)

@[simp] theorem repeatedRadialTileMapCode_dartCount
    (k : ℕ) (hk : 0 < k) (count : ℕ) :
    (repeatedRadialTileMapCode k hk count).dartCount =
      count * RadialTileDartCount k := by
  induction count with
  | zero => simp [repeatedRadialTileMapCode, emptyRadialMapCode]
  | succ count ih =>
      change (repeatedRadialTileMapCode k hk count).dartCount +
        RadialTileDartCount k =
          (count + 1) * RadialTileDartCount k
      rw [ih]
      simp [Nat.succ_mul]

/-- Disjoint copies preserve the tile's componentwise genus zero. -/
theorem repeatedRadialTileMapCode_isPlanar
    (k : ℕ) (hk : 0 < k) (count : ℕ) :
    (repeatedRadialTileMapCode k hk count).IsPlanar := by
  induction count with
  | zero => exact emptyRadialMapCode_isPlanar
  | succ count ih =>
      apply MapCode.disjointSum_isPlanar
      · exact ih
      · exact (MapCode.isPlanar_iff_isPlane_of_connected
          (radialTileArithmeticMapCode k hk)
          (radialTileArithmeticMapCode_isPlane k hk).2.2.1
          (radialTileArithmeticMapCode_isPlane k hk).2.1).mpr
          (radialTileArithmeticMapCode_isPlane k hk)

/-- Each certified tile contributes exactly one connected component
before its boundary leaves are joined. -/
theorem repeatedRadialTileMapCode_componentCount
    (k : ℕ) (hk : 0 < k) (count : ℕ) :
    (repeatedRadialTileMapCode k hk count).componentCount =
      count := by
  induction count with
  | zero =>
      change emptyRadialMapCode.componentCount = 0
      decide
  | succ count ih =>
      let tile := radialTileArithmeticMapCode k hk
      have htile : tile.IsPlane :=
        radialTileArithmeticMapCode_isPlane k hk
      have hcomponents : tile.componentCount = 1 :=
        MapCode.componentCount_eq_one_of_connected
          tile htile.2.2.1 htile.2.1
      change ((repeatedRadialTileMapCode k hk count).disjointSum
        tile).componentCount = count + 1
      rw [MapCode.disjointSum_componentCount
        (repeatedRadialTileMapCode k hk count) tile
        (repeatedRadialTileMapCode_isPlanar k hk count).1
        htile.1, ih, hcomponents]

theorem repeatedRadialTileMapCode_vertexCount
    (k : ℕ) (hk : 0 < k) (count : ℕ) :
    (repeatedRadialTileMapCode k hk count).vertexCount =
      count * (radialTileArithmeticMapCode k hk).vertexCount := by
  induction count with
  | zero =>
      simp only [Nat.zero_mul]
      change emptyRadialMapCode.vertexCount = 0
      decide
  | succ count ih =>
      change ((repeatedRadialTileMapCode k hk count).disjointSum
        (radialTileArithmeticMapCode k hk)).vertexCount = _
      rw [MapCode.disjointSum_vertexCount _ _
        (repeatedRadialTileMapCode_isPlanar k hk count).1
        (radialTileArithmeticMapCode_isPlane k hk).1, ih]
      simp [Nat.succ_mul]

theorem repeatedRadialTileMapCode_edgeCount
    (k : ℕ) (hk : 0 < k) (count : ℕ) :
    (repeatedRadialTileMapCode k hk count).edgeCount =
      count * (radialTileArithmeticMapCode k hk).edgeCount := by
  induction count with
  | zero =>
      simp only [Nat.zero_mul]
      change emptyRadialMapCode.edgeCount = 0
      decide
  | succ count ih =>
      change ((repeatedRadialTileMapCode k hk count).disjointSum
        (radialTileArithmeticMapCode k hk)).edgeCount = _
      rw [MapCode.disjointSum_edgeCount _ _
        (repeatedRadialTileMapCode_isPlanar k hk count).1
        (radialTileArithmeticMapCode_isPlane k hk).1, ih]
      simp [Nat.succ_mul]

theorem repeatedRadialTileMapCode_faceCount
    (k : ℕ) (hk : 0 < k) (count : ℕ) :
    (repeatedRadialTileMapCode k hk count).faceCount =
      count * (radialTileArithmeticMapCode k hk).faceCount := by
  induction count with
  | zero =>
      simp only [Nat.zero_mul]
      change emptyRadialMapCode.faceCount = 0
      decide
  | succ count ih =>
      change ((repeatedRadialTileMapCode k hk count).disjointSum
        (radialTileArithmeticMapCode k hk)).faceCount = _
      rw [MapCode.disjointSum_faceCount _ _
        (repeatedRadialTileMapCode_isPlanar k hk count).1
        (radialTileArithmeticMapCode_isPlane k hk).1, ih]
      simp [Nat.succ_mul]

end Undec.Core.Holant.Problem
