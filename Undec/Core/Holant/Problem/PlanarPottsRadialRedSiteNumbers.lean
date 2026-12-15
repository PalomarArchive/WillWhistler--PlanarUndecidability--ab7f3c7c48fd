module

public import Undec.Core.Holant.Problem.PlanarPottsRadialRedEdgeSites
public import Mathlib.Tactic

/-!
# Arithmetic numbers of explicit radial red sites

One red-edge representative in a tile is a boundary mode-two dart
or the side-zero mode-two dart at an internal red site. Their numbers
have direct formulas suitable for a framed numeric site writer.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

/-- A boundary red edge uses its trivalent vertex's mode-two dart. -/
theorem radialTileRedEdgeNumericSite_boundary_val
    (k : ℕ) (port : RadialBoundaryPort k) :
    (radialTileRedEdgeNumericSite k (.inl port)).val =
      3 * (finProdFinEquiv port).val + 2 := by
  simp [radialTileRedEdgeNumericSite,
    radialTileRedEdgeTypedSite,
    radialTileDartNumberEquiv,
    radialTileVertexNumberEquiv,
    finProdFinEquiv, finSumFinEquiv]
  ring

/-- An internal red edge uses its side-zero split vertex. -/
theorem radialTileRedEdgeNumericSite_internal_val
    (k : ℕ) (site : RadialRedSite k) :
    (radialTileRedEdgeNumericSite k (.inr site)).val =
      3 * (4 * k +
        2 * (radialRedSiteNumberEquiv k site).val) + 2 := by
  simp [radialTileRedEdgeNumericSite,
    radialTileRedEdgeTypedSite,
    radialTileDartNumberEquiv,
    radialTileVertexNumberEquiv,
    finProdFinEquiv, finSumFinEquiv, finTwoEquiv]
  ring

/-- Repeated tiles place the boundary site at its tile offset. -/
theorem radialRepeatedRedEdgeNumericSite_boundary_val
    (k : ℕ) (hk : 0 < k) (count : ℕ)
    (tile : Fin count) (port : RadialBoundaryPort k) :
    (radialRepeatedRedEdgeNumericSite k hk count
      tile (.inl port)).val =
      tile.val * RadialTileDartCount k +
        3 * (finProdFinEquiv port).val + 2 := by
  rw [radialRepeatedRedEdgeNumericSite,
    radialRepeatedDart_val,
    radialTileRedEdgeNumericSite_boundary_val]
  ring

/-- Repeated tiles place the internal site at its tile offset. -/
theorem radialRepeatedRedEdgeNumericSite_internal_val
    (k : ℕ) (hk : 0 < k) (count : ℕ)
    (tile : Fin count) (site : RadialRedSite k) :
    (radialRepeatedRedEdgeNumericSite k hk count
      tile (.inr site)).val =
      tile.val * RadialTileDartCount k +
        3 * (4 * k +
          2 * (radialRedSiteNumberEquiv k site).val) + 2 := by
  rw [radialRepeatedRedEdgeNumericSite,
    radialRepeatedDart_val,
    radialTileRedEdgeNumericSite_internal_val]
  ring

/-- Arithmetic index of a red representative within one tile block. -/
def radialTileRedSiteNumber (k red : ℕ) : ℕ :=
  if red < 4 * k then
    3 * red + 2
  else
    3 * (4 * k + 2 * (red - 4 * k)) + 2

theorem radialTileRedEdgeLabelNumberEquiv_boundary_val
    (k : ℕ) (port : RadialBoundaryPort k) :
    (radialTileRedEdgeLabelNumberEquiv k (.inl port)).val =
      (finProdFinEquiv port).val := by
  simp [radialTileRedEdgeLabelNumberEquiv,
    finProdFinEquiv, finSumFinEquiv]

theorem radialTileRedEdgeLabelNumberEquiv_internal_val
    (k : ℕ) (site : RadialRedSite k) :
    (radialTileRedEdgeLabelNumberEquiv k (.inr site)).val =
      4 * k + (radialRedSiteNumberEquiv k site).val := by
  simp [radialTileRedEdgeLabelNumberEquiv,
    finProdFinEquiv, finSumFinEquiv]

/-- The red-index lookup is a fixed arithmetic formula. -/
theorem radialRepeatedRedEdgeNumericSiteAt_val
    (k : ℕ) (hk : 0 < k) (count : ℕ)
    (tile : Fin count)
    (red : Fin (4 * k + RadialRedSiteDartCount k)) :
    (radialRepeatedRedEdgeNumericSiteAt k hk count tile red).val =
      tile.val * RadialTileDartCount k +
        radialTileRedSiteNumber k red.val := by
  obtain ⟨edge, rfl⟩ :=
    (radialTileRedEdgeLabelNumberEquiv k).surjective red
  cases edge with
  | inl port =>
      have hindex :=
        radialTileRedEdgeLabelNumberEquiv_boundary_val k port
      have hlt : (finProdFinEquiv port).val < 4 * k :=
        (finProdFinEquiv port).isLt
      have hlt' : port.2.val + k * port.1.val < 4 * k := by
        simpa [finProdFinEquiv] using hlt
      simp [radialRepeatedRedEdgeNumericSiteAt,
        radialTileRedSiteNumber, hindex, hlt',
        radialRepeatedRedEdgeNumericSite_boundary_val]
      ring
  | inr site =>
      have hindex :=
        radialTileRedEdgeLabelNumberEquiv_internal_val k site
      have hle : 4 * k ≤
          4 * k + (radialRedSiteNumberEquiv k site).val :=
        Nat.le_add_right _ _
      simp [radialRepeatedRedEdgeNumericSiteAt,
        radialTileRedSiteNumber, hindex,
        Nat.not_lt.mpr hle,
        radialRepeatedRedEdgeNumericSite_internal_val]
      ring


end Undec.Core.Holant.Problem
