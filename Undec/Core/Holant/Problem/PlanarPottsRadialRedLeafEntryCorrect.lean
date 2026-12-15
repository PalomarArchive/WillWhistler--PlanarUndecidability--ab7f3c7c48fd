module

public import Undec.Core.Holant.Problem.PlanarPottsRadialRedLeafEntryProgram

/-!
# Red and leaf entries of the certified radial map

The standard-TM2 arithmetic entry agrees with the actual numbered
edge pairing on every red dart and every boundary leaf dart. Blue
pairing entries require the separate successor construction.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

private theorem vertexCount_eq_four_sq
    (k : ℕ) (hk : 0 < k) :
    RadialVertexDartCount k = 4 * k * k := by
  dsimp [RadialVertexDartCount, RadialRedSiteDartCount]
  have hsub : k - 1 + 1 = k := by omega
  nlinarith

private theorem redSiteCount_eq
    (k : ℕ) (hk : 0 < k) :
    RadialRedSiteDartCount k = 2 * k * (k - 1) := by
  dsimp [RadialRedSiteDartCount]
  have hsub : k - 1 + 1 = k := by omega
  nlinarith

private theorem vertexNumber_boundary
    (k : ℕ) (port : RadialBoundaryPort k) :
    (radialTileVertexNumberEquiv k (.inl port)).val =
      (finProdFinEquiv port).val := by
  simp [radialTileVertexNumberEquiv, finProdFinEquiv,
    finSumFinEquiv]

private theorem vertexNumber_internal
    (k : ℕ) (site : RadialRedSite k) (side : Bool) :
    (radialTileVertexNumberEquiv k (.inr (site, side))).val =
      4 * k + 2 * (radialRedSiteNumberEquiv k site).val +
        side.toNat := by
  cases side <;>
    simp [radialTileVertexNumberEquiv, finProdFinEquiv,
      finSumFinEquiv, finTwoEquiv];
    ring

private theorem dartNumber_main
    (k : ℕ) (label : RadialTileVertexLabel k)
    (mode : Fin 3) :
    (radialTileDartNumberEquiv k (.inl (label, mode))).val =
      3 * (radialTileVertexNumberEquiv k label).val +
        mode.val := by
  simp [radialTileDartNumberEquiv, finProdFinEquiv,
    finSumFinEquiv]
  ring

private theorem dartNumber_leaf
    (k : ℕ) (port : RadialBoundaryPort k) :
    (radialTileDartNumberEquiv k (.inr port)).val =
      3 * RadialVertexDartCount k +
        (finProdFinEquiv port).val := by
  simp [radialTileDartNumberEquiv, finProdFinEquiv,
    finSumFinEquiv]
  ring

private theorem redLeafNumber_boundary
    (k : ℕ) (hk : 0 < k)
    (port : RadialBoundaryPort k) :
    radialRedLeafEntryNumber k
      (3 * (finProdFinEquiv port).val + 2) =
      12 * k * k + (finProdFinEquiv port).val := by
  have hport : (finProdFinEquiv port).val < 4 * k :=
    (finProdFinEquiv port).isLt
  have hmain : (finProdFinEquiv port).val < 4 * k * k := by
    have hle : k ≤ k * k := by nlinarith
    have hfour : 4 * k ≤ 4 * k * k := by nlinarith
    exact lt_of_lt_of_le hport hfour
  have hdiv :
      (3 * (finProdFinEquiv port).val + 2) / 3 =
        (finProdFinEquiv port).val := by omega
  have hmod :
      (3 * (finProdFinEquiv port).val + 2) % 3 = 2 := by omega
  unfold radialRedLeafEntryNumber
  rw [hdiv, hmod]
  have hport' : port.2.val + k * port.1.val < 4 * k := by
    simpa [finProdFinEquiv] using hport
  have hmain' :
      port.2.val + k * port.1.val < 4 * k * k := by
    simpa [finProdFinEquiv] using hmain
  simp [hmain', hport']

private theorem redLeafNumber_leaf
    (k : ℕ) (port : RadialBoundaryPort k) :
    radialRedLeafEntryNumber k
      (12 * k * k + (finProdFinEquiv port).val) =
      3 * (finProdFinEquiv port).val + 2 := by
  have hbase : 12 * k * k = 3 * (4 * k * k) := by ring
  have hnot :
      ¬ ((12 * k * k + (finProdFinEquiv port).val) / 3 <
        4 * k * k) := by
    rw [hbase]
    omega
  unfold radialRedLeafEntryNumber
  rw [ite_eq_right hnot]
  rw [hbase]
  omega

private theorem redLeafNumber_internal
    (k : ℕ) (hk : 0 < k)
    (site : RadialRedSite k) (side : Bool) :
    radialRedLeafEntryNumber k
      (3 * (4 * k +
        2 * (radialRedSiteNumberEquiv k site).val +
          side.toNat) + 2) =
      3 * (4 * k +
        2 * (radialRedSiteNumberEquiv k site).val +
          (!side).toNat) + 2 := by
  have hsite :
      (radialRedSiteNumberEquiv k site).val <
        2 * k * (k - 1) := by
    simpa [redSiteCount_eq k hk] using
      (radialRedSiteNumberEquiv k site).isLt
  cases side
  · have hmain :
        4 * k + 2 * (radialRedSiteNumberEquiv k site).val <
          4 * k * k := by
      have hsub : k - 1 + 1 = k := by omega
      nlinarith
    have hdiv :
        (3 * (4 * k +
          2 * (radialRedSiteNumberEquiv k site).val) + 2) / 3 =
          4 * k + 2 * (radialRedSiteNumberEquiv k site).val := by omega
    have hmod :
        (3 * (4 * k +
          2 * (radialRedSiteNumberEquiv k site).val) + 2) % 3 = 2 := by
      omega
    have hnotBoundary :
        ¬ (4 * k + 2 * (radialRedSiteNumberEquiv k site).val <
          4 * k) := by omega
    simp only [Bool.toNat_false, Bool.not_false,
      Bool.toNat_true, add_zero]
    unfold radialRedLeafEntryNumber
    rw [hdiv, hmod]
    simp [hmain, hnotBoundary]
    omega
  · have hmain :
        4 * k + 2 * (radialRedSiteNumberEquiv k site).val + 1 <
          4 * k * k := by
      have hsub : k - 1 + 1 = k := by omega
      nlinarith
    have hdiv :
        (3 * (4 * k +
          2 * (radialRedSiteNumberEquiv k site).val + 1) + 2) / 3 =
          4 * k +
            2 * (radialRedSiteNumberEquiv k site).val + 1 := by omega
    have hmod :
        (3 * (4 * k +
          2 * (radialRedSiteNumberEquiv k site).val + 1) + 2) % 3 = 2 := by
      omega
    have hnotBoundary :
        ¬ (4 * k + 2 * (radialRedSiteNumberEquiv k site).val + 1 <
          4 * k) := by omega
    have hparity :
        (4 * k + 2 * (radialRedSiteNumberEquiv k site).val + 1 -
          4 * k) % 2 ≠ 0 := by omega
    simp only [Bool.toNat_true, Bool.not_true,
      Bool.toNat_false]
    unfold radialRedLeafEntryNumber
    rw [hdiv, hmod]
    simp [hmain, hnotBoundary, hparity]
    omega

/-- The printed arithmetic entry is the certified boundary red pairing. -/
theorem radialRedLeafEntryProgram_boundary
    (k : ℕ) (hk : 0 < k)
    (port : RadialBoundaryPort k) :
    radialRedLeafEntryProgram.run
      (k, (radialTileDartNumberEquiv k
        (.inl (.inl port, 2))).val) =
      ((radialTileArithmeticMapCode k hk).pairing
        (radialTileDartNumberEquiv k
          (.inl (.inl port, 2)))).val := by
  rw [radialRedLeafEntryProgram_run,
    radialTileArithmeticMapCode_pairing_encode]
  change radialRedLeafEntryNumber k
    (radialTileDartNumberEquiv k
      (.inl (.inl port, 2))).val =
    (radialTileDartNumberEquiv k (.inr port)).val
  rw [dartNumber_main, vertexNumber_boundary,
    dartNumber_leaf]
  simpa [vertexCount_eq_four_sq k hk,
    show 3 * (4 * k * k) = 12 * k * k by ring] using
    redLeafNumber_boundary k hk port

/-- The printed arithmetic entry is the certified internal red pairing. -/
theorem radialRedLeafEntryProgram_internal
    (k : ℕ) (hk : 0 < k)
    (site : RadialRedSite k) (side : Bool) :
    radialRedLeafEntryProgram.run
      (k, (radialTileDartNumberEquiv k
        (.inl (.inr (site, side), 2))).val) =
      ((radialTileArithmeticMapCode k hk).pairing
        (radialTileDartNumberEquiv k
          (.inl (.inr (site, side), 2)))).val := by
  rw [radialRedLeafEntryProgram_run,
    radialTileArithmeticMapCode_pairing_encode]
  change radialRedLeafEntryNumber k
    (radialTileDartNumberEquiv k
      (.inl (.inr (site, side), 2))).val =
    (radialTileDartNumberEquiv k
      (.inl (.inr (site, !side), 2))).val
  rw [dartNumber_main, vertexNumber_internal,
    dartNumber_main, vertexNumber_internal]
  exact redLeafNumber_internal k hk site side

/-- The printed arithmetic entry is the certified boundary leaf pairing. -/
theorem radialRedLeafEntryProgram_leaf
    (k : ℕ) (hk : 0 < k)
    (port : RadialBoundaryPort k) :
    radialRedLeafEntryProgram.run
      (k, (radialTileDartNumberEquiv k
        (.inr port)).val) =
      ((radialTileArithmeticMapCode k hk).pairing
        (radialTileDartNumberEquiv k
          (.inr port))).val := by
  rw [radialRedLeafEntryProgram_run,
    radialTileArithmeticMapCode_pairing_encode]
  change radialRedLeafEntryNumber k
    (radialTileDartNumberEquiv k (.inr port)).val =
    (radialTileDartNumberEquiv k
      (.inl (.inl port, 2))).val
  rw [dartNumber_leaf, vertexCount_eq_four_sq k hk,
    dartNumber_main, vertexNumber_boundary]
  simpa [show 3 * (4 * k * k) =
    12 * k * k by ring] using redLeafNumber_leaf k port

end Undec.Core.Holant.Problem
