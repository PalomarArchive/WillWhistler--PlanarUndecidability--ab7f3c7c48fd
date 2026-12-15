module

public import Undec.Core.Holant.Problem.PlanarPottsRadialBandCoverage
public import Undec.Core.Holant.Problem.PlanarPottsRadialBandAdjacency

/-!
# Connectivity of the unswitched radial bands

The checked local blue edges join the rails into one cycle per band.
This file first follows the left rail from the top boundary, then
follows the right rail. The coverage theorem says that these paths
reach every half with the same band label.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

private theorem connected_trans {k : ℕ}
    {first middle last : RadialSquareHalf k}
    (hfirst : radialSquareBlueConnected k first middle)
    (hlast : radialSquareBlueConnected k middle last) :
    radialSquareBlueConnected k first last :=
  Relation.EqvGen.trans first middle last hfirst hlast

private theorem connected_of_edge {k : ℕ}
    {first second : RadialSquareHalf k}
    (edge : RadialSquareBlueEdge k)
    (hsource : edge.sourceHalf = first)
    (htarget : edge.targetHalf = second) :
    radialSquareBlueConnected k first second := by
  simpa [hsource, htarget] using radialSquareBlueConnected_edge edge

/-- Starting at the top boundary, all left-rail vertices can be
reached by alternating through southwest middle halves. -/
theorem radialBandTop_connected_left (k j : ℕ) (hj : j < k) :
    ∀ t (ht : t < k),
      radialSquareBlueConnected k (radialBandTop k j hj)
        (radialBandLeft k j t hj ht) := by
  intro t
  induction t with
  | zero =>
      intro ht
      obtain ⟨hsource, htarget⟩ :=
        radialBandLeftTopEdge_endpoints k j hj
      exact (connected_of_edge (radialBandLeftTopEdge k j hj)
        hsource htarget).symm
  | succ t ih =>
      intro ht
      have hprev : t < k := by omega
      have hdown : radialSquareBlueConnected k
          (radialBandLeft k j t hj hprev)
          (radialBandMiddleSouthwest k j (t + 1) hj
            (by omega) ht) := by
        exact connected_of_edge
          (radialBandLeftDownInteriorEdge k j t hj ht)
          (radialBandLeftDownInteriorEdge_source k j t hj ht)
          (radialBandLeftDownInteriorEdge_target k j t hj ht)
      have hup : radialSquareBlueConnected k
          (radialBandLeft k j (t + 1) hj ht)
          (radialBandMiddleSouthwest k j (t + 1) hj
            (by omega) ht) := by
        obtain ⟨hsource, htarget⟩ :=
          radialBandLeftUpInteriorEdge_endpoints k j (t + 1)
            hj (by omega) ht
        exact connected_of_edge
          (radialBandLeftUpInteriorEdge k j (t + 1)
            hj (by omega) ht) hsource htarget
      exact connected_trans (ih hprev)
        (connected_trans hdown hup.symm)

theorem radialBandTop_connected_middleSouthwest
    (k j t : ℕ) (hj : j < k) (ht0 : 0 < t) (ht : t < k) :
    radialSquareBlueConnected k (radialBandTop k j hj)
      (radialBandMiddleSouthwest k j t hj ht0 ht) := by
  obtain ⟨hsource, htarget⟩ :=
    radialBandLeftUpInteriorEdge_endpoints k j t hj ht0 ht
  exact connected_trans
    (radialBandTop_connected_left k j hj t ht)
    (connected_of_edge (radialBandLeftUpInteriorEdge k j t
      hj ht0 ht) hsource htarget)

theorem radialBandTop_connected_bottom
    (k j : ℕ) (hj : j < k) :
    radialSquareBlueConnected k (radialBandTop k j hj)
      (radialBandBottom k j hj) := by
  have hlast : k - 1 < k := by omega
  obtain ⟨hsource, htarget⟩ :=
    radialBandLeftBottomEdge_endpoints k j hj
  exact connected_trans
    (radialBandTop_connected_left k j hj (k - 1) hlast)
    (connected_of_edge (radialBandLeftBottomEdge k j hj)
      hsource htarget)

/-- Starting at the top boundary, all right-rail vertices can be
reached by alternating through northeast middle halves. -/
theorem radialBandTop_connected_right (k j : ℕ) (hj : j < k) :
    ∀ t (ht : t < k),
      radialSquareBlueConnected k (radialBandTop k j hj)
        (radialBandRight k j t hj ht) := by
  intro t
  induction t with
  | zero =>
      intro ht
      exact connected_of_edge
        (radialBandRightLowerEdge k j 0 hj ht)
        (radialBandRightLowerEdge_source_top k j hj)
        (radialBandRightLowerEdge_target k j 0 hj ht)
  | succ t ih =>
      intro ht
      have hprev : t < k := by omega
      have hupper : radialSquareBlueConnected k
          (radialBandMiddleNortheast k j (t + 1) hj
            (by omega) ht)
          (radialBandRight k j t hj hprev) := by
        exact connected_of_edge
          (radialBandRightUpperEdge k j t hj hprev)
          (radialBandRightUpperEdge_source_middle k j t hj ht)
          (radialBandRightUpperEdge_target k j t hj hprev)
      have hlower : radialSquareBlueConnected k
          (radialBandMiddleNortheast k j (t + 1) hj
            (by omega) ht)
          (radialBandRight k j (t + 1) hj ht) := by
        exact connected_of_edge
          (radialBandRightLowerEdge k j (t + 1) hj ht)
          (radialBandRightLowerEdge_source_middle k j
            (t + 1) hj (by omega) ht)
          (radialBandRightLowerEdge_target k j (t + 1) hj ht)
      exact connected_trans (ih hprev)
        (connected_trans hupper.symm hlower)

theorem radialBandTop_connected_middleNortheast
    (k j t : ℕ) (hj : j < k) (ht0 : 0 < t) (ht : t < k) :
    radialSquareBlueConnected k (radialBandTop k j hj)
      (radialBandMiddleNortheast k j t hj ht0 ht) := by
  exact connected_trans
    (radialBandTop_connected_right k j hj t ht)
    (connected_of_edge
      (radialBandRightLowerEdge k j t hj ht)
      (radialBandRightLowerEdge_source_middle k j t hj ht0 ht)
      (radialBandRightLowerEdge_target k j t hj ht)).symm

/-- Every grid half in band `j` is connected to its top boundary
representative. -/
theorem radialBandTop_connected_fibre
    {k j : ℕ} (hj : j < k) (half : RadialSquareHalf k)
    (hband : radialSquareHalfBand half = j) :
    radialSquareBlueConnected k (radialBandTop k j hj) half := by
  rcases radialBand_fibre_covered hj half hband with
    htop | hbottom | ⟨t, ht, hleft⟩ |
    ⟨t, ht, hright⟩ | ⟨t, ht0, ht, hsw⟩ |
    ⟨t, ht0, ht, hne⟩
  · rw [htop]
    exact Relation.EqvGen.refl _
  · rw [hbottom]
    exact radialBandTop_connected_bottom k j hj
  · rw [hleft]
    exact radialBandTop_connected_left k j hj t ht
  · rw [hright]
    exact radialBandTop_connected_right k j hj t ht
  · rw [hsw]
    exact radialBandTop_connected_middleSouthwest k j t hj ht0 ht
  · rw [hne]
    exact radialBandTop_connected_middleNortheast k j t hj ht0 ht

/-- The connected components of the unswitched blue graph are
exactly its band-label fibres. -/
theorem radialSquareBlueConnected_iff_band_eq
    {k : ℕ} (hk : 0 < k)
    (first second : RadialSquareHalf k) :
    radialSquareBlueConnected k first second ↔
      radialSquareHalfBand first = radialSquareHalfBand second := by
  constructor
  · intro hconnected
    induction hconnected with
    | rel _ _ hstep =>
        obtain ⟨edge, rfl, rfl⟩ := hstep
        exact radialSquareBlueGraph_band_eq hk edge
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ihfirst ihsecond =>
        exact ihfirst.trans ihsecond
  · intro heq
    let j := radialSquareHalfBand first
    have hj : j < k :=
      radialSquareBand_lt k first.vertex.u first.southwest hk
    have hfirst := radialBandTop_connected_fibre hj first rfl
    have hsecond := radialBandTop_connected_fibre hj second heq.symm
    exact connected_trans hfirst.symm hsecond

end Undec.Core.Holant.Problem
