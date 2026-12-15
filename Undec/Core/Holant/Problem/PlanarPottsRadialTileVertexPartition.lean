module

public import Undec.Core.Holant.Problem.PlanarPottsRadialRedSlots

/-!
# The three kinds of radial tile vertices

Every blue-cycle slot is either a boundary port, the northeast half
of one interior split site, or its southwest half. The explicit slot
formulas in the imported files therefore account for every vertex
of the eventual red-and-blue tile exactly once.

This is a carrier theorem. It does not prescribe a rotation order
after red edges are inserted.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

abbrev RadialTileVertexLabel (k : ℕ) :=
  RadialBoundaryPort k ⊕ (RadialRedSite k × Bool)

def radialTileVertexLabelHalf {k : ℕ} :
    RadialTileVertexLabel k → RadialSquareHalf k
  | .inl port => radialBoundaryPortHalf port
  | .inr (site, false) => radialRedSiteNortheast site
  | .inr (site, true) => radialRedSiteSouthwest site

def radialTileVertexLabelSlot {k : ℕ} (hk : 0 < k) :
    RadialTileVertexLabel k → RadialTileSlot k
  | .inl port => radialBoundaryPortSlot hk port
  | .inr (site, false) => radialRedSiteNortheastSlot site
  | .inr (site, true) => radialRedSiteSouthwestSlot site

theorem radialTileVertexLabelSlot_half {k : ℕ}
    (hk : 0 < k) (label : RadialTileVertexLabel k) :
    radialTileSlotHalf (radialTileVertexLabelSlot hk label) =
      radialTileVertexLabelHalf label := by
  rcases label with port | ⟨site, side⟩
  · exact radialBoundaryPortSlot_half hk port
  · cases side
    · exact radialRedSiteNortheastSlot_half site
    · exact radialRedSiteSouthwestSlot_half site

/-- The explicit boundary and interior endpoint labels exhaust all
blue-cycle slots. This includes the small case `k=1`, when there
are no interior red edges. -/
theorem radialTileVertexLabelSlot_surjective {k : ℕ}
    (hk : 0 < k) :
    Function.Surjective (radialTileVertexLabelSlot hk) := by
  intro slot
  let half := radialTileSlotHalf slot
  by_cases hboundary :
      radialSquareBoundary k half.vertex.u half.vertex.v
  · obtain ⟨port, hport⟩ :=
      radialBoundaryPortVertex_surjective k
        ⟨half.vertex, hboundary⟩
    have hside : half.southwest = false :=
      half.boundary_part hboundary
    have hhalf : radialBoundaryPortHalf port = half :=
      RadialSquareHalf.ext hport hside.symm
    refine ⟨.inl port, ?_⟩
    apply (radialTileSlotHalf_bijective k hk).1
    rw [radialTileVertexLabelSlot_half]
    exact hhalf
  · obtain ⟨site, hsite⟩ :=
      radialRedSiteVertex_surjective k
        ⟨half.vertex, hboundary⟩
    cases hside : half.southwest
    · have hhalf : radialRedSiteNortheast site = half :=
        RadialSquareHalf.ext hsite hside.symm
      refine ⟨.inr (site, false), ?_⟩
      apply (radialTileSlotHalf_bijective k hk).1
      rw [radialTileVertexLabelSlot_half]
      exact hhalf
    · have hhalf : radialRedSiteSouthwest site = half :=
        RadialSquareHalf.ext hsite hside.symm
      refine ⟨.inr (site, true), ?_⟩
      apply (radialTileSlotHalf_bijective k hk).1
      rw [radialTileVertexLabelSlot_half]
      exact hhalf

/-- Boundary vertices and both halves of every interior site account
for all `4k²` blue-cycle vertices. -/
theorem radialTileVertexLabel_card (k : ℕ) (hk : 0 < k) :
    Fintype.card (RadialTileVertexLabel k) =
      Fintype.card (RadialTileSlot k) := by
  classical
  simp [RadialTileVertexLabel, RadialBoundaryPort,
    RadialRedSite, RadialTileSlot, RadialBandSlot]
  have hpred : k - 1 + 1 = k := by omega
  nlinarith

/-- A complete concrete vertex index for the full radial tile.
The same index is usable before or after adding red edges, because
red insertion changes incidences but does not merge blue vertices. -/
noncomputable def radialTileVertexLabelEquiv (k : ℕ)
    (hk : 0 < k) :
    RadialTileVertexLabel k ≃ RadialTileSlot k := by
  apply Equiv.ofBijective (radialTileVertexLabelSlot hk)
  exact (Fintype.bijective_iff_surjective_and_card _).2
    ⟨radialTileVertexLabelSlot_surjective hk,
      radialTileVertexLabel_card k hk⟩

end Undec.Core.Holant.Problem
