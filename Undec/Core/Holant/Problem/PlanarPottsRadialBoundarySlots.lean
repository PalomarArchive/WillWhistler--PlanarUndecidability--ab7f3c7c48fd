module

public import Undec.Core.Holant.Problem.PlanarPottsRadialBoundaryPorts
public import Undec.Core.Holant.Problem.PlanarPottsRadialTileSlots

/-!
# Boundary ports as explicit blue-cycle slots

The four families `hr`, `rt`, `tl`, `lh` have simple slot indices in
the blue-only tile. This arithmetic index is the interface needed
for a future costed writer of boundary red legs. No full-tile plane
map is asserted here.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

/-- The sole blue half at a boundary port. -/
def radialBoundaryPortHalf {k : ℕ}
    (port : RadialBoundaryPort k) : RadialSquareHalf k where
  vertex := radialBoundaryPortVertex port
  southwest := false
  boundary_part := by intros; rfl

/-- An explicit slot for each typed boundary port. The sides occur
on the last band's right rail, the top middle, the first band's
left rail, and the bottom middle respectively. -/
def radialBoundaryPortSlot {k : ℕ} (hk : 0 < k)
    (port : RadialBoundaryPort k) : RadialTileSlot k :=
  if hhr : port.1.val = 0 then
    (⟨k - 1, by omega⟩,
      (⟨1, by omega⟩, ⟨k - port.2.val - 1, by
        have := port.2.isLt
        omega⟩))
  else if hrt : port.1.val = 1 then
    (port.2, (⟨2, by omega⟩, ⟨0, hk⟩))
  else if htl : port.1.val = 2 then
    (⟨0, hk⟩, (⟨0, by omega⟩, port.2))
  else
    (⟨k - port.2.val - 1, by
      have := port.2.isLt
      omega⟩, (⟨3, by omega⟩, ⟨0, hk⟩))

/-- The explicit slot really is the boundary vertex selected by its
port label, including the reversed right and bottom side indexing. -/
theorem radialBoundaryPortSlot_half {k : ℕ} (hk : 0 < k)
    (port : RadialBoundaryPort k) :
    radialTileSlotHalf (radialBoundaryPortSlot hk port) =
      radialBoundaryPortHalf port := by
  rcases port with ⟨side, index⟩
  fin_cases side
  all_goals
    apply RadialSquareHalf.ext
    · apply RadialSquareVertex.ext
      · simp [radialBoundaryPortSlot, radialTileSlotHalf,
          radialBandSlotHalf, radialBoundaryPortHalf,
          radialBoundaryPortVertex, radialBandRight,
          radialBandTop, radialBandLeft, radialBandBottom] <;>
          omega
      · simp [radialBoundaryPortSlot, radialTileSlotHalf,
          radialBandSlotHalf, radialBoundaryPortHalf,
          radialBoundaryPortVertex, radialBandRight,
          radialBandTop, radialBandLeft, radialBandBottom] <;>
          omega
    · simp [radialBoundaryPortSlot, radialTileSlotHalf,
        radialBandSlotHalf, radialBoundaryPortHalf,
        radialBandRight, radialBandTop, radialBandLeft,
        radialBandBottom] <;>
        omega

/-- No two boundary red legs attach to the same blue-cycle vertex. -/
theorem radialBoundaryPortSlot_injective {k : ℕ} (hk : 0 < k) :
    Function.Injective (radialBoundaryPortSlot hk) := by
  intro first second heq
  have hhalf := congrArg radialTileSlotHalf heq
  rw [radialBoundaryPortSlot_half hk,
    radialBoundaryPortSlot_half hk] at hhalf
  have hvertex := congrArg RadialSquareHalf.vertex hhalf
  exact radialBoundaryPortVertex_injective k hvertex

/-- The explicit slot index and the abstract half equivalence
select the same boundary vertex. -/
theorem radialBoundaryPortSlot_equiv {k : ℕ} (hk : 0 < k)
    (port : RadialBoundaryPort k) :
    radialBoundaryPortSlot hk port =
      (radialTileSlotEquiv k hk).symm
        (radialBoundaryPortHalf port) := by
  apply (radialTileSlotHalf_bijective k hk).1
  rw [radialBoundaryPortSlot_half hk]
  exact ((radialTileSlotEquiv k hk).apply_symm_apply _).symm

end Undec.Core.Holant.Problem
