module

public import Undec.Core.Holant.Problem.PlanarThreeColouringHuntTwoCellMarkedBoundary
public import Undec.Core.Holant.Source.PermutationMarkedSegmentSwap

/-!
# Four-port return on either physical Hunt cell

The 64-dart and 66-dart cells have different outer-face lengths, but
their four signal ports have the same first-return order W,N,E,S.
The marked return records only actual physical darts. It is the local
resource for a variable-size grid boundary invariant.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open Undec.Core.Holant.Source.Permutation
open Equiv Equiv.Perm

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

/-- The four physical port darts as a marked subset of one cell. -/
def huntCellPortMarked (marked : Bool) :
    Set (Fin (huntOptionalMarkedCellInput marked).val.dartCount) :=
  Set.range (huntOptionalMarkedCellPort marked)

/-- The first-return permutation sends each port to the next in
clockwise exterior order and fixes darts outside the four ports. -/
def huntCellPortReturn (marked : Bool) :
    Equiv.Perm (Fin (huntOptionalMarkedCellInput marked).val.dartCount) :=
  List.formPerm (List.ofFn (huntOptionalMarkedCellPort marked))

theorem huntCellPortReturn_apply (marked : Bool) (side : Fin 4) :
    huntCellPortReturn marked (huntOptionalMarkedCellPort marked side) =
      huntOptionalMarkedCellPort marked (side + 1) := by
  cases marked <;> fin_cases side <;> decide

theorem huntCellPortReturn_closed (marked : Bool) :
    ∀ dart ∈ huntCellPortMarked marked,
      huntCellPortReturn marked dart ∈ huntCellPortMarked marked := by
  rintro dart ⟨side, rfl⟩
  exact ⟨side + 1, (huntCellPortReturn_apply marked side).symm⟩

/-- The physical face permutation first returns to marked ports in
the clockwise W,N,E,S order, for either optional mark. -/
theorem huntCellPort_firstReturn (marked : Bool) :
    FirstReturnOnMarked
      ((huntOptionalMarkedCellInput marked).val.facePermutation
        (huntOptionalMarkedCellInput marked).property.1)
      (huntCellPortMarked marked)
      (huntCellPortReturn marked) := by
  intro point hpoint
  obtain ⟨side, rfl⟩ := hpoint
  rw [huntCellPortReturn_apply]
  cases marked with
  | false =>
      fin_cases side <;>
        refine ⟨2, by decide, by decide, ?_⟩
      all_goals
        intro step hpositive hshort
        have hstep : step = 1 := by omega
        subst step
        simp only [huntCellPortMarked, Set.mem_range]
        decide
  | true =>
      fin_cases side
      · refine ⟨1, by decide, by decide, ?_⟩
        intro step hpositive hshort
        omega
      all_goals
        refine ⟨2, by decide, by decide, ?_⟩
        intro step hpositive hshort
        have hstep : step = 1 := by omega
        subst step
        simp only [huntCellPortMarked, Set.mem_range]
        decide

end Undec.Core.Holant.Problem
