module

public import Undec.Core.Holant.Problem.PlanarPottsRadialBandSlots
public import Undec.Core.Holant.Problem.PlanarPottsRadialBandAdjacency

/-!
# Explicit cyclic successor in an unswitched radial band

Each band is enumerated by four rows of `k` slots. The successor
starts at top middle, descends the left rail, passes through bottom
middle, and ascends the right rail back to top. This function records
the exact local order tested by the finite prototype. Later theorems
must prove that it is a single `4k` cycle and that each transition
is a physical blue edge.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

def radialBandSlotNext (k : ℕ) (hk : 0 < k) :
    RadialBandSlot k → RadialBandSlot k
  | (row, position) =>
      if hleft : row.val = 0 then
        if hnext : position.val + 1 < k then
          (2, ⟨position.val + 1, hnext⟩)
        else
          (3, ⟨0, hk⟩)
      else if hright : row.val = 1 then
        if hzero : position.val = 0 then
          (2, ⟨0, hk⟩)
        else
          (3, position)
      else if hdown : row.val = 2 then
        (0, position)
      else if hzero : position.val = 0 then
        (1, ⟨k - 1, by omega⟩)
      else
        (1, ⟨position.val - 1, by omega⟩)

/-- An explicit predecessor table, useful for the permutation
certificate without cardinality arguments. -/
def radialBandSlotPrev (k : ℕ) (hk : 0 < k) :
    RadialBandSlot k → RadialBandSlot k
  | (row, position) =>
      if hleft : row.val = 0 then
        (2, position)
      else if hright : row.val = 1 then
        if hlast : position.val + 1 = k then
          (3, ⟨0, hk⟩)
        else
          (3, ⟨position.val + 1, by omega⟩)
      else if hdown : row.val = 2 then
        if hzero : position.val = 0 then
          (1, ⟨0, hk⟩)
        else
          (0, ⟨position.val - 1, by omega⟩)
      else if hzero : position.val = 0 then
        (0, ⟨k - 1, by omega⟩)
      else
        (1, position)

private theorem radialBandSlotPrev_next_left
    (k : ℕ) (hk : 0 < k) (position : Fin k) :
    radialBandSlotPrev k hk
      (radialBandSlotNext k hk (0, position)) =
      (0, position) := by
  by_cases hnext : position.val + 1 < k
  · simp [radialBandSlotNext, radialBandSlotPrev, hnext]
  · have hlast : position.val + 1 = k := by
      have := position.isLt
      omega
    simp [radialBandSlotNext, radialBandSlotPrev, hlast]
    apply Fin.ext
    change k - 1 = position.val
    omega

private theorem radialBandSlotPrev_next_right
    (k : ℕ) (hk : 0 < k) (position : Fin k) :
    radialBandSlotPrev k hk
      (radialBandSlotNext k hk (1, position)) =
      (1, position) := by
  by_cases hzero : position.val = 0
  · simp [radialBandSlotNext, radialBandSlotPrev, hzero]
    apply Fin.ext
    exact hzero.symm
  · simp [radialBandSlotNext, radialBandSlotPrev, hzero]

private theorem radialBandSlotPrev_next_down
    (k : ℕ) (hk : 0 < k) (position : Fin k) :
    radialBandSlotPrev k hk
      (radialBandSlotNext k hk (2, position)) =
      (2, position) := by
  simp [radialBandSlotNext, radialBandSlotPrev]

private theorem radialBandSlotPrev_next_up
    (k : ℕ) (hk : 0 < k) (position : Fin k) :
    radialBandSlotPrev k hk
      (radialBandSlotNext k hk (3, position)) =
      (3, position) := by
  by_cases hzero : position.val = 0
  · have hlast : k - 1 + 1 = k := by omega
    simp [radialBandSlotNext, radialBandSlotPrev,
      hzero, hlast]
    apply Fin.ext
    exact hzero.symm
  · have hnotlast : position.val - 1 + 1 ≠ k := by
      have := position.isLt
      omega
    simp [radialBandSlotNext, radialBandSlotPrev,
      hzero, hnotlast]
    apply Fin.ext
    change position.val - 1 + 1 = position.val
    omega

/-- The predecessor table inverts every successor step. -/
theorem radialBandSlotPrev_next
    (k : ℕ) (hk : 0 < k) :
    Function.LeftInverse (radialBandSlotPrev k hk)
      (radialBandSlotNext k hk) := by
  rintro ⟨row, position⟩
  fin_cases row
  · exact radialBandSlotPrev_next_left k hk position
  · exact radialBandSlotPrev_next_right k hk position
  · exact radialBandSlotPrev_next_down k hk position
  · exact radialBandSlotPrev_next_up k hk position

/-- The explicit cyclic successor is a permutation of all `4k`
slots. Its inverse is the displayed predecessor table. -/
def radialBandSlotNextPerm (k : ℕ) (hk : 0 < k) :
    Equiv.Perm (RadialBandSlot k) where
  toFun := radialBandSlotNext k hk
  invFun := radialBandSlotPrev k hk
  left_inv := radialBandSlotPrev_next k hk
  right_inv := by
    have hsurj : Function.Surjective (radialBandSlotNext k hk) :=
      Finite.surjective_of_injective
        (radialBandSlotPrev_next k hk).injective
    intro slot
    obtain ⟨prior, rfl⟩ := hsurj slot
    exact congrArg (radialBandSlotNext k hk)
      ((radialBandSlotPrev_next k hk) prior)

@[simp] theorem radialBandSlotNextPerm_apply
    (k : ℕ) (hk : 0 < k) (slot : RadialBandSlot k) :
    radialBandSlotNextPerm k hk slot =
      radialBandSlotNext k hk slot := rfl

/-- The six local transition formulas of the displayed cycle. -/
theorem radialBandSlotNext_top
    (k : ℕ) (hk : 0 < k) :
    radialBandSlotNext k hk (2, ⟨0, hk⟩) =
      (0, ⟨0, hk⟩) := by
  simp [radialBandSlotNext]

theorem radialBandSlotNext_left_step
    (k t : ℕ) (hk : 0 < k)
    (ht : t < k) (hnext : t + 1 < k) :
    radialBandSlotNext k hk (0, ⟨t, ht⟩) =
      (2, ⟨t + 1, hnext⟩) := by
  simp [radialBandSlotNext, hnext]

theorem radialBandSlotNext_left_last
    (k : ℕ) (hk : 0 < k) :
    radialBandSlotNext k hk (0, ⟨k - 1, by omega⟩) =
      (3, ⟨0, hk⟩) := by
  have hnot : ¬k - 1 + 1 < k := by omega
  simp [radialBandSlotNext, hnot]

theorem radialBandSlotNext_down
    (k : ℕ) (hk : 0 < k) (position : Fin k) :
    radialBandSlotNext k hk (2, position) =
      (0, position) := by
  simp [radialBandSlotNext]

theorem radialBandSlotNext_bottom
    (k : ℕ) (hk : 0 < k) :
    radialBandSlotNext k hk (3, ⟨0, hk⟩) =
      (1, ⟨k - 1, by omega⟩) := by
  simp [radialBandSlotNext]

theorem radialBandSlotNext_right_step
    (k : ℕ) (hk : 0 < k) (position : Fin k)
    (hpositive : 0 < position.val) :
    radialBandSlotNext k hk (1, position) =
      (3, position) := by
  simp [radialBandSlotNext, Nat.ne_of_gt hpositive]

theorem radialBandSlotNext_right_zero
    (k : ℕ) (hk : 0 < k) :
    radialBandSlotNext k hk (1, ⟨0, hk⟩) =
      (2, ⟨0, hk⟩) := by
  simp [radialBandSlotNext]

theorem radialBandSlotNext_up_step
    (k : ℕ) (hk : 0 < k) (position : Fin k)
    (hpositive : 0 < position.val) :
    radialBandSlotNext k hk (3, position) =
      (1, ⟨position.val - 1, by omega⟩) := by
  simp [radialBandSlotNext, Nat.ne_of_gt hpositive]

end Undec.Core.Holant.Problem
