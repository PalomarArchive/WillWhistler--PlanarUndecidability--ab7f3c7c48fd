module

public import Undec.Core.Holant.Problem.PlanarPottsRadialSwitchPrefixGraph

/-!
# Pointwise successor after a prefix of radial switches

All special successor targets are pairwise distinct across switch
indices. Consequently the prefix permutation changes the two
special predecessors at each selected index exactly once and leaves
all other predecessors unchanged.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Equiv Equiv.Perm

theorem radialTileRightTargets_ne
    (k : ℕ) (hk : 0 < k) (i j : ℕ)
    (hi : i + 1 < k) (hj : j + 1 < k) (hij : i ≠ j) :
    radialTileSpecialRightTarget k hk i ≠
      radialTileSpecialRightTarget k hk j := by
  intro heq
  have hband := congrArg (fun s : RadialTileSlot k => s.1.val) heq
  rw [radialTileSpecialRightTarget_band k hk i hi,
    radialTileSpecialRightTarget_band k hk j hj] at hband
  exact hij hband

theorem radialTileLeftTargets_ne
    (k : ℕ) (hk : 0 < k) (i j : ℕ)
    (hi : i + 1 < k) (hj : j + 1 < k) (hij : i ≠ j) :
    radialTileSpecialLeftTarget k hk i ≠
      radialTileSpecialLeftTarget k hk j := by
  intro heq
  have hband := congrArg (fun s : RadialTileSlot k => s.1.val) heq
  rw [radialTileSpecialLeftTarget_band k hk i hi,
    radialTileSpecialLeftTarget_band k hk j hj] at hband
  omega

/-- A right target is at row position `k−1`, while any left target
is at row position zero. Every special switch requires `k≥2`. -/
theorem radialTileRightTarget_ne_leftTarget
    (k : ℕ) (hk : 0 < k) (i j : ℕ)
    (hi : i + 1 < k) (hj : j + 1 < k) :
    radialTileSpecialRightTarget k hk i ≠
      radialTileSpecialLeftTarget k hk j := by
  intro heq
  have hpos := congrArg (fun s : RadialTileSlot k => s.2.2.val) heq
  simp [radialTileSpecialRightTarget,
    radialTileSpecialLeftTarget, hi, hj] at hpos
  omega

private theorem radialBandSwitchPrefix_preserves_from
    {α : Type*} [DecidableEq α]
    (initial : Equiv.Perm α) (left right : ℕ → α)
    (start stop : ℕ) (point value : α)
    (hle : start ≤ stop)
    (hstart : radialBandSwitchPrefix initial left right start point = value)
    (havoid : ∀ j, start ≤ j → j < stop →
      value ≠ left j ∧ value ≠ right j) :
    radialBandSwitchPrefix initial left right stop point = value := by
  induction stop with
  | zero =>
      have : start = 0 := by omega
      simpa [this] using hstart
  | succ prior ih =>
      by_cases hsame : start = prior + 1
      · simpa [hsame] using hstart
      · have hlePrior : start ≤ prior := by omega
        have hprior := ih hlePrior (by
          intro j hstartj hjprior
          exact havoid j hstartj (by omega))
        change (swap (left prior) (right prior))
          (radialBandSwitchPrefix initial left right prior point) = value
        rw [hprior]
        exact swap_apply_of_ne_of_ne
          (havoid prior hlePrior (by omega)).1
          (havoid prior hlePrior (by omega)).2

theorem radialTilePrefix_avoids_initial
    (k : ℕ) (hk : 0 < k) (t : ℕ) (ht : t < k)
    (slot : RadialTileSlot k)
    (havoid : ∀ j, j < t → (hj : j + 1 < k) →
      slot ≠ radialTileSpecialRightSlot k j hj ∧
      slot ≠ radialTileSpecialLeftSlot k j hj) :
    radialBandSwitchPrefix (radialTileSlotNextPerm k hk)
      (radialTileSpecialRightTarget k hk)
      (radialTileSpecialLeftTarget k hk) t slot =
        radialTileSlotNextPerm k hk slot := by
  apply radialBandSwitchPrefix_preserves_from
    (radialTileSlotNextPerm k hk)
    (radialTileSpecialRightTarget k hk)
    (radialTileSpecialLeftTarget k hk)
    0 t slot (radialTileSlotNextPerm k hk slot)
    (by omega) rfl
  intro j _ hj
  have hvalid : j + 1 < k := by omega
  obtain ⟨hright, hleft⟩ := havoid j hj hvalid
  constructor
  · intro heq
    apply hright
    apply (radialTileSlotNextPerm k hk).injective
    simpa [radialTileSpecialRight_next k j hvalid] using heq
  · intro heq
    apply hleft
    apply (radialTileSlotNextPerm k hk).injective
    simpa [radialTileSpecialLeft_next k j hvalid] using heq

/-- The right special predecessor at index `i` is switched once
before every later prefix, and no other target swap touches it. -/
theorem radialTileSwitchPrefix_right
    (k : ℕ) (hk : 0 < k) (t i : ℕ)
    (ht : t < k) (hi : i < t) (hvalid : i + 1 < k) :
    radialBandSwitchPrefix (radialTileSlotNextPerm k hk)
      (radialTileSpecialRightTarget k hk)
      (radialTileSpecialLeftTarget k hk) t
      (radialTileSpecialRightSlot k i hvalid) =
        radialTileSpecialLeftTarget k hk i := by
  let initial := radialTileSlotNextPerm k hk
  let left := radialTileSpecialRightTarget k hk
  let right := radialTileSpecialLeftTarget k hk
  have hprior :
      radialBandSwitchPrefix initial left right i
          (radialTileSpecialRightSlot k i hvalid) = left i := by
    apply radialBandSwitchPrefix_preserves_from initial left right
      0 i (radialTileSpecialRightSlot k i hvalid) (left i)
      (by omega)
    · exact radialTileSpecialRight_next k i hvalid
    · intro j _ hj
      have hjvalid : j + 1 < k := by omega
      exact ⟨radialTileRightTargets_ne k hk i j
          hvalid hjvalid (by omega),
        radialTileRightTarget_ne_leftTarget k hk i j
          hvalid hjvalid⟩
  have hswitched :
      radialBandSwitchPrefix initial left right (i + 1)
          (radialTileSpecialRightSlot k i hvalid) = right i := by
    change (swap (left i) (right i))
      (radialBandSwitchPrefix initial left right i
        (radialTileSpecialRightSlot k i hvalid)) = right i
    rw [hprior]
    exact swap_apply_left _ _
  apply radialBandSwitchPrefix_preserves_from initial left right
    (i + 1) t (radialTileSpecialRightSlot k i hvalid) (right i)
    (by omega) hswitched
  intro j hjlower hjupper
  have hjvalid : j + 1 < k := by omega
  exact ⟨(radialTileRightTarget_ne_leftTarget k hk j i
      hjvalid hvalid).symm,
    radialTileLeftTargets_ne k hk i j hvalid hjvalid (by omega)⟩

/-- The left special predecessor at index `i` is switched once
before every later prefix, and no other target swap touches it. -/
theorem radialTileSwitchPrefix_left
    (k : ℕ) (hk : 0 < k) (t i : ℕ)
    (ht : t < k) (hi : i < t) (hvalid : i + 1 < k) :
    radialBandSwitchPrefix (radialTileSlotNextPerm k hk)
      (radialTileSpecialRightTarget k hk)
      (radialTileSpecialLeftTarget k hk) t
      (radialTileSpecialLeftSlot k i hvalid) =
        radialTileSpecialRightTarget k hk i := by
  let initial := radialTileSlotNextPerm k hk
  let left := radialTileSpecialRightTarget k hk
  let right := radialTileSpecialLeftTarget k hk
  have hprior :
      radialBandSwitchPrefix initial left right i
          (radialTileSpecialLeftSlot k i hvalid) = right i := by
    apply radialBandSwitchPrefix_preserves_from initial left right
      0 i (radialTileSpecialLeftSlot k i hvalid) (right i)
      (by omega)
    · exact radialTileSpecialLeft_next k i hvalid
    · intro j _ hj
      have hjvalid : j + 1 < k := by omega
      exact ⟨(radialTileRightTarget_ne_leftTarget k hk j i
          hjvalid hvalid).symm,
        radialTileLeftTargets_ne k hk i j hvalid hjvalid (by omega)⟩
  have hswitched :
      radialBandSwitchPrefix initial left right (i + 1)
          (radialTileSpecialLeftSlot k i hvalid) = left i := by
    change (swap (left i) (right i))
      (radialBandSwitchPrefix initial left right i
        (radialTileSpecialLeftSlot k i hvalid)) = left i
    rw [hprior]
    exact swap_apply_right _ _
  apply radialBandSwitchPrefix_preserves_from initial left right
    (i + 1) t (radialTileSpecialLeftSlot k i hvalid) (left i)
    (by omega) hswitched
  intro j hjlower hjupper
  have hjvalid : j + 1 < k := by omega
  exact ⟨radialTileRightTargets_ne k hk i j
      hvalid hjvalid (by omega),
    radialTileRightTarget_ne_leftTarget k hk i j
      hvalid hjvalid⟩

end Undec.Core.Holant.Problem
