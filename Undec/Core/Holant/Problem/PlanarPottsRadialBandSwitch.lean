module

public import Undec.Core.Holant.Source.PermutationInvariantColouring
public import Undec.Core.Holant.Source.PermutationSwapOrbit

/-!
# Indexed radial band switches

This is the permutation-level part of the variable-`k` blue-cycle
construction. Initially, a band label is constant under the blue
successor. At stage `j`, a transposition exchanges targets in bands
`j` and `j+1`. The current successor cannot already connect those
targets: the collapsed band label still distinguishes them. Hence
each switch reduces the number of blue cycles by exactly one.

The concrete diamond-grid comparison must separately prove its
unswitched successor has `k` cycles, identify the targets, and show
that the local decontraction changes the successor by this swap.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Equiv Equiv.Perm
open Undec.Core.Holant.Source.Permutation

variable {α : Type*} [DecidableEq α]

/-- The blue successor after the first `t` local switches. -/
def radialBandSwitchPrefix (initial : Equiv.Perm α)
    (left right : ℕ → α) : ℕ → Equiv.Perm α
  | 0 => initial
  | t + 1 => swap (left t) (right t) *
      radialBandSwitchPrefix initial left right t

/-- Collapse the labels of all bands joined through stage `t`. -/
def radialCollapseNumber (t value : ℕ) : ℕ :=
  if value ≤ t then 0 else value

/-- Read the collapsed band label of a point. -/
def radialCollapsedLabel (label : α → ℕ) (t : ℕ) (point : α) : ℕ :=
  radialCollapseNumber t (label point)

omit [DecidableEq α] in
private theorem radialCollapsedLabel_zero
    (label : α → ℕ) (point : α) :
    radialCollapsedLabel label 0 point = label point := by
  simp only [radialCollapsedLabel, radialCollapseNumber]
  split_ifs with h
  · omega
  · rfl

private theorem radialCollapsedLabel_succ_comp
    (t value : ℕ) :
    radialCollapseNumber (t + 1) (radialCollapseNumber t value) =
      radialCollapseNumber (t + 1) value := by
  simp only [radialCollapseNumber]
  split_ifs <;> omega

/-- The collapsed band label remains invariant after every prefix of
the adjacent-switch schedule. -/
theorem radialBandSwitchPrefix_invariant
    (initial : Equiv.Perm α) (label : α → ℕ)
    (left right : ℕ → α) (steps : ℕ)
    (hinitial : ∀ point, label (initial point) = label point)
    (hleft : ∀ j < steps, label (left j) = j)
    (hright : ∀ j < steps, label (right j) = j + 1) :
    ∀ t ≤ steps, ∀ point,
      radialCollapsedLabel label t
        (radialBandSwitchPrefix initial left right t point) =
      radialCollapsedLabel label t point := by
  intro t ht
  induction t with
  | zero =>
      intro point
      simp only [radialBandSwitchPrefix,
        radialCollapsedLabel_zero]
      exact hinitial point
  | succ j ih =>
      have hj : j ≤ steps := by omega
      have hjlt : j < steps := by omega
      have hcurrent := ih hj
      have hswap (point : α) :
          radialCollapsedLabel label (j + 1)
            (swap (left j) (right j) point) =
          radialCollapsedLabel label (j + 1) point := by
        have ha : radialCollapsedLabel label (j + 1) (left j) = 0 := by
          simp [radialCollapsedLabel, radialCollapseNumber, hleft j hjlt]
        have hb : radialCollapsedLabel label (j + 1) (right j) = 0 := by
          simp [radialCollapsedLabel, radialCollapseNumber, hright j hjlt]
        by_cases hfirst : point = left j
        · subst point
          rw [swap_apply_left]
          exact hb.trans ha.symm
        by_cases hsecond : point = right j
        · subst point
          rw [swap_apply_right]
          exact ha.trans hb.symm
        · rw [swap_apply_of_ne_of_ne hfirst hsecond]
      intro point
      change radialCollapsedLabel label (j + 1)
          (swap (left j) (right j)
            (radialBandSwitchPrefix initial left right j point)) =
        radialCollapsedLabel label (j + 1) point
      rw [hswap]
      change (if label
          (radialBandSwitchPrefix initial left right j point) ≤ j + 1
          then 0 else label
            (radialBandSwitchPrefix initial left right j point)) =
        (if label point ≤ j + 1 then 0 else label point)
      have hfactor (x : α) :
          radialCollapseNumber (j + 1)
              (radialCollapsedLabel label j x) =
            radialCollapsedLabel label (j + 1) x := by
        exact radialCollapsedLabel_succ_comp j (label x)
      calc
        radialCollapsedLabel label (j + 1)
            (radialBandSwitchPrefix initial left right j point)
            = radialCollapseNumber (j + 1)
                (radialCollapsedLabel label j
                  (radialBandSwitchPrefix initial left right j point)) :=
              (hfactor _).symm
        _ = radialCollapseNumber (j + 1)
              (radialCollapsedLabel label j point) := by
              rw [hcurrent point]
        _ = radialCollapsedLabel label (j + 1) point := hfactor point

/-- At stage `j`, the next adjacent bands lie in different current
cycles. This is the needed hypothesis for an exact cycle-count drop. -/
theorem radialBandSwitchPrefix_separate
    [Finite α]
    (initial : Equiv.Perm α) (label : α → ℕ)
    (left right : ℕ → α) (steps j : ℕ)
    (hinitial : ∀ point, label (initial point) = label point)
    (hleft : ∀ i < steps, label (left i) = i)
    (hright : ∀ i < steps, label (right i) = i + 1)
    (hj : j < steps) :
    ¬(radialBandSwitchPrefix initial left right j).SameCycle
      (left j) (right j) := by
  intro hcycle
  have hinvariant := radialBandSwitchPrefix_invariant initial
    label left right steps hinitial hleft hright j (by omega)
  have hlabel := colouring_eq_of_sameCycle
    (radialBandSwitchPrefix initial left right j)
    (radialCollapsedLabel label j) hinvariant hcycle
  have ha : radialCollapsedLabel label j (left j) = 0 := by
    simp [radialCollapsedLabel, radialCollapseNumber, hleft j hj]
  have hb : radialCollapsedLabel label j (right j) = j + 1 := by
    simp [radialCollapsedLabel, radialCollapseNumber, hright j hj]
  omega

/-- The first `t` switches merge exactly `t` cycles. -/
theorem radialBandSwitchPrefix_orbitCount
    [Fintype α]
    (initial : Equiv.Perm α) (label : α → ℕ)
    (left right : ℕ → α) (steps : ℕ)
    (hinitial : ∀ point, label (initial point) = label point)
    (hleft : ∀ j < steps, label (left j) = j)
    (hright : ∀ j < steps, label (right j) = j + 1) :
    ∀ t ≤ steps,
      orbitCount (radialBandSwitchPrefix initial left right t) + t =
        orbitCount initial := by
  intro t ht
  induction t with
  | zero => simp [radialBandSwitchPrefix]
  | succ j ih =>
      have hj : j < steps := by omega
      have hprior := ih (by omega)
      have hmerge := orbitCount_swap_mul_of_not_sameCycle
        (radialBandSwitchPrefix_separate initial label left right
          steps j hinitial hleft hright hj)
      simp only [radialBandSwitchPrefix]
      omega

/-- If the unswitched tile has one blue cycle per band, all adjacent
switches yield one blue cycle. -/
theorem radialBandSwitchPrefix_one_orbit
    [Fintype α]
    (initial : Equiv.Perm α) (label : α → ℕ)
    (left right : ℕ → α) (steps : ℕ)
    (hinitial : ∀ point, label (initial point) = label point)
    (hleft : ∀ j < steps, label (left j) = j)
    (hright : ∀ j < steps, label (right j) = j + 1)
    (hcount : orbitCount initial = steps + 1) :
    orbitCount (radialBandSwitchPrefix initial left right steps) = 1 := by
  have h := radialBandSwitchPrefix_orbitCount initial label
    left right steps hinitial hleft hright steps (by omega)
  omega

end Undec.Core.Holant.Problem
