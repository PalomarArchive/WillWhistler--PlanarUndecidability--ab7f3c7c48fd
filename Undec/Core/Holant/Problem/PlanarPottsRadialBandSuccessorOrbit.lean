module

public import Undec.Core.Holant.Problem.PlanarPottsRadialBandSuccessor
public import Undec.Core.Holant.Source.PermutationSwapOrbit

/-!
# The slot successor is one cycle

Starting at the top middle slot, two successor steps advance one
position down the left rail. The bottom middle turns into the right
rail, where two steps retreat one position toward the top. This
visits all four rows and proves the explicit successor permutation
has exactly one orbit for every positive width.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Equiv Equiv.Perm
open Undec.Core.Holant.Source.Permutation

/-- The top middle slot of a nonempty radial band. -/
def radialBandTopSlot (k : ℕ) (hk : 0 < k) :
    RadialBandSlot k := (2, ⟨0, hk⟩)

private theorem radialBandSameCycle_next
    (k : ℕ) (hk : 0 < k) (slot : RadialBandSlot k) :
    (radialBandSlotNextPerm k hk).SameCycle slot
      (radialBandSlotNext k hk slot) := by
  simpa only [radialBandSlotNextPerm_apply] using
    (Equiv.Perm.sameCycle_apply_right).mpr
      (Equiv.Perm.SameCycle.refl
        (radialBandSlotNextPerm k hk) slot)

private theorem radialBandTop_sameCycle_left
    (k : ℕ) (hk : 0 < k) :
    ∀ t (ht : t < k),
      (radialBandSlotNextPerm k hk).SameCycle
        (radialBandTopSlot k hk) (0, ⟨t, ht⟩) := by
  intro t
  induction t with
  | zero =>
      intro ht
      have hstep := radialBandSameCycle_next k hk
        (radialBandTopSlot k hk)
      simpa [radialBandTopSlot, radialBandSlotNext_top] using hstep
  | succ t ih =>
      intro ht
      have hprev : t < k := by omega
      have hleft := radialBandSameCycle_next k hk
        ((0, ⟨t, hprev⟩) : RadialBandSlot k)
      rw [radialBandSlotNext_left_step k t hk hprev ht] at hleft
      have hmiddle := radialBandSameCycle_next k hk
        ((2, ⟨t + 1, ht⟩) : RadialBandSlot k)
      rw [radialBandSlotNext_down] at hmiddle
      exact (ih hprev).trans (hleft.trans hmiddle)

private theorem radialBandTop_sameCycle_bottom
    (k : ℕ) (hk : 0 < k) :
    (radialBandSlotNextPerm k hk).SameCycle
      (radialBandTopSlot k hk) (3, ⟨0, hk⟩) := by
  have hlast : k - 1 < k := by omega
  have hstep := radialBandSameCycle_next k hk
    ((0, ⟨k - 1, hlast⟩) : RadialBandSlot k)
  rw [radialBandSlotNext_left_last] at hstep
  exact (radialBandTop_sameCycle_left k hk (k - 1) hlast).trans hstep

private theorem radialBandTop_sameCycle_right
    (k : ℕ) (hk : 0 < k) :
    ∀ t (ht : t < k),
      (radialBandSlotNextPerm k hk).SameCycle
        (radialBandTopSlot k hk) (1, ⟨t, ht⟩) := by
  have hlast : k - 1 < k := by omega
  have hturn := radialBandSameCycle_next k hk
    ((3, ⟨0, hk⟩) : RadialBandSlot k)
  rw [radialBandSlotNext_bottom] at hturn
  have hrightLast :
      (radialBandSlotNextPerm k hk).SameCycle
        (radialBandTopSlot k hk) (1, ⟨k - 1, hlast⟩) :=
    (radialBandTop_sameCycle_bottom k hk).trans hturn
  have hbyGap : ∀ gap t (ht : t < k), k - 1 - t = gap →
      (radialBandSlotNextPerm k hk).SameCycle
        (radialBandTopSlot k hk) (1, ⟨t, ht⟩) := by
    intro gap
    induction gap with
    | zero =>
        intro t ht hgap
        have hindex : t = k - 1 := by omega
        simpa [hindex] using hrightLast
    | succ gap ih =>
        intro t ht hgap
        have hnext : t + 1 < k := by omega
        have hpriorGap : k - 1 - (t + 1) = gap := by omega
        have hprior := ih (t + 1) hnext hpriorGap
        have hright := radialBandSameCycle_next k hk
          ((1, ⟨t + 1, hnext⟩) : RadialBandSlot k)
        rw [radialBandSlotNext_right_step k hk
          ⟨t + 1, hnext⟩ (by change 0 < t + 1; omega)] at hright
        have hup := radialBandSameCycle_next k hk
          ((3, ⟨t + 1, hnext⟩) : RadialBandSlot k)
        rw [radialBandSlotNext_up_step k hk
          ⟨t + 1, hnext⟩ (by change 0 < t + 1; omega)] at hup
        have hindex :
            (⟨(t + 1) - 1, by omega⟩ : Fin k) =
              ⟨t, ht⟩ := by
          apply Fin.ext
          change (t + 1) - 1 = t
          omega
        simpa [hindex] using hprior.trans (hright.trans hup)
  intro t ht
  exact hbyGap (k - 1 - t) t ht rfl

/-- Every slot lies in the orbit of the top middle slot. -/
theorem radialBandSlotNextPerm_sameCycle_top
    (k : ℕ) (hk : 0 < k) (slot : RadialBandSlot k) :
    (radialBandSlotNextPerm k hk).SameCycle
      (radialBandTopSlot k hk) slot := by
  rcases slot with ⟨row, position⟩
  fin_cases row
  · exact radialBandTop_sameCycle_left k hk position.val
      position.isLt
  · exact radialBandTop_sameCycle_right k hk position.val
      position.isLt
  · by_cases hzero : position.val = 0
    · have hpos : position = ⟨0, hk⟩ := Fin.ext hzero
      subst position
      exact SameCycle.refl _ _
    · have hleft := radialBandTop_sameCycle_left k hk
        position.val position.isLt
      have hstep := radialBandSameCycle_next k hk
        ((2, position) : RadialBandSlot k)
      rw [radialBandSlotNext_down] at hstep
      exact hleft.trans hstep.symm
  · by_cases hzero : position.val = 0
    · have hpos : position = ⟨0, hk⟩ := Fin.ext hzero
      subst position
      exact radialBandTop_sameCycle_bottom k hk
    · have hright := radialBandTop_sameCycle_right k hk
        position.val position.isLt
      have hstep := radialBandSameCycle_next k hk
        ((1, position) : RadialBandSlot k)
      rw [radialBandSlotNext_right_step k hk position
        (by omega)] at hstep
      exact hright.trans hstep

/-- The explicit successor has exactly one orbit of `4k` slots. -/
theorem radialBandSlotNextPerm_orbitCount_one
    (k : ℕ) (hk : 0 < k) :
    orbitCount (radialBandSlotNextPerm k hk) = 1 := by
  classical
  rw [← card_orbitQuotient, Nat.card_eq_fintype_card]
  apply Fintype.card_eq_one_iff.mpr
  refine ⟨(⟦radialBandTopSlot k hk⟧ :
    OrbitQuotient (radialBandSlotNextPerm k hk)), ?_⟩
  intro orbit
  refine Quotient.inductionOn orbit ?_
  intro slot
  apply Quotient.sound
  exact (radialBandSlotNextPerm_sameCycle_top k hk slot).symm

end Undec.Core.Holant.Problem
