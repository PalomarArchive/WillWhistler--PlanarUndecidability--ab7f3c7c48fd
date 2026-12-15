module

public import Undec.Core.Holant.Source.PairGlueTwoCycleGenus

/-!
# Splitting a boundary cycle before adjacent pair deletion

For a displayed adjacent triple `c → b → a`, swapping the rotation outputs
`a` and `c` splits off the two-cycle `(b c)`. Deleting `b,c` then gives
exactly the same survivor rotation as direct deletion. This compares adjacent
boundary gluing with safe rotation splitting and two-dart suppression.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.Permutation

variable {α : Type*}

/-- The split rotation makes the adjacent deleted points a complete
two-cycle. -/
theorem swap_fourCycle_twoCycle
    [DecidableEq α]
    (rotation : Equiv.Perm α)
    (a b c : α)
    (hab : a ≠ b) (hbc : b ≠ c)
    (hrb : rotation b = a)
    (hrc : rotation c = b) :
    IsDisplayedTwoCycle
      (Equiv.swap a c * rotation) b c := by
  refine ⟨hbc, ?_, ?_⟩
  · simp [Equiv.Perm.mul_apply, hrb]
  · simp [Equiv.Perm.mul_apply, hrc,
      Equiv.swap_apply_of_ne_of_ne hab.symm hbc]

/-- The survivor-rotation identity only needs a displayed adjacent triple
`c → b → a`; the preceding point of `c` may lie arbitrarily far from `a`. -/
theorem erasePair_swap_of_adjacentTriple
    [DecidableEq α]
    (rotation : Equiv.Perm α)
    (a b c : α)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hrb : rotation b = a)
    (hrc : rotation c = b) :
    erasePair (Equiv.swap a c * rotation) b c hbc =
      erasePair rotation b c hbc := by
  apply Equiv.ext
  intro survivor
  apply Subtype.ext
  let x := survivor.val
  let d := rotation.symm c
  have hrd : rotation d = c := rotation.apply_symm_apply c
  have hxne_b : x ≠ b := survivor.prop.1
  have hxne_c : x ≠ c := survivor.prop.2
  have hrxne_a : rotation x ≠ a := by
    intro heq
    exact hxne_b (rotation.injective (heq.trans hrb.symm))
  have hrxne_b : rotation x ≠ b := by
    intro heq
    exact hxne_c (rotation.injective (heq.trans hrc.symm))
  have hrx_c_iff : rotation x = c ↔ x = d := by
    constructor
    · intro heq
      exact rotation.injective (heq.trans hrd.symm)
    · intro heq
      rw [heq]
      exact hrd
  have hswap_x :
      (Equiv.swap a c * rotation) x =
        if x = d then a else rotation x := by
    by_cases hxd : x = d
    · subst x
      simp [Equiv.Perm.mul_apply, hrd, hxd]
    · have hrxne_c : rotation x ≠ c :=
        fun heq => hxd (hrx_c_iff.mp heq)
      simp [Equiv.Perm.mul_apply,
        Equiv.swap_apply_of_ne_of_ne hrxne_a hrxne_c, hxd]
  have hdirect :
      isolatePair rotation b c x =
        if x = d then a else rotation x := by
    unfold isolatePair
    rw [isolatePoint_apply_of_ne _ c x hxne_c,
      isolatePoint_apply_of_ne rotation b x hxne_b,
      ite_eq_right hrxne_b,
      isolatePoint_apply_of_ne rotation b c hbc.symm,
      ite_eq_left hrc, hrb]
    simp [hrx_c_iff]
  have hswap_ne_b :
      (Equiv.swap a c * rotation) x ≠ b := by
    rw [hswap_x]
    split_ifs <;> assumption
  have hswap_ne_c :
      (Equiv.swap a c * rotation) x ≠ c := by
    rw [hswap_x]
    split_ifs with hxd
    · exact hac
    · exact fun heq => hxd (hrx_c_iff.mp heq)
  have hswapped :
      isolatePair (Equiv.swap a c * rotation) b c x =
        (Equiv.swap a c * rotation) x := by
    unfold isolatePair
    rw [isolatePoint_apply_of_ne _ c x hxne_c,
      isolatePoint_apply_of_ne _ b x hxne_b,
      ite_eq_right hswap_ne_b,
      ite_eq_right hswap_ne_c]
  rw [← isolatePair_apply_survivor,
    ← isolatePair_apply_survivor]
  exact hswapped.trans (hswap_x.trans hdirect.symm)

/-- In the adjacent triple `c → b → a`, the split endpoints already lie
in the same rotation orbit. -/
theorem adjacentTriple_swapEndpoints_sameCycle
    (rotation : Equiv.Perm α)
    (a b c : α)
    (hrb : rotation b = a)
    (hrc : rotation c = b) :
    rotation.SameCycle a c := by
  have hcb : rotation.SameCycle c b := by
    rw [← hrc]
    exact (Equiv.Perm.sameCycle_apply_right).mpr
      (Equiv.Perm.SameCycle.refl rotation c)
  have hba : rotation.SameCycle b a := by
    rw [← hrb]
    exact (Equiv.Perm.sameCycle_apply_right).mpr
      (Equiv.Perm.SameCycle.refl rotation b)
  exact (hcb.trans hba).symm

end Undec.Core.Holant.Source.Permutation
