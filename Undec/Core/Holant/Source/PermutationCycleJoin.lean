module

public import Undec.Core.Holant.Source.PermutationOrbitSum
public import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Joining two ordered finite cycles

The predecessor cycle on a concatenated finite order is obtained from the
disjoint sum of the two predecessor cycles by swapping their two wrap
targets.  This elementary permutation identity is the neutral rotation
fact behind the distinguished-boundary vertex of a shape-code disjoint
union.

The empty-side identities are stated separately so every use makes its
degeneracy branch visible.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.Permutation

/-- Final point of a nonempty finite order, without changing its type to a
successor normal form. -/
def lastOfPositive
    {count : ℕ} (hpositive : 0 < count) :
    Fin count :=
  ⟨count - 1, by omega⟩

@[simp]
theorem lastOfPositive_val
    {count : ℕ} (hpositive : 0 < count) :
    (lastOfPositive hpositive).val =
      count - 1 :=
  rfl

/-- The modular predecessor of zero is the final point of any nonempty
finite order, stated without normalising the order size to successor
syntax. -/
@[simp]
theorem finNegOne_val
    {count : ℕ} [NeZero count] :
    ((-1 : Fin count).val) = count - 1 := by
  obtain ⟨base, rfl⟩ :=
    Nat.exists_eq_succ_of_ne_zero
      (NeZero.ne count)
  exact Fin.coe_neg_one

/-- Cyclic predecessor commutes with transport across an equality of finite
cardinalities. -/
theorem finRotate_symm_cast
    {sourceCount targetCount : ℕ}
    (hcount : sourceCount = targetCount)
    (point : Fin sourceCount) :
    (finRotate targetCount).symm
        (Fin.cast hcount point) =
      Fin.cast hcount
        ((finRotate sourceCount).symm point) := by
  subst targetCount
  rfl

/-- Concatenated cyclic predecessor is a single cross-summand target swap
after the disjoint predecessor cycles. -/
theorem finSumFinEquiv_swap_sumPredecessor
    (leftCount rightCount : ℕ)
    (hleft : 0 < leftCount)
    (hright : 0 < rightCount)
    (point : Fin leftCount ⊕ Fin rightCount) :
    (@finSumFinEquiv leftCount rightCount)
        ((Equiv.swap
            (Sum.inl (lastOfPositive hleft))
            (Sum.inr (lastOfPositive hright)) *
          Equiv.Perm.sumCongr
            (finRotate leftCount).symm
            (finRotate rightCount).symm)
          point) =
      (finRotate (leftCount + rightCount)).symm
        ((@finSumFinEquiv
          leftCount rightCount) point) := by
  obtain ⟨leftBase, rfl⟩ :=
    Nat.exists_eq_succ_of_ne_zero
      (Nat.ne_of_gt hleft)
  obtain ⟨rightBase, rfl⟩ :=
    Nat.exists_eq_succ_of_ne_zero
      (Nat.ne_of_gt hright)
  letI : NeZero (leftBase + 1) :=
    ⟨Nat.succ_ne_zero leftBase⟩
  letI : NeZero (rightBase + 1) :=
    ⟨Nat.succ_ne_zero rightBase⟩
  letI :
      NeZero ((leftBase + 1) + (rightBase + 1)) :=
    ⟨by omega⟩
  cases point with
  | inl point =>
      change
        (@finSumFinEquiv
          (leftBase + 1) (rightBase + 1))
            (Equiv.swap
              (Sum.inl (lastOfPositive hleft))
              (Sum.inr (lastOfPositive hright))
              (Sum.inl
                ((finRotate
                  (leftBase + 1)).symm point))) =
          (finRotate
            ((leftBase + 1) +
              (rightBase + 1))).symm
            (Fin.castAdd (rightBase + 1) point)
      by_cases hzero : point = 0
      · subst point
        have hleftPredecessor :
            (finRotate (leftBase + 1)).symm
                (0 : Fin (leftBase + 1)) =
              lastOfPositive hleft := by
          apply Fin.ext
          rw [finRotate_symm_apply,
            Fin.coe_sub_one]
          simp [lastOfPositive]
        have htotalPredecessor :
            (finRotate
              ((leftBase + 1) +
                (rightBase + 1))).symm
                (Fin.castAdd (rightBase + 1)
                  (0 : Fin (leftBase + 1))) =
              Fin.natAdd (leftBase + 1)
                (lastOfPositive hright) := by
          rw [show
            Fin.castAdd (rightBase + 1)
                (0 : Fin (leftBase + 1)) =
              (0 :
                Fin
                  ((leftBase + 1) +
                    (rightBase + 1))) from
              Fin.ext rfl]
          apply Fin.ext
          rw [finRotate_symm_apply,
            Fin.coe_sub_one]
          simp [lastOfPositive]
        rw [hleftPredecessor,
          Equiv.swap_apply_left]
        exact htotalPredecessor.symm
      · have hleftPredecessor_ne_last :
            (finRotate (leftBase + 1)).symm point ≠
              lastOfPositive hleft := by
          intro hequal
          have hvalue := congrArg Fin.val hequal
          rw [
            coe_finRotate_symm_of_ne_zero
              hzero
          ] at hvalue
          simp only [lastOfPositive_val] at hvalue
          omega
        have hsumNonzero :
            Fin.castAdd (rightBase + 1) point ≠
              (0 :
                Fin
                  ((leftBase + 1) +
                    (rightBase + 1))) := by
          intro hequal
          apply hzero
          apply Fin.ext
          have hvalue := congrArg Fin.val hequal
          simpa using hvalue
        rw [
          Equiv.swap_apply_of_ne_of_ne
            (by
              intro hequal
              exact
                hleftPredecessor_ne_last
                  (Sum.inl.inj hequal))
            (by simp)
        ]
        apply Fin.ext
        simp only [
          finSumFinEquiv_apply_left,
          Fin.val_castAdd,
          coe_finRotate_symm_of_ne_zero
            hzero,
          coe_finRotate_symm_of_ne_zero
            hsumNonzero
        ]
  | inr point =>
      change
        (@finSumFinEquiv
          (leftBase + 1) (rightBase + 1))
            (Equiv.swap
              (Sum.inl (lastOfPositive hleft))
              (Sum.inr (lastOfPositive hright))
              (Sum.inr
                ((finRotate
                  (rightBase + 1)).symm point))) =
          (finRotate
            ((leftBase + 1) +
              (rightBase + 1))).symm
            (Fin.natAdd (leftBase + 1) point)
      by_cases hzero : point = 0
      · subst point
        have hrightPredecessor :
            (finRotate (rightBase + 1)).symm
                (0 : Fin (rightBase + 1)) =
              lastOfPositive hright := by
          apply Fin.ext
          rw [finRotate_symm_apply,
            Fin.coe_sub_one]
          simp [lastOfPositive]
        have htotalPredecessor :
            (finRotate
              ((leftBase + 1) +
                (rightBase + 1))).symm
                (Fin.natAdd (leftBase + 1)
                  (0 : Fin (rightBase + 1))) =
              Fin.castAdd (rightBase + 1)
                (lastOfPositive hleft) := by
          apply Fin.ext
          rw [
            coe_finRotate_symm_of_ne_zero
              (by
                intro hequal
                have hvalue :=
                  congrArg Fin.val hequal
                simp at hvalue)
          ]
          simp [lastOfPositive]
        rw [hrightPredecessor,
          Equiv.swap_apply_right]
        exact htotalPredecessor.symm
      · have hrightPredecessor_ne_last :
            (finRotate (rightBase + 1)).symm point ≠
              lastOfPositive hright := by
          intro hequal
          have hvalue := congrArg Fin.val hequal
          rw [
            coe_finRotate_symm_of_ne_zero
              hzero
          ] at hvalue
          simp only [lastOfPositive_val] at hvalue
          omega
        have hsumNonzero :
            Fin.natAdd (leftBase + 1) point ≠
              (0 :
                Fin
                  ((leftBase + 1) +
                    (rightBase + 1))) := by
          intro hequal
          have hvalue := congrArg Fin.val hequal
          simp at hvalue
        rw [
          Equiv.swap_apply_of_ne_of_ne
            (by simp)
            (by
              intro hequal
              exact
                hrightPredecessor_ne_last
                  (Sum.inr.inj hequal))
        ]
        change
          Fin.natAdd (leftBase + 1)
              ((finRotate
                (rightBase + 1)).symm point) =
            (finRotate
              ((leftBase + 1) +
                (rightBase + 1))).symm
              (Fin.natAdd (leftBase + 1) point)
        apply Fin.ext
        change
          (leftBase + 1) +
                ((finRotate
                  (rightBase + 1)).symm point).val =
            ((finRotate
              ((leftBase + 1) +
                (rightBase + 1))).symm
              (Fin.natAdd
                (leftBase + 1) point)).val
        rw [
          coe_finRotate_symm_of_ne_zero
            hzero,
          coe_finRotate_symm_of_ne_zero
            hsumNonzero
        ]
        change
          (leftBase + 1) + (point.val - 1) =
            (leftBase + 1 + point.val) - 1
        have hpointPositive : 0 < point.val := by
          exact
            (Fin.pos_iff_ne_zero.mpr hzero)
        omega

/-- With an empty left order, concatenation is the unchanged right
predecessor cycle. -/
theorem finSumFinEquiv_sumPredecessor_left_zero
    (rightCount : ℕ)
    (point : Fin 0 ⊕ Fin rightCount) :
    (@finSumFinEquiv 0 rightCount)
        ((Equiv.Perm.sumCongr
          (finRotate 0).symm
          (finRotate rightCount).symm)
          point) =
      (finRotate (0 + rightCount)).symm
        ((@finSumFinEquiv
          0 rightCount) point) := by
  cases point with
  | inl point =>
      exact Fin.elim0 point
  | inr point =>
      have hpositive : 0 < rightCount :=
        Nat.zero_lt_of_lt point.isLt
      obtain ⟨rightBase, rfl⟩ :=
        Nat.exists_eq_succ_of_ne_zero
          (Nat.ne_of_gt hpositive)
      change
        Fin.natAdd 0
            ((finRotate
              (rightBase + 1)).symm point) =
          (finRotate
            (0 + (rightBase + 1))).symm
            (Fin.natAdd 0 point)
      have hnatAdd
          (entry : Fin (rightBase + 1)) :
          Fin.natAdd 0 entry =
            Fin.cast
              (Nat.zero_add
                (rightBase + 1)).symm
              entry :=
        Fin.ext (by simp)
      simp only [hnatAdd]
      apply Fin.ext
      simp only [Fin.val_cast]
      by_cases hzero : point = 0
      · subst point
        rw [finRotate_symm_apply,
          Fin.coe_sub_one,
          finRotate_symm_apply,
          Fin.coe_sub_one]
        simp
      · rw [
          coe_finRotate_symm_of_ne_zero
            hzero,
          coe_finRotate_symm_of_ne_zero
            (by
              intro hequal
              apply hzero
              apply Fin.ext
              have hvalue :=
                congrArg Fin.val hequal
              simpa using hvalue)
        ]
        simp only [Fin.val_cast]

/-- With an empty right order, concatenation is the unchanged left
predecessor cycle. -/
theorem finSumFinEquiv_sumPredecessor_right_zero
    (leftCount : ℕ)
    (point : Fin leftCount ⊕ Fin 0) :
    (@finSumFinEquiv leftCount 0)
        ((Equiv.Perm.sumCongr
          (finRotate leftCount).symm
          (finRotate 0).symm)
          point) =
      (finRotate (leftCount + 0)).symm
        ((@finSumFinEquiv
          leftCount 0) point) := by
  cases point with
  | inl point =>
      change
        Fin.castAdd 0
            ((finRotate leftCount).symm point) =
          (finRotate (leftCount + 0)).symm
            (Fin.castAdd 0 point)
      have hcastAdd
          (entry : Fin leftCount) :
          Fin.castAdd 0 entry = entry :=
        Fin.ext rfl
      simp only [Nat.add_zero, hcastAdd]
  | inr point =>
      exact Fin.elim0 point

end Undec.Core.Holant.Source.Permutation
