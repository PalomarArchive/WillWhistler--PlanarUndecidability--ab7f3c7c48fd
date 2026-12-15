module

public import Undec.Core.Holant.Diagram.OrderedGadgetVertical

/-!
# Nested interface closure with unequal outer boundary blocks

The ordered boundary is `left outer, left interface, right interface,
right outer`. Pairing the two adjacent middle ports from the centre
outwards leaves the same layout with one shorter interface. The two outer
blocks may have different widths. In particular, an equality cup joined
to an arbitrary open gadget has a left outer block and no right outer
block, so this fold expresses its concrete cap contraction.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.OrderedGadget

universe u

variable {R : Type u} {d : ℕ}

/-- Last port of the left interface before a middle-pair closure. -/
def middleLeftIndex (left right remaining : ℕ) :
    Fin (left + (remaining + 1) + (remaining + 1) + right) :=
  ⟨left + remaining, by omega⟩

/-- First port of the right interface, next to `middleLeftIndex`. -/
def middleRightIndex (left right remaining : ℕ) :
    Fin (left + (remaining + 1) + (remaining + 1) + right) :=
  ⟨left + remaining + 1, by omega⟩

theorem middleLeftIndex_ne_rightIndex
    (left right remaining : ℕ) :
    middleLeftIndex left right remaining ≠
      middleRightIndex left right remaining := by
  intro heq
  have hval := congrArg Fin.val heq
  simp [middleLeftIndex, middleRightIndex] at hval

/-- Close one adjacent middle pair and preserve the four-block layout. -/
def middleStep (left right remaining : ℕ)
    (gadget : OrderedGadget R d
      (left + (remaining + 1) + (remaining + 1) + right)) :
    OrderedGadget R d
      (left + remaining + remaining + right) :=
  (gadget.closePair
    (middleLeftIndex left right remaining)
    (middleRightIndex left right remaining)
    (middleLeftIndex_ne_rightIndex left right remaining)).castPortCount
      (by omega)

/-- Close every pair of a nested interface. -/
def middleFold (left right : ℕ) :
    (remaining : ℕ) →
      OrderedGadget R d
        (left + remaining + remaining + right) →
      OrderedGadget R d (left + right)
  | 0, gadget => gadget.castPortCount (by omega)
  | remaining + 1, gadget =>
      middleFold left right remaining
        (middleStep left right remaining gadget)

/-- One middle closure removes at least three structural table entries. -/
theorem itemCount_middleStep_add_three_le
    (left right remaining : ℕ)
    (gadget : OrderedGadget R d
      (left + (remaining + 1) + (remaining + 1) + right)) :
    (middleStep left right remaining gadget).itemCount + 3 ≤
      gadget.itemCount := by
  unfold middleStep
  rw [castPortCount_itemCount]
  exact gadget.itemCount_closePair_add_three_le
    (middleLeftIndex left right remaining)
    (middleRightIndex left right remaining)
    (middleLeftIndex_ne_rightIndex left right remaining)

/-- The whole fold has a linear structural-size decrease. -/
theorem itemCount_middleFold_add_three_mul_le
    (left right remaining : ℕ)
    (gadget : OrderedGadget R d
      (left + remaining + remaining + right)) :
    (middleFold left right remaining gadget).itemCount +
        3 * remaining ≤ gadget.itemCount := by
  induction remaining with
  | zero => simp [middleFold]
  | succ remaining induction =>
      have hstep := itemCount_middleStep_add_three_le
        left right remaining gadget
      have hfold := induction
        (middleStep left right remaining gadget)
      change
        (middleFold left right remaining
          (middleStep left right remaining gadget)).itemCount +
            3 * (remaining + 1) ≤ gadget.itemCount
      omega

/-- Predecessor of the left middle port, available when the left outer
block is nonempty. -/
private def middleThirdIndex
    (left right remaining : ℕ)
    (hbefore : 0 < left + remaining) :
    Fin (left + (remaining + 1) + (remaining + 1) + right) :=
  ⟨left + remaining - 1, by omega⟩

/-- A middle-pair closure preserves componentwise outer-planarity when
there is a preceding outer port. -/
theorem middleStep_isComponentwiseOuterPlane
    (left right remaining : ℕ)
    (hbefore : 0 < left + remaining)
    (gadget : OrderedGadget R d
      (left + (remaining + 1) + (remaining + 1) + right))
    (hplanar : gadget.IsComponentwiseOuterPlane) :
    (middleStep left right remaining gadget).IsComponentwiseOuterPlane := by
  let first := middleLeftIndex left right remaining
  let second := middleRightIndex left right remaining
  let third := middleThirdIndex left right remaining hbefore
  haveI : NeZero
      (left + (remaining + 1) + (remaining + 1) + right) :=
    ⟨by omega⟩
  have hfirstSecond : first ≠ second :=
    middleLeftIndex_ne_rightIndex left right remaining
  have hthirdFirst : third ≠ first := by
    intro heq
    have hval := congrArg Fin.val heq
    dsimp [first, third, middleLeftIndex,
      middleThirdIndex] at hval
    omega
  have hthirdSecond : third ≠ second := by
    intro heq
    have hval := congrArg Fin.val heq
    dsimp [second, third, middleRightIndex,
      middleThirdIndex] at hval
    omega
  have hfirstNonzero : first ≠ 0 := by
    intro heq
    have hval := congrArg Fin.val heq
    dsimp [first, middleLeftIndex] at hval
    omega
  have hsecondNonzero : second ≠ 0 := by
    intro heq
    have hval := congrArg Fin.val heq
    dsimp [second, middleRightIndex] at hval
    omega
  have hfirstPred :
      (finRotate
        (left + (remaining + 1) +
          (remaining + 1) + right)).symm first = third := by
    apply Fin.ext
    rw [coe_finRotate_symm_of_ne_zero hfirstNonzero]
    dsimp [first, third, middleLeftIndex,
      middleThirdIndex]
  have hsecondPred :
      (finRotate
        (left + (remaining + 1) +
          (remaining + 1) + right)).symm second = first := by
    apply Fin.ext
    rw [coe_finRotate_symm_of_ne_zero hsecondNonzero]
    dsimp [first, second, middleLeftIndex,
      middleRightIndex]
  unfold middleStep
  apply castPortCount_isComponentwiseOuterPlane
  exact gadget.closePair_adjacent_isComponentwiseOuterPlane
    first second third
    hfirstSecond hthirdFirst hthirdSecond
    hfirstPred hsecondPred hplanar

/-- Every prefix is planar when the initial left outer block has at least
as many ports as there are interface pairs. The zero-width case is covered
without a closure step. -/
theorem middleFold_isComponentwiseOuterPlane
    (left right remaining : ℕ)
    (hremaining : remaining ≤ left)
    (gadget : OrderedGadget R d
      (left + remaining + remaining + right))
    (hplanar : gadget.IsComponentwiseOuterPlane) :
    (middleFold left right remaining gadget).IsComponentwiseOuterPlane := by
  induction remaining with
  | zero =>
      exact castPortCount_isComponentwiseOuterPlane
        _ gadget hplanar
  | succ remaining induction =>
      exact induction (by omega)
        (middleStep left right remaining gadget)
        (middleStep_isComponentwiseOuterPlane
          left right remaining (by omega) gadget hplanar)

end Undec.Core.Holant.Diagram.OrderedGadget
