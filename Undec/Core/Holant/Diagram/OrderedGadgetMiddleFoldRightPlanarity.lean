module

public import Undec.Core.Holant.Diagram.OrderedGadgetMiddleFold

/-!
# Planarity at the zero-left end of a middle fold

When the left outer block is empty, the last middle pair occupies boundary
positions zero and one. A nonempty right outer block supplies the third
cyclic boundary port needed for the planar adjacent-pair glue theorem.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.OrderedGadget

universe u

variable {R : Type u} {d : ℕ}

/-- Closing the final pair at positions zero and one preserves planarity
when a right outer port remains. -/
theorem middleStep_zeroLeft_zero_isComponentwiseOuterPlane
    (right : ℕ) (hright : 0 < right)
    (gadget : OrderedGadget R d
      (0 + (0 + 1) + (0 + 1) + right))
    (hplanar : gadget.IsComponentwiseOuterPlane) :
    (middleStep 0 right 0 gadget).IsComponentwiseOuterPlane := by
  let first := middleLeftIndex 0 right 0
  let second := middleRightIndex 0 right 0
  let third : Fin (0 + (0 + 1) + (0 + 1) + right) :=
    ⟨right + 1, by omega⟩
  haveI : NeZero (0 + (0 + 1) + (0 + 1) + right) :=
    ⟨by omega⟩
  have hfirstSecond : first ≠ second :=
    middleLeftIndex_ne_rightIndex 0 right 0
  have hthirdFirst : third ≠ first := by
    intro heq
    have hval := congrArg Fin.val heq
    dsimp [first, third, middleLeftIndex] at hval
    omega
  have hthirdSecond : third ≠ second := by
    intro heq
    have hval := congrArg Fin.val heq
    dsimp [second, third, middleRightIndex] at hval
    omega
  have hfirstPred :
      (finRotate (0 + (0 + 1) + (0 + 1) + right)).symm
        first = third := by
    apply (finRotate _).symm_apply_eq.mpr
    apply Fin.ext
    rw [finRotate_apply]
    simp [first, third, middleLeftIndex, Fin.add_def]
    have hsum : right + 1 + 1 = 2 + right := by omega
    rw [hsum, Nat.mod_self]
  have hsecondPred :
      (finRotate (0 + (0 + 1) + (0 + 1) + right)).symm
        second = first := by
    apply Fin.ext
    have hsecondNonzero : second ≠ 0 := by
      intro heq
      have hval := congrArg Fin.val heq
      dsimp [second, middleRightIndex] at hval
      omega
    rw [coe_finRotate_symm_of_ne_zero hsecondNonzero]
    dsimp [first, second, middleLeftIndex,
      middleRightIndex]
  unfold middleStep
  apply castPortCount_isComponentwiseOuterPlane
  exact gadget.closePair_adjacent_isComponentwiseOuterPlane
    first second third hfirstSecond hthirdFirst hthirdSecond
    hfirstPred hsecondPred hplanar

/-- Every closure prefix is planar when the left outer block is empty
and the right outer block is nonempty. -/
theorem middleFold_zeroLeft_isComponentwiseOuterPlane
    (right remaining : ℕ) (hright : 0 < right)
    (gadget : OrderedGadget R d
      (0 + remaining + remaining + right))
    (hplanar : gadget.IsComponentwiseOuterPlane) :
    (middleFold 0 right remaining gadget).IsComponentwiseOuterPlane := by
  induction remaining with
  | zero =>
      exact castPortCount_isComponentwiseOuterPlane
        _ gadget hplanar
  | succ remaining induction =>
      apply induction (middleStep 0 right remaining gadget)
      cases remaining with
      | zero =>
          exact middleStep_zeroLeft_zero_isComponentwiseOuterPlane
            right hright gadget hplanar
      | succ remaining =>
          exact middleStep_isComponentwiseOuterPlane
            0 right (remaining + 1) (by omega)
              gadget hplanar

end Undec.Core.Holant.Diagram.OrderedGadget
