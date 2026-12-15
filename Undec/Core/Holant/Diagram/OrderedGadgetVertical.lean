module

public import Undec.Core.Holant.Diagram.OrderedGadgetHorizontal
public import Undec.Core.Holant.Diagram.OrderedGadgetAdjacentPairPlanarity

/-!
# Nested vertical gluing of operator gadgets

For two width-`w` operators, juxtaposition has ordered boundary
`first columns, first reversed rows, second columns, second reversed rows`.
The middle two ports are adjacent and carry the first pair of composed
indices. Closing them leaves the next pair adjacent. The fold below closes
all `w` pairs from the middle outward, retaining the first columns and
second reversed rows. This is the planar shape operation underlying
matrix composition.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.OrderedGadget

universe u

variable {R : Type u} {domainCardinality : ℕ}

/-- The last left-interface port in a partially closed vertical product. -/
def verticalLeftIndex (outerWidth remaining : ℕ) :
    Fin (outerWidth + (remaining + 1) + (remaining + 1) + outerWidth) :=
  ⟨outerWidth + remaining, by omega⟩

/-- The first right-interface port, adjacent to `verticalLeftIndex`. -/
def verticalRightIndex (outerWidth remaining : ℕ) :
    Fin (outerWidth + (remaining + 1) + (remaining + 1) + outerWidth) :=
  ⟨outerWidth + remaining + 1, by omega⟩

theorem verticalLeftIndex_ne_rightIndex
    (outerWidth remaining : ℕ) :
    verticalLeftIndex outerWidth remaining ≠
      verticalRightIndex outerWidth remaining := by
  intro heq
  have hval := congrArg Fin.val heq
  simp [verticalLeftIndex, verticalRightIndex] at hval

/-- Close the adjacent middle pair and retain the same four-block layout
with one fewer port in each interface block. -/
def verticalStep (outerWidth remaining : ℕ)
    (gadget : OrderedGadget R domainCardinality
      (outerWidth + (remaining + 1) +
        (remaining + 1) + outerWidth)) :
    OrderedGadget R domainCardinality
      (outerWidth + remaining + remaining + outerWidth) :=
  (gadget.closePair
    (verticalLeftIndex outerWidth remaining)
    (verticalRightIndex outerWidth remaining)
    (verticalLeftIndex_ne_rightIndex outerWidth remaining)).castPortCount
      (by omega)

/-- Repeatedly close the nested interface pairs. -/
def verticalFold (outerWidth : ℕ) :
    (remaining : ℕ) →
      OrderedGadget R domainCardinality
        (outerWidth + remaining + remaining + outerWidth) →
      OrderedGadget R domainCardinality (outerWidth + outerWidth)
  | 0, gadget => gadget.castPortCount (by omega)
  | remaining + 1, gadget =>
      verticalFold outerWidth remaining
        (verticalStep outerWidth remaining gadget)

/-- Compose two width-`w` operator gadgets by planar nested pair closure. -/
def verticalCompose {width : ℕ}
    (first second : OrderedGadget R domainCardinality (width + width)) :
    OrderedGadget R domainCardinality (width + width) :=
  verticalFold width width
    ((first.juxtapose second).castPortCount (by omega))

/-- One vertical closure consumes at least three structural table items. -/
theorem itemCount_verticalStep_add_three_le
    (outerWidth remaining : ℕ)
    (gadget : OrderedGadget R domainCardinality
      (outerWidth + (remaining + 1) +
        (remaining + 1) + outerWidth)) :
    (verticalStep outerWidth remaining gadget).itemCount + 3 ≤
      gadget.itemCount := by
  unfold verticalStep
  rw [castPortCount_itemCount]
  exact gadget.itemCount_closePair_add_three_le
    (verticalLeftIndex outerWidth remaining)
    (verticalRightIndex outerWidth remaining)
    (verticalLeftIndex_ne_rightIndex outerWidth remaining)

/-- The complete fold consumes at least three structural items per joined
pair. -/
theorem itemCount_verticalFold_add_three_mul_le
    (outerWidth remaining : ℕ)
    (gadget : OrderedGadget R domainCardinality
      (outerWidth + remaining + remaining + outerWidth)) :
    (verticalFold outerWidth remaining gadget).itemCount +
        3 * remaining ≤ gadget.itemCount := by
  induction remaining with
  | zero =>
      simp [verticalFold]
  | succ remaining induction =>
      have hstep := itemCount_verticalStep_add_three_le
        outerWidth remaining gadget
      have hfold := induction (verticalStep outerWidth remaining gadget)
      change
        (verticalFold outerWidth remaining
          (verticalStep outerWidth remaining gadget)).itemCount +
            3 * (remaining + 1) ≤ gadget.itemCount
      omega

/-- Vertical composition has a linear structural-size bound. -/
theorem itemCount_verticalCompose_add_three_mul_le
    {width : ℕ}
    (first second : OrderedGadget R domainCardinality (width + width)) :
    (first.verticalCompose second).itemCount + 3 * width ≤
      first.itemCount + second.itemCount := by
  unfold verticalCompose
  have h := itemCount_verticalFold_add_three_mul_le width width
    ((first.juxtapose second).castPortCount (by omega))
  simpa only [castPortCount_itemCount, itemCount_juxtapose] using h

/-- The predecessor of the left middle port; it is a third distinct port
whenever the outer operator width is positive. -/
private def verticalThirdIndex
    (outerWidth remaining : ℕ) (hpositive : 0 < outerWidth) :
    Fin (outerWidth + (remaining + 1) +
      (remaining + 1) + outerWidth) :=
  ⟨outerWidth + remaining - 1, by omega⟩

/-- Each middle pair is adjacent in the cyclic boundary rotation, so one
vertical fold step preserves componentwise outer-planarity. -/
theorem verticalStep_isComponentwiseOuterPlane
    (outerWidth remaining : ℕ)
    (hpositive : 0 < outerWidth)
    (gadget : OrderedGadget R domainCardinality
      (outerWidth + (remaining + 1) +
        (remaining + 1) + outerWidth))
    (hplanar : gadget.IsComponentwiseOuterPlane) :
    (verticalStep outerWidth remaining gadget).IsComponentwiseOuterPlane := by
  let first := verticalLeftIndex outerWidth remaining
  let second := verticalRightIndex outerWidth remaining
  let third := verticalThirdIndex outerWidth remaining hpositive
  haveI : NeZero
      (outerWidth + (remaining + 1) +
        (remaining + 1) + outerWidth) := ⟨by omega⟩
  have hfirstSecond : first ≠ second :=
    verticalLeftIndex_ne_rightIndex outerWidth remaining
  have hthirdFirst : third ≠ first := by
    intro heq
    have hval := congrArg Fin.val heq
    dsimp [first, third, verticalLeftIndex,
      verticalThirdIndex] at hval
    omega
  have hthirdSecond : third ≠ second := by
    intro heq
    have hval := congrArg Fin.val heq
    dsimp [second, third, verticalRightIndex,
      verticalThirdIndex] at hval
    omega
  have hfirstNonzero : first ≠ 0 := by
    intro heq
    have hval := congrArg Fin.val heq
    dsimp [first, verticalLeftIndex] at hval
    omega
  have hsecondNonzero : second ≠ 0 := by
    intro heq
    have hval := congrArg Fin.val heq
    dsimp [second, verticalRightIndex] at hval
    omega
  have hfirstPred :
      (finRotate
        (outerWidth + (remaining + 1) +
          (remaining + 1) + outerWidth)).symm first = third := by
    apply Fin.ext
    rw [coe_finRotate_symm_of_ne_zero hfirstNonzero]
    dsimp [first, third, verticalLeftIndex,
      verticalThirdIndex]
  have hsecondPred :
      (finRotate
        (outerWidth + (remaining + 1) +
          (remaining + 1) + outerWidth)).symm second = first := by
    apply Fin.ext
    rw [coe_finRotate_symm_of_ne_zero hsecondNonzero]
    dsimp [first, second, verticalLeftIndex,
      verticalRightIndex]
  unfold verticalStep
  apply castPortCount_isComponentwiseOuterPlane
  exact gadget.closePair_adjacent_isComponentwiseOuterPlane
    first second third
    hfirstSecond hthirdFirst hthirdSecond
    hfirstPred hsecondPred hplanar

/-- Every prefix of the nested fold stays componentwise outer-plane when
its number of remaining pairs is at most the outer width. -/
theorem verticalFold_isComponentwiseOuterPlane
    (outerWidth remaining : ℕ)
    (hremaining : remaining ≤ outerWidth)
    (gadget : OrderedGadget R domainCardinality
      (outerWidth + remaining + remaining + outerWidth))
    (hplanar : gadget.IsComponentwiseOuterPlane) :
    (verticalFold outerWidth remaining gadget).IsComponentwiseOuterPlane := by
  induction remaining with
  | zero =>
      exact castPortCount_isComponentwiseOuterPlane _ gadget hplanar
  | succ remaining induction =>
      have hpositive : 0 < outerWidth := by omega
      exact induction (by omega)
        (verticalStep outerWidth remaining gadget)
        (verticalStep_isComponentwiseOuterPlane
          outerWidth remaining hpositive gadget hplanar)

/-- Planar width-`w` operators remain planar under nested vertical
composition. -/
theorem verticalCompose_isComponentwiseOuterPlane
    {width : ℕ}
    (first second : OrderedGadget R domainCardinality (width + width))
    (hfirst : first.IsComponentwiseOuterPlane)
    (hsecond : second.IsComponentwiseOuterPlane) :
    (first.verticalCompose second).IsComponentwiseOuterPlane := by
  unfold verticalCompose
  apply verticalFold_isComponentwiseOuterPlane width width (by omega)
  apply castPortCount_isComponentwiseOuterPlane
  exact juxtapose_isComponentwiseOuterPlane
    first second hfirst hsecond

end Undec.Core.Holant.Diagram.OrderedGadget
