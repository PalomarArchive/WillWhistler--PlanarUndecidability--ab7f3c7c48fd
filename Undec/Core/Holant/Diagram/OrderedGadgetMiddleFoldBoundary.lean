module

public import Undec.Core.Holant.Diagram.OrderedGadgetMiddleFoldSum
public import Undec.Core.Holant.Encoding.IndexRemovalCorrectness

/-!
# Explicit boundary coordinates for asymmetric middle closure

The recursively restored interface assignment is the four ordered blocks
`left outer, reversed left interface, right interface, right outer`.
The outer blocks may have unequal widths.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.OrderedGadget

open Undec.Core.Holant.Encoding.FinRemoval
open Undec.Core.Holant.Encoding.IndexRemoval
open Undec.Core.Holant.Diagram.HalfEdge

universe u

variable {R : Type u} {domainCardinality : ℕ}

/-- Explicit coordinates for a partially glued middle interface. -/
def flatMiddleAssignment (leftWidth rightWidth remaining : ℕ)
    (outer : Fin (leftWidth + rightWidth) → Domain domainCardinality)
    (middle : Fin remaining → Domain domainCardinality)
    (index : Fin (leftWidth + remaining + remaining + rightWidth)) :
    Domain domainCardinality :=
  if hfirst : index.val < leftWidth then
    outer ⟨index.val, by omega⟩
  else if hleft : index.val < leftWidth + remaining then
    middle ⟨leftWidth + remaining - 1 - index.val, by omega⟩
  else if hright : index.val < leftWidth + remaining + remaining then
    middle ⟨index.val - (leftWidth + remaining), by omega⟩
  else
    outer ⟨index.val - (remaining + remaining), by omega⟩

/-- The canonical two-index deletion shifts surviving positions past the
adjacent middle pair by exactly two. -/
theorem middleSurvivor_value
    (leftWidth rightWidth remaining : ℕ)
    (index : Fin (leftWidth + (remaining + 1) +
      (remaining + 1) + rightWidth))
    (hleft : index ≠ middleLeftIndex leftWidth rightWidth remaining)
    (hright : index ≠ middleRightIndex leftWidth rightWidth remaining) :
    (removeTwoEquivOfDistinct
      (middleLeftIndex leftWidth rightWidth remaining)
      (middleRightIndex leftWidth rightWidth remaining)
      (middleLeftIndex_ne_rightIndex leftWidth rightWidth remaining)
      ⟨index, hleft, hright⟩).val =
        if index.val < leftWidth + remaining then
          index.val else index.val - 2 := by
  rw [removeTwoEquivOfDistinct_val]
  have hp : index.val ≠ leftWidth + remaining := by
    intro heq
    apply hleft
    apply Fin.ext
    exact heq
  have hq : index.val ≠ leftWidth + remaining + 1 := by
    intro heq
    apply hright
    apply Fin.ext
    exact heq
  change compressTwo (leftWidth + remaining)
    (leftWidth + remaining + 1) index.val = _
  unfold compressTwo removedBelow
  split_ifs <;> omega

/-- Deleting one middle pair turns the explicit four-block assignment into
the assignment for one fewer pair, with the first middle value removed. -/
private theorem flatMiddleAssignment_step
    (leftWidth rightWidth remaining : ℕ)
    (outer : Fin (leftWidth + rightWidth) → Domain domainCardinality)
    (middle : Fin (remaining + 1) → Domain domainCardinality) :
    flatMiddleAssignment leftWidth rightWidth (remaining + 1) outer middle =
      extendBoundaryAssignment
        (middleLeftIndex leftWidth rightWidth remaining)
        (middleRightIndex leftWidth rightWidth remaining)
        ((flatMiddleAssignment leftWidth rightWidth remaining outer
          (middle ∘ Fin.succ) ∘ Fin.cast (by omega)) ∘
          removeTwoEquivOfDistinct
            (middleLeftIndex leftWidth rightWidth remaining)
            (middleRightIndex leftWidth rightWidth remaining)
            (middleLeftIndex_ne_rightIndex leftWidth rightWidth remaining))
        (middle 0) := by
  funext index
  let left := middleLeftIndex leftWidth rightWidth remaining
  let right := middleRightIndex leftWidth rightWidth remaining
  by_cases hleft : index = left
  · subst index
    simp [left, flatMiddleAssignment,
      middleLeftIndex, middleRightIndex]
  by_cases hright : index = right
  · subst index
    have hnotFirst :
        ¬ leftWidth + remaining + 1 < leftWidth := by omega
    have hnotLeft :
        ¬ leftWidth + remaining + 1 <
          leftWidth + (remaining + 1) := by omega
    have hrightBlock :
        leftWidth + remaining + 1 <
          leftWidth + (remaining + 1) + (remaining + 1) := by omega
    simp [right, flatMiddleAssignment,
      middleLeftIndex, middleRightIndex,
      hnotFirst, hnotLeft, hrightBlock]
  let survivor : {candidate : Fin (leftWidth + (remaining + 1) +
      (remaining + 1) + rightWidth) //
      candidate ≠ left ∧ candidate ≠ right} :=
    ⟨index, hleft, hright⟩
  change flatMiddleAssignment leftWidth rightWidth (remaining + 1) outer middle index =
    extendBoundaryAssignment left right
      ((flatMiddleAssignment leftWidth rightWidth remaining outer
        (middle ∘ Fin.succ) ∘ Fin.cast (by omega)) ∘
        removeTwoEquivOfDistinct left right
          (middleLeftIndex_ne_rightIndex leftWidth rightWidth remaining))
      (middle 0) survivor.val
  rw [extendBoundaryAssignment_surviving]
  let smaller := Fin.cast (by omega :
      (leftWidth + (remaining + 1) + (remaining + 1) + rightWidth) - 2 =
        leftWidth + remaining + remaining + rightWidth)
      (removeTwoEquivOfDistinct left right
        (middleLeftIndex_ne_rightIndex leftWidth rightWidth remaining) survivor)
  change flatMiddleAssignment leftWidth rightWidth (remaining + 1) outer middle index =
    flatMiddleAssignment leftWidth rightWidth remaining outer
      (middle ∘ Fin.succ) smaller
  have hvalue : smaller.val =
      if index.val < leftWidth + remaining then
        index.val else index.val - 2 := by
    simpa only [smaller, Fin.val_cast] using
      middleSurvivor_value leftWidth rightWidth remaining index hleft hright
  have hp : index.val ≠ leftWidth + remaining := by
    intro heq
    apply hleft
    apply Fin.ext
    exact heq
  have hq : index.val ≠ leftWidth + remaining + 1 := by
    intro heq
    apply hright
    apply Fin.ext
    exact heq
  by_cases hfirst : index.val < leftWidth
  · have hsmall : smaller.val = index.val := by
      rw [hvalue, ite_eq_left (by omega)]
    simp [flatMiddleAssignment, hfirst, hsmall]
  by_cases hinterface : index.val < leftWidth + remaining
  · have hsmall : smaller.val = index.val := by
      rw [hvalue, ite_eq_left hinterface]
    have hbigFirst : ¬ index.val < leftWidth := by omega
    have hsuccLeft : index.val < leftWidth + (remaining + 1) := by omega
    simp [flatMiddleAssignment, hbigFirst,
      hinterface, hsuccLeft, hsmall]
    apply congrArg middle
    apply Fin.ext
    change leftWidth + remaining - index.val =
      leftWidth + remaining - 1 - index.val + 1
    omega
  by_cases hrightBlock : index.val <
      leftWidth + (remaining + 1) + (remaining + 1)
  · have hsmall : smaller.val = index.val - 2 := by
      rw [hvalue, ite_eq_right hinterface]
    have hsmallFirst : ¬ smaller.val < leftWidth := by omega
    have hsmallLeft : ¬ smaller.val < leftWidth + remaining := by omega
    have hsmallRight : smaller.val < leftWidth + remaining + remaining := by omega
    have hbigFirst : ¬ index.val < leftWidth := by omega
    have hbigLeft : ¬ index.val < leftWidth + (remaining + 1) := by omega
    simp [flatMiddleAssignment, hbigFirst, hbigLeft,
      hsmallFirst, hsmallLeft, hsmallRight, hrightBlock]
    apply congrArg middle
    apply Fin.ext
    change index.val - (leftWidth + (remaining + 1)) =
      smaller.val - (leftWidth + remaining) + 1
    rw [hsmall]
    omega
  · have hsmall : smaller.val = index.val - 2 := by
      rw [hvalue, ite_eq_right hinterface]
    have hsmallFirst : ¬ smaller.val < leftWidth := by omega
    have hsmallLeft : ¬ smaller.val < leftWidth + remaining := by omega
    have hsmallRight : ¬ smaller.val < leftWidth + remaining + remaining := by omega
    have hbigFirst : ¬ index.val < leftWidth := by omega
    have hbigLeft : ¬ index.val < leftWidth + (remaining + 1) := by omega
    simp [flatMiddleAssignment, hbigFirst, hbigLeft,
      hsmallFirst, hsmallLeft, hsmallRight, hrightBlock]
    apply congrArg outer
    apply Fin.ext
    change index.val - ((remaining + 1) + (remaining + 1)) =
      smaller.val - (remaining + remaining)
    rw [hsmall]
    omega

/-- The restored assignment of the vertical fold has exactly the expected
four ordered boundary blocks. -/
theorem expandMiddleAssignment_eq_flat
    (leftWidth rightWidth remaining : ℕ)
    (gadget : OrderedGadget R domainCardinality
      (leftWidth + remaining + remaining + rightWidth))
    (outer : Fin (leftWidth + rightWidth) → Domain domainCardinality)
    (middle : Fin remaining → Domain domainCardinality) :
    expandMiddleAssignment leftWidth rightWidth remaining gadget outer middle =
      flatMiddleAssignment leftWidth rightWidth remaining outer middle := by
  induction remaining with
  | zero =>
      funext index
      by_cases hfirst : index.val < leftWidth
      · simp [expandMiddleAssignment, flatMiddleAssignment, hfirst]
      · simp [expandMiddleAssignment, flatMiddleAssignment, hfirst]
  | succ remaining induction =>
      change
        extendBoundaryAssignment
          (middleLeftIndex leftWidth rightWidth remaining)
          (middleRightIndex leftWidth rightWidth remaining)
          ((expandMiddleAssignment leftWidth rightWidth remaining
            (middleStep leftWidth rightWidth remaining gadget)
            outer (middle ∘ Fin.succ) ∘ Fin.cast (by omega)) ∘
            removeTwoEquivOfDistinct
              (middleLeftIndex leftWidth rightWidth remaining)
              (middleRightIndex leftWidth rightWidth remaining)
              (middleLeftIndex_ne_rightIndex leftWidth rightWidth remaining))
          (middle 0) = _
      rw [induction (middleStep leftWidth rightWidth remaining gadget)
        (middle ∘ Fin.succ)]
      exact (flatMiddleAssignment_step leftWidth rightWidth remaining outer middle).symm

end Undec.Core.Holant.Diagram.OrderedGadget
