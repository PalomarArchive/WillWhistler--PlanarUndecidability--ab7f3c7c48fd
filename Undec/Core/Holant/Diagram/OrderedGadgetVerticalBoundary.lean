module

public import Undec.Core.Holant.Diagram.OrderedGadgetVerticalSum
public import Undec.Core.Holant.Encoding.IndexRemovalCorrectness

/-!
# Boundary coordinates for vertical composition

The vertical fold deletes matching ports from the middle outwards. This
module identifies its recursively restored boundary assignment with the
four explicit blocks: outer columns, reversed middle rows, middle columns,
and outer reversed rows.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.OrderedGadget

open Undec.Core.Holant.Encoding.FinRemoval
open Undec.Core.Holant.Encoding.IndexRemoval
open Undec.Core.Holant.Diagram.HalfEdge

universe u

variable {R : Type u} {domainCardinality : ℕ}

/-- Explicit coordinates for a partially glued vertical boundary. -/
def flatVerticalAssignment (outerWidth remaining : ℕ)
    (outer : Fin (outerWidth + outerWidth) → Domain domainCardinality)
    (middle : Fin remaining → Domain domainCardinality)
    (index : Fin (outerWidth + remaining + remaining + outerWidth)) :
    Domain domainCardinality :=
  if hfirst : index.val < outerWidth then
    outer ⟨index.val, by omega⟩
  else if hleft : index.val < outerWidth + remaining then
    middle ⟨outerWidth + remaining - 1 - index.val, by omega⟩
  else if hright : index.val < outerWidth + remaining + remaining then
    middle ⟨index.val - (outerWidth + remaining), by omega⟩
  else
    outer ⟨index.val - (remaining + remaining), by omega⟩

/-- The canonical two-index deletion shifts surviving positions past the
adjacent middle pair by exactly two. -/
private theorem verticalSurvivor_value
    (outerWidth remaining : ℕ)
    (index : Fin (outerWidth + (remaining + 1) +
      (remaining + 1) + outerWidth))
    (hleft : index ≠ verticalLeftIndex outerWidth remaining)
    (hright : index ≠ verticalRightIndex outerWidth remaining) :
    (removeTwoEquivOfDistinct
      (verticalLeftIndex outerWidth remaining)
      (verticalRightIndex outerWidth remaining)
      (verticalLeftIndex_ne_rightIndex outerWidth remaining)
      ⟨index, hleft, hright⟩).val =
        if index.val < outerWidth + remaining then
          index.val else index.val - 2 := by
  rw [removeTwoEquivOfDistinct_val]
  have hp : index.val ≠ outerWidth + remaining := by
    intro heq
    apply hleft
    apply Fin.ext
    exact heq
  have hq : index.val ≠ outerWidth + remaining + 1 := by
    intro heq
    apply hright
    apply Fin.ext
    exact heq
  change compressTwo (outerWidth + remaining)
    (outerWidth + remaining + 1) index.val = _
  unfold compressTwo removedBelow
  split_ifs <;> omega

/-- Deleting one middle pair turns the explicit four-block assignment into
the assignment for one fewer pair, with the first middle value removed. -/
private theorem flatVerticalAssignment_step
    (outerWidth remaining : ℕ)
    (outer : Fin (outerWidth + outerWidth) → Domain domainCardinality)
    (middle : Fin (remaining + 1) → Domain domainCardinality) :
    flatVerticalAssignment outerWidth (remaining + 1) outer middle =
      extendBoundaryAssignment
        (verticalLeftIndex outerWidth remaining)
        (verticalRightIndex outerWidth remaining)
        ((flatVerticalAssignment outerWidth remaining outer
          (middle ∘ Fin.succ) ∘ Fin.cast (by omega)) ∘
          removeTwoEquivOfDistinct
            (verticalLeftIndex outerWidth remaining)
            (verticalRightIndex outerWidth remaining)
            (verticalLeftIndex_ne_rightIndex outerWidth remaining))
        (middle 0) := by
  funext index
  let left := verticalLeftIndex outerWidth remaining
  let right := verticalRightIndex outerWidth remaining
  by_cases hleft : index = left
  · subst index
    simp [left, flatVerticalAssignment,
      verticalLeftIndex, verticalRightIndex]
  by_cases hright : index = right
  · subst index
    have hnotFirst :
        ¬ outerWidth + remaining + 1 < outerWidth := by omega
    have hnotLeft :
        ¬ outerWidth + remaining + 1 <
          outerWidth + (remaining + 1) := by omega
    have hrightBlock :
        outerWidth + remaining + 1 <
          outerWidth + (remaining + 1) + (remaining + 1) := by omega
    simp [right, flatVerticalAssignment,
      verticalLeftIndex, verticalRightIndex,
      hnotFirst, hnotLeft, hrightBlock]
  let survivor : {candidate : Fin (outerWidth + (remaining + 1) +
      (remaining + 1) + outerWidth) //
      candidate ≠ left ∧ candidate ≠ right} :=
    ⟨index, hleft, hright⟩
  change flatVerticalAssignment outerWidth (remaining + 1) outer middle index =
    extendBoundaryAssignment left right
      ((flatVerticalAssignment outerWidth remaining outer
        (middle ∘ Fin.succ) ∘ Fin.cast (by omega)) ∘
        removeTwoEquivOfDistinct left right
          (verticalLeftIndex_ne_rightIndex outerWidth remaining))
      (middle 0) survivor.val
  rw [extendBoundaryAssignment_surviving]
  let smaller := Fin.cast (by omega :
      (outerWidth + (remaining + 1) + (remaining + 1) + outerWidth) - 2 =
        outerWidth + remaining + remaining + outerWidth)
      (removeTwoEquivOfDistinct left right
        (verticalLeftIndex_ne_rightIndex outerWidth remaining) survivor)
  change flatVerticalAssignment outerWidth (remaining + 1) outer middle index =
    flatVerticalAssignment outerWidth remaining outer
      (middle ∘ Fin.succ) smaller
  have hvalue : smaller.val =
      if index.val < outerWidth + remaining then
        index.val else index.val - 2 := by
    simpa only [smaller, Fin.val_cast] using
      verticalSurvivor_value outerWidth remaining index hleft hright
  have hp : index.val ≠ outerWidth + remaining := by
    intro heq
    apply hleft
    apply Fin.ext
    exact heq
  have hq : index.val ≠ outerWidth + remaining + 1 := by
    intro heq
    apply hright
    apply Fin.ext
    exact heq
  by_cases hfirst : index.val < outerWidth
  · have hsmall : smaller.val = index.val := by
      rw [hvalue, ite_eq_left (by omega)]
    simp [flatVerticalAssignment, hfirst, hsmall]
  by_cases hinterface : index.val < outerWidth + remaining
  · have hsmall : smaller.val = index.val := by
      rw [hvalue, ite_eq_left hinterface]
    have hbigFirst : ¬ index.val < outerWidth := by omega
    have hsuccLeft : index.val < outerWidth + (remaining + 1) := by omega
    simp [flatVerticalAssignment, hbigFirst,
      hinterface, hsuccLeft, hsmall]
    apply congrArg middle
    apply Fin.ext
    change outerWidth + remaining - index.val =
      outerWidth + remaining - 1 - index.val + 1
    omega
  by_cases hrightBlock : index.val <
      outerWidth + (remaining + 1) + (remaining + 1)
  · have hsmall : smaller.val = index.val - 2 := by
      rw [hvalue, ite_eq_right hinterface]
    have hsmallFirst : ¬ smaller.val < outerWidth := by omega
    have hsmallLeft : ¬ smaller.val < outerWidth + remaining := by omega
    have hsmallRight : smaller.val < outerWidth + remaining + remaining := by omega
    have hbigFirst : ¬ index.val < outerWidth := by omega
    have hbigLeft : ¬ index.val < outerWidth + (remaining + 1) := by omega
    simp [flatVerticalAssignment, hbigFirst, hbigLeft,
      hsmallFirst, hsmallLeft, hsmallRight, hrightBlock]
    apply congrArg middle
    apply Fin.ext
    change index.val - (outerWidth + (remaining + 1)) =
      smaller.val - (outerWidth + remaining) + 1
    rw [hsmall]
    omega
  · have hsmall : smaller.val = index.val - 2 := by
      rw [hvalue, ite_eq_right hinterface]
    have hsmallFirst : ¬ smaller.val < outerWidth := by omega
    have hsmallLeft : ¬ smaller.val < outerWidth + remaining := by omega
    have hsmallRight : ¬ smaller.val < outerWidth + remaining + remaining := by omega
    have hbigFirst : ¬ index.val < outerWidth := by omega
    have hbigLeft : ¬ index.val < outerWidth + (remaining + 1) := by omega
    simp [flatVerticalAssignment, hbigFirst, hbigLeft,
      hsmallFirst, hsmallLeft, hsmallRight, hrightBlock]
    apply congrArg outer
    apply Fin.ext
    change index.val - ((remaining + 1) + (remaining + 1)) =
      smaller.val - (remaining + remaining)
    rw [hsmall]
    omega

/-- The restored assignment of the vertical fold has exactly the expected
four ordered boundary blocks. -/
theorem expandVerticalAssignment_eq_flat
    (outerWidth remaining : ℕ)
    (gadget : OrderedGadget R domainCardinality
      (outerWidth + remaining + remaining + outerWidth))
    (outer : Fin (outerWidth + outerWidth) → Domain domainCardinality)
    (middle : Fin remaining → Domain domainCardinality) :
    expandVerticalAssignment outerWidth remaining gadget outer middle =
      flatVerticalAssignment outerWidth remaining outer middle := by
  induction remaining with
  | zero =>
      funext index
      by_cases hfirst : index.val < outerWidth
      · simp [expandVerticalAssignment, flatVerticalAssignment, hfirst]
      · simp [expandVerticalAssignment, flatVerticalAssignment, hfirst]
  | succ remaining induction =>
      change
        extendBoundaryAssignment
          (verticalLeftIndex outerWidth remaining)
          (verticalRightIndex outerWidth remaining)
          ((expandVerticalAssignment outerWidth remaining
            (verticalStep outerWidth remaining gadget)
            outer (middle ∘ Fin.succ) ∘ Fin.cast (by omega)) ∘
            removeTwoEquivOfDistinct
              (verticalLeftIndex outerWidth remaining)
              (verticalRightIndex outerWidth remaining)
              (verticalLeftIndex_ne_rightIndex outerWidth remaining))
          (middle 0) = _
      rw [induction (verticalStep outerWidth remaining gadget)
        (middle ∘ Fin.succ)]
      exact (flatVerticalAssignment_step outerWidth remaining outer middle).symm

end Undec.Core.Holant.Diagram.OrderedGadget
