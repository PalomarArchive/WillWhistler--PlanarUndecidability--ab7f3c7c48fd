module

public import Undec.Core.Holant.Diagram.OrderedGadgetVertical

/-!
# Finite-sum value of nested vertical gluing

Each adjacent pair closure introduces one finite-domain summation variable.
The recursive assignment below restores every deleted pair from a complete
assignment to the internal wires. The fold value is one sum over these
assignments, including width zero and the empty domain.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.OrderedGadget

open Undec.Core.Holant.Encoding.FinRemoval
open Undec.Core.Holant.Diagram.HalfEdge

universe u

variable {R : Type u} {domainCardinality : ℕ}

/-- Restore the interface values deleted by a nested vertical fold, from
the final outer boundary assignment and one value for every joined pair. -/
def expandVerticalAssignment (outerWidth : ℕ) :
    (remaining : ℕ) →
      (gadget : OrderedGadget R domainCardinality
        (outerWidth + remaining + remaining + outerWidth)) →
      (outer : Fin (outerWidth + outerWidth) →
        Domain domainCardinality) →
      (middle : Fin remaining → Domain domainCardinality) →
      Fin (outerWidth + remaining + remaining + outerWidth) →
        Domain domainCardinality
  | 0, _gadget, outer, _middle =>
      outer ∘ Fin.cast (by omega)
  | remaining + 1, gadget, outer, middle =>
      extendBoundaryAssignment
        (verticalLeftIndex outerWidth remaining)
        (verticalRightIndex outerWidth remaining)
        ((expandVerticalAssignment outerWidth remaining
          (verticalStep outerWidth remaining gadget)
          outer (middle ∘ Fin.succ) ∘
          Fin.cast (by omega)) ∘
          removeTwoEquivOfDistinct
            (verticalLeftIndex outerWidth remaining)
            (verticalRightIndex outerWidth remaining)
            (verticalLeftIndex_ne_rightIndex outerWidth remaining))
        (middle 0)

/-- Nested pair closure is one finite sum over assignments to all joined
wires. -/
theorem evaluate_verticalFold_eq_sum [CommSemiring R]
    (outerWidth remaining : ℕ)
    (gadget : OrderedGadget R domainCardinality
      (outerWidth + remaining + remaining + outerWidth))
    (outer : Fin (outerWidth + outerWidth) →
      Domain domainCardinality) :
    (verticalFold outerWidth remaining gadget).evaluate outer =
      ∑ middle : Fin remaining → Domain domainCardinality,
        gadget.evaluate
          (expandVerticalAssignment outerWidth remaining
            gadget outer middle) := by
  induction remaining with
  | zero =>
      simp [verticalFold, expandVerticalAssignment,
        evaluate_castPortCount]
  | succ remaining induction =>
      change
        (verticalFold outerWidth remaining
          (verticalStep outerWidth remaining gadget)).evaluate outer = _
      rw [induction (verticalStep outerWidth remaining gadget)]
      let reindex :
          ((Fin remaining → Domain domainCardinality) ×
            Domain domainCardinality) ≃
              (Fin (remaining + 1) → Domain domainCardinality) :=
        (Equiv.prodComm _ _).trans
          (Fin.consEquiv (fun _ => Domain domainCardinality))
      calc
        (∑ tail : Fin remaining → Domain domainCardinality,
          (verticalStep outerWidth remaining gadget).evaluate
            (expandVerticalAssignment outerWidth remaining
              (verticalStep outerWidth remaining gadget)
              outer tail)) =
          ∑ tail : Fin remaining → Domain domainCardinality,
            ∑ contractedValue : Domain domainCardinality,
              gadget.evaluate
                (expandVerticalAssignment outerWidth (remaining + 1)
                  gadget outer (Fin.cons contractedValue tail)) := by
            apply Finset.sum_congr rfl
            intro tail _
            unfold verticalStep
            rw [evaluate_castPortCount, evaluate_closePair]
            unfold contractBoundaryPair
            apply Finset.sum_congr rfl
            intro contractedValue _
            rfl
        _ = ∑ choice :
              (Fin remaining → Domain domainCardinality) ×
                Domain domainCardinality,
              gadget.evaluate
                (expandVerticalAssignment outerWidth (remaining + 1)
                  gadget outer (Fin.cons choice.2 choice.1)) := by
            rw [Fintype.sum_prod_type]
        _ = ∑ middle : Fin (remaining + 1) →
              Domain domainCardinality,
              gadget.evaluate
                (expandVerticalAssignment outerWidth (remaining + 1)
                  gadget outer middle) := by
            apply Fintype.sum_equiv reindex
            intro choice
            congr 1

/-- The value of a vertically composed gadget is the single finite sum
obtained by restoring all deleted middle pairs in the original
juxtaposition. -/
theorem evaluate_verticalCompose_eq_sum [CommSemiring R]
    {width : ℕ}
    (first second : OrderedGadget R domainCardinality (width + width))
    (outer : Fin (width + width) → Domain domainCardinality) :
    let initial : OrderedGadget R domainCardinality
        (width + width + width + width) :=
      (first.juxtapose second).castPortCount (by omega)
    (first.verticalCompose second).evaluate outer =
      ∑ middle : Fin width → Domain domainCardinality,
        initial.evaluate
          (expandVerticalAssignment width width initial outer middle) := by
  exact evaluate_verticalFold_eq_sum width width
    ((first.juxtapose second).castPortCount (by omega)) outer

end Undec.Core.Holant.Diagram.OrderedGadget
