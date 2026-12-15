module

public import Undec.Core.Holant.Diagram.OrderedGadgetMiddleFold
public import Undec.Core.Holant.Diagram.OrderedGadgetVerticalSum

/-!
# Finite-sum value of an asymmetric middle fold

Every adjacent pair closure introduces one finite-domain summation
variable. Restoring those pairs recursively gives an exact finite-sum
formula for the entire fold, with unequal left and right outer widths.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.OrderedGadget

open Undec.Core.Holant.Encoding.FinRemoval
open Undec.Core.Holant.Diagram.HalfEdge

universe u

variable {R : Type u} {d : ℕ}

/-- Restore the deleted middle pairs from the final outer assignment and
one value for every joined pair. -/
def expandMiddleAssignment (left right : ℕ) :
    (remaining : ℕ) →
      (gadget : OrderedGadget R d
        (left + remaining + remaining + right)) →
      (outer : Fin (left + right) → Domain d) →
      (middle : Fin remaining → Domain d) →
      Fin (left + remaining + remaining + right) → Domain d
  | 0, _gadget, outer, _middle =>
      outer ∘ Fin.cast (by omega)
  | remaining + 1, gadget, outer, middle =>
      extendBoundaryAssignment
        (middleLeftIndex left right remaining)
        (middleRightIndex left right remaining)
        ((expandMiddleAssignment left right remaining
          (middleStep left right remaining gadget)
          outer (middle ∘ Fin.succ) ∘
          Fin.cast (by omega)) ∘
          removeTwoEquivOfDistinct
            (middleLeftIndex left right remaining)
            (middleRightIndex left right remaining)
            (middleLeftIndex_ne_rightIndex left right remaining))
        (middle 0)

/-- Nested middle-pair closure is one sum over assignments to all joined
wires, including zero wires and an empty finite domain. -/
theorem evaluate_middleFold_eq_sum [CommSemiring R]
    (left right remaining : ℕ)
    (gadget : OrderedGadget R d
      (left + remaining + remaining + right))
    (outer : Fin (left + right) → Domain d) :
    (middleFold left right remaining gadget).evaluate outer =
      ∑ middle : Fin remaining → Domain d,
        gadget.evaluate
          (expandMiddleAssignment left right remaining
            gadget outer middle) := by
  induction remaining with
  | zero =>
      simp [middleFold, expandMiddleAssignment,
        evaluate_castPortCount]
  | succ remaining induction =>
      change
        (middleFold left right remaining
          (middleStep left right remaining gadget)).evaluate outer = _
      rw [induction (middleStep left right remaining gadget)]
      let reindex :
          ((Fin remaining → Domain d) × Domain d) ≃
            (Fin (remaining + 1) → Domain d) :=
        (Equiv.prodComm _ _).trans
          (Fin.consEquiv (fun _ => Domain d))
      calc
        (∑ tail : Fin remaining → Domain d,
          (middleStep left right remaining gadget).evaluate
            (expandMiddleAssignment left right remaining
              (middleStep left right remaining gadget)
              outer tail)) =
          ∑ tail : Fin remaining → Domain d,
            ∑ contractedValue : Domain d,
              gadget.evaluate
                (expandMiddleAssignment left right (remaining + 1)
                  gadget outer (Fin.cons contractedValue tail)) := by
            apply Finset.sum_congr rfl
            intro tail _
            unfold middleStep
            rw [evaluate_castPortCount, evaluate_closePair]
            unfold contractBoundaryPair
            apply Finset.sum_congr rfl
            intro contractedValue _
            rfl
        _ = ∑ choice :
              (Fin remaining → Domain d) × Domain d,
              gadget.evaluate
                (expandMiddleAssignment left right (remaining + 1)
                  gadget outer (Fin.cons choice.2 choice.1)) := by
            rw [Fintype.sum_prod_type]
        _ = ∑ middle : Fin (remaining + 1) → Domain d,
              gadget.evaluate
                (expandMiddleAssignment left right (remaining + 1)
                  gadget outer middle) := by
            apply Fintype.sum_equiv reindex
            intro choice
            congr 1

end Undec.Core.Holant.Diagram.OrderedGadget
