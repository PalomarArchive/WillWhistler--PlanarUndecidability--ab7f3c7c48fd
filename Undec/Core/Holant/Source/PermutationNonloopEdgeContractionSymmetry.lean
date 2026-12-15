module

public import Undec.Core.Holant.Source.PermutationPairDeletionOrder

/-!
# Orientation independence of non-loop edge contraction

Contracting a paired edge has the same survivor map whichever of its
two darts is listed first. This identifies the remaining unary-to-
nonunary orientation with the checked nonunary-first Euler theorem.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.PermutationSystem

open Permutation

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Reversing the order of the selected edge darts merely reverses
the two proof fields in the survivor subtype. -/
def contractNonloopEdge_flip_isomorphism
    (system : PermutationSystem α)
    (first second : α) (hdistinct : first ≠ second) :
    Isomorphism
      (system.contractNonloopEdge first second hdistinct)
      (system.contractNonloopEdge second first hdistinct.symm) where
  pointEquiv := pairSurvivorFlip first second
  left_commutes := by
    intro point
    change pairSurvivorFlip first second
        (erasePair
          (Equiv.swap (system.left first) (system.left second) *
            system.left) first second hdistinct point) =
      erasePair
        (Equiv.swap (system.left second) (system.left first) *
          system.left) second first hdistinct.symm
        (pairSurvivorFlip first second point)
    rw [Equiv.swap_comm (system.left second) (system.left first)]
    exact pairSurvivorFlip_intertwines_erasePair
      _ first second hdistinct point
  right_commutes := by
    intro point
    exact pairSurvivorFlip_intertwines_erasePair
      system.right first second hdistinct point

/-- The contracted Euler potential is independent of the chosen
orientation of the paired edge. -/
theorem contractNonloopEdge_eulerPotential_flip
    (system : PermutationSystem α)
    (first second : α) (hdistinct : first ≠ second) :
    (system.contractNonloopEdge first second hdistinct).eulerPotential =
      (system.contractNonloopEdge second first hdistinct.symm).eulerPotential :=
  (system.contractNonloopEdge_flip_isomorphism
    first second hdistinct).eulerPotential_eq

/-- Contracting a non-loop edge whose second endpoint has another
dart also raises Euler potential by exactly one. -/
theorem contractNonloopEdge_eulerPotential_of_secondMoved
    (system : PermutationSystem α)
    (first second : α) (hdistinct : first ≠ second)
    (hpair : system.right first = second)
    (hinvolutive : Function.Involutive system.right)
    (hseparate : ¬ system.left.SameCycle first second)
    (hsecondMoved : system.left second ≠ second) :
    (system.contractNonloopEdge first second hdistinct).eulerPotential =
      system.eulerPotential + 1 := by
  have hback : system.right second = first := by
    rw [← hpair]
    exact hinvolutive first
  have hseparate' : ¬ system.left.SameCycle second first :=
    fun h => hseparate h.symm
  rw [system.contractNonloopEdge_eulerPotential_flip
    first second hdistinct]
  exact system.contractNonloopEdge_eulerPotential_of_firstMoved
    second first hdistinct.symm hback hinvolutive hseparate'
    hsecondMoved

/-- Every non-loop paired-edge contraction has the exact same full
Euler measure before and after, including unary-to-unary deletion. -/
theorem contractNonloopEdge_eulerMeasure
    (system : PermutationSystem α)
    (first second : α) (hdistinct : first ≠ second)
    (hpair : system.right first = second)
    (hinvolutive : Function.Involutive system.right)
    (hseparate : ¬ system.left.SameCycle first second)
    (oldEdgeCount newEdgeCount : ℕ)
    (hedge : newEdgeCount + 1 = oldEdgeCount) :
    (system.contractNonloopEdge first second hdistinct).eulerPotential +
        newEdgeCount =
      system.eulerPotential + oldEdgeCount := by
  by_cases hfirst : system.left first = first
  · by_cases hsecond : system.left second = second
    · exact system.contractNonloopEdge_eulerMeasure_of_isolated
        first second hdistinct hpair hinvolutive hfirst hsecond
        oldEdgeCount newEdgeCount hedge
    · rw [system.contractNonloopEdge_eulerPotential_of_secondMoved
        first second hdistinct hpair hinvolutive hseparate hsecond]
      have hedgeInt : (newEdgeCount : ℤ) + 1 =
          (oldEdgeCount : ℤ) := by exact_mod_cast hedge
      omega
  · exact system.contractNonloopEdge_eulerMeasure_of_firstMoved
      first second hdistinct hpair hinvolutive hseparate hfirst
      oldEdgeCount newEdgeCount hedge

/-- The Euler-zero planarity condition is equivalent under arbitrary
non-loop edge contraction, even if the contracted component vanishes. -/
theorem contractNonloopEdge_planarEuler_iff
    (system : PermutationSystem α)
    (first second : α) (hdistinct : first ≠ second)
    (hpair : system.right first = second)
    (hinvolutive : Function.Involutive system.right)
    (hseparate : ¬ system.left.SameCycle first second)
    (oldEdgeCount newEdgeCount : ℕ)
    (hedge : newEdgeCount + 1 = oldEdgeCount) :
    ((system.contractNonloopEdge first second hdistinct).eulerPotential +
        newEdgeCount = 0) ↔
      (system.eulerPotential + oldEdgeCount = 0) := by
  rw [system.contractNonloopEdge_eulerMeasure
    first second hdistinct hpair hinvolutive hseparate
    oldEdgeCount newEdgeCount hedge]

end Undec.Core.Holant.Source.PermutationSystem
