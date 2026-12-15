module

public import Undec.Core.Holant.Source.PermutationNonloopEdgeIsolated
public import Undec.Core.Holant.Source.GeneratedComponentEulerSurgery
public import Undec.Core.Holant.Source.GeneratedComponentEulerIsomorphism
public import Undec.Core.Holant.Source.TwoDartVertexSuppression

/-!
# Euler measure under one non-loop edge contraction

The survivor operation contracts a selected edge joining distinct
rotation cycles. The vertex, face, component, and edge counts are
combined here. The isolated unary-to-unary component has its own count
branch under the active-vertex convention.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.PermutationSystem

open Permutation

variable {α : Type*} [DecidableEq α]

/-- The survivor face permutation is direct paired-dart deletion of
the original face permutation when the first endpoint has another
dart. -/
theorem contractNonloopEdge_face_eq_erasePair_of_firstMoved
    (system : PermutationSystem α)
    (first second : α) (hdistinct : first ≠ second)
    (hpair : system.right first = second)
    (hinvolutive : Function.Involutive system.right)
    (hfirstMoved : system.left first ≠ first) :
    (system.contractNonloopEdge first second hdistinct).left *
        (system.contractNonloopEdge first second hdistinct).right =
      erasePair (system.left * system.right)
        first second hdistinct := by
  change
    erasePair
        (Equiv.swap (system.left first) (system.left second) *
          system.left) first second hdistinct *
      erasePair system.right first second hdistinct =
        erasePair (system.left * system.right)
          first second hdistinct
  rw [← Equiv.mul_swap_eq_swap_mul]
  exact erasePair_joined_mul_paired_eq_erasePair_face
    system.left system.right first second hdistinct hpair
    hinvolutive hfirstMoved

variable [Fintype α]

/-- The Euler potential rises by one when contracting a non-loop edge
whose first endpoint has another dart. This is the exact change that
cancels the lost edge in the full Euler measure. -/
theorem contractNonloopEdge_eulerPotential_of_firstMoved
    (system : PermutationSystem α)
    (first second : α) (hdistinct : first ≠ second)
    (hpair : system.right first = second)
    (hinvolutive : Function.Involutive system.right)
    (hseparate : ¬ system.left.SameCycle first second)
    (hfirstMoved : system.left first ≠ first) :
    (system.contractNonloopEdge first second hdistinct).eulerPotential =
      system.eulerPotential + 1 := by
  let contracted := system.contractNonloopEdge first second hdistinct
  have hc := system.componentCount_contractNonloopEdge_of_firstMoved
    first second hdistinct hpair hinvolutive hseparate hfirstMoved
  have hv : orbitCount contracted.left + 1 =
      orbitCount system.left := by
    simpa [contracted, contractNonloopEdge, erasePairedEdge,
      swapLeft, contractNonloopRotation] using
      orbitCount_contractNonloopRotation_add_one system.left
        first second hdistinct hseparate (Or.inl hfirstMoved)
  have hf : orbitCount (contracted.left * contracted.right) =
      orbitCount (system.left * system.right) := by
    rw [system.contractNonloopEdge_face_eq_erasePair_of_firstMoved
      first second hdistinct hpair hinvolutive hfirstMoved]
    exact orbitCount_erasePair_face_of_nonloop system.left system.right
      first second hdistinct hpair hinvolutive hseparate
      (Or.inl hfirstMoved)
  have hvInt : (orbitCount contracted.left : ℤ) + 1 =
      (orbitCount system.left : ℤ) := by exact_mod_cast hv
  have hfInt : (orbitCount (contracted.left * contracted.right) : ℤ) =
      (orbitCount (system.left * system.right) : ℤ) := by
    exact_mod_cast hf
  change (orbitCount (system.contractNonloopEdge first second hdistinct).left : ℤ) + 1 =
      (orbitCount system.left : ℤ) at hvInt
  change (orbitCount
      ((system.contractNonloopEdge first second hdistinct).left *
        (system.contractNonloopEdge first second hdistinct).right) : ℤ) =
      (orbitCount (system.left * system.right) : ℤ) at hfInt
  unfold eulerPotential
  rw [hc]
  omega

/-- With one fewer edge, the component Euler measure is identical
before and after contraction, including disconnected ambient maps. -/
theorem contractNonloopEdge_eulerMeasure_of_firstMoved
    (system : PermutationSystem α)
    (first second : α) (hdistinct : first ≠ second)
    (hpair : system.right first = second)
    (hinvolutive : Function.Involutive system.right)
    (hseparate : ¬ system.left.SameCycle first second)
    (hfirstMoved : system.left first ≠ first)
    (oldEdgeCount newEdgeCount : ℕ)
    (hedge : newEdgeCount + 1 = oldEdgeCount) :
    (system.contractNonloopEdge first second hdistinct).eulerPotential +
        newEdgeCount =
      system.eulerPotential + oldEdgeCount := by
  rw [system.contractNonloopEdge_eulerPotential_of_firstMoved
    first second hdistinct hpair hinvolutive hseparate hfirstMoved]
  have hedgeInt : (newEdgeCount : ℤ) + 1 =
      (oldEdgeCount : ℤ) := by exact_mod_cast hedge
  omega

/-- The two unary vertices and their one paired edge have neutral
Euler potential `-1`. Its missing edge contributes `+1` to the
component Euler measure. -/
theorem isolatedPairSystem_eulerPotential :
    isolatedPairSystem.eulerPotential = -1 := by
  have hseparate :
      ¬ (1 : Equiv.Perm Bool).SameCycle false true := by
    intro hsame
    have heq := sameCycle_eq_of_fixed hsame (by simp)
    cases heq
  have hswap := orbitCount_swap_mul_of_not_sameCycle
    (permutation := (1 : Equiv.Perm Bool)) hseparate
  have hswapCount : orbitCount (Equiv.swap false true) = 1 := by
    simpa [orbitCount_one] using hswap
  unfold eulerPotential
  rw [isolatedPairSystem_componentCount]
  change
    2 * (1 : ℤ) -
      (orbitCount (1 : Equiv.Perm Bool) : ℤ) -
      (orbitCount (Equiv.swap false true) : ℤ) = -1
  rw [orbitCount_one, hswapCount]
  simp

/-- In the isolated unary-to-unary branch, the contracted system also
raises Euler potential by exactly one. The whole old component
disappears; this is not covered by the surviving-anchor theorem. -/
theorem contractNonloopEdge_eulerPotential_of_isolated
    (system : PermutationSystem α)
    (first second : α) (hdistinct : first ≠ second)
    (hpair : system.right first = second)
    (hinvolutive : Function.Involutive system.right)
    (hfirstFixed : system.left first = first)
    (hsecondFixed : system.left second = second) :
    (system.contractNonloopEdge first second hdistinct).eulerPotential =
      system.eulerPotential + 1 := by
  have hiso :=
    (isolatedPairSumIsomorphism system first second hdistinct hpair
      hinvolutive hfirstFixed hsecondFixed).eulerPotential_eq
  rw [eulerPotential_sum, isolatedPairSystem_eulerPotential] at hiso
  omega

/-- The component Euler measure is unchanged when its isolated
unary-to-unary edge is contracted away. -/
theorem contractNonloopEdge_eulerMeasure_of_isolated
    (system : PermutationSystem α)
    (first second : α) (hdistinct : first ≠ second)
    (hpair : system.right first = second)
    (hinvolutive : Function.Involutive system.right)
    (hfirstFixed : system.left first = first)
    (hsecondFixed : system.left second = second)
    (oldEdgeCount newEdgeCount : ℕ)
    (hedge : newEdgeCount + 1 = oldEdgeCount) :
    (system.contractNonloopEdge first second hdistinct).eulerPotential +
        newEdgeCount =
      system.eulerPotential + oldEdgeCount := by
  rw [system.contractNonloopEdge_eulerPotential_of_isolated
    first second hdistinct hpair hinvolutive hfirstFixed hsecondFixed]
  have hedgeInt : (newEdgeCount : ℤ) + 1 =
      (oldEdgeCount : ℤ) := by exact_mod_cast hedge
  omega

/-- The Euler-zero planarity criterion is equivalent before and after
contracting a non-loop edge whose first endpoint has another dart. -/
theorem contractNonloopEdge_planarEuler_iff_of_firstMoved
    (system : PermutationSystem α)
    (first second : α) (hdistinct : first ≠ second)
    (hpair : system.right first = second)
    (hinvolutive : Function.Involutive system.right)
    (hseparate : ¬ system.left.SameCycle first second)
    (hfirstMoved : system.left first ≠ first)
    (oldEdgeCount newEdgeCount : ℕ)
    (hedge : newEdgeCount + 1 = oldEdgeCount) :
    ((system.contractNonloopEdge first second hdistinct).eulerPotential +
        newEdgeCount = 0) ↔
      (system.eulerPotential + oldEdgeCount = 0) := by
  rw [system.contractNonloopEdge_eulerMeasure_of_firstMoved
    first second hdistinct hpair hinvolutive hseparate hfirstMoved
    oldEdgeCount newEdgeCount hedge]

/-- The same Euler-zero equivalence covers the isolated
unary-to-unary component, including an empty survivor carrier. -/
theorem contractNonloopEdge_planarEuler_iff_of_isolated
    (system : PermutationSystem α)
    (first second : α) (hdistinct : first ≠ second)
    (hpair : system.right first = second)
    (hinvolutive : Function.Involutive system.right)
    (hfirstFixed : system.left first = first)
    (hsecondFixed : system.left second = second)
    (oldEdgeCount newEdgeCount : ℕ)
    (hedge : newEdgeCount + 1 = oldEdgeCount) :
    ((system.contractNonloopEdge first second hdistinct).eulerPotential +
        newEdgeCount = 0) ↔
      (system.eulerPotential + oldEdgeCount = 0) := by
  rw [system.contractNonloopEdge_eulerMeasure_of_isolated
    first second hdistinct hpair hinvolutive hfirstFixed hsecondFixed
    oldEdgeCount newEdgeCount hedge]

end Undec.Core.Holant.Source.PermutationSystem
