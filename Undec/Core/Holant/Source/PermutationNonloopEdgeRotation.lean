module

public import Undec.Core.Holant.Source.PermutationEdgePairContraction
public import Undec.Core.Holant.Source.PermutationSwapOrbit

/-!
# Vertex rotation for contracting a non-loop edge

Swapping the successors of two darts in distinct vertex cycles merges
those cycles. Deleting the two edge darts then bypasses them in the
merged cycle. This file records the concrete survivor rotation and its
cycle count; face and component counts are separate obligations.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.Permutation

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The survivor rotation after joining the endpoint cycles of one
non-loop edge and removing its two darts. -/
def contractNonloopRotation
    (rotation : Equiv.Perm α)
    (first second : α) (hdistinct : first ≠ second) :
    Equiv.Perm (PairSurvivor first second) :=
  erasePair
    (Equiv.swap (rotation first) (rotation second) * rotation)
    first second hdistinct

/-- Deleting two moved points successively does not remove a complete
permutation orbit. -/
theorem orbitCount_erasePair_of_both_moved
    (permutation : Equiv.Perm α)
    (first second : α) (hdistinct : first ≠ second)
    (hfirst : permutation first ≠ first)
    (hsecond :
      erasePoint permutation first
          (secondAfterFirst hdistinct) ≠
        secondAfterFirst hdistinct) :
    orbitCount (erasePair permutation first second hdistinct) =
      orbitCount permutation := by
  rw [orbitCount_erasePair_eq_nested]
  change orbitCount
      (erasePoint (erasePoint permutation first)
        (secondAfterFirst hdistinct)) = _
  rw [orbitCount_erasePoint_of_moved _ _ hsecond,
    orbitCount_erasePoint_of_moved _ _ hfirst]

/-- A transposition of successor darts in distinct vertex cycles
decreases the vertex-cycle count by one before dart deletion. -/
theorem orbitCount_joinNonloopCycles
    (rotation : Equiv.Perm α)
    (first second : α)
    (hseparate : ¬ rotation.SameCycle first second) :
    orbitCount
        (Equiv.swap (rotation first) (rotation second) * rotation) + 1 =
      orbitCount rotation := by
  have hfirst : rotation.SameCycle first (rotation first) := by
    exact (Equiv.Perm.sameCycle_apply_right).mpr
      (Equiv.Perm.SameCycle.refl rotation first)
  have hsecond : rotation.SameCycle second (rotation second) := by
    exact (Equiv.Perm.sameCycle_apply_right).mpr
      (Equiv.Perm.SameCycle.refl rotation second)
  have hsuccessors :
      ¬ rotation.SameCycle (rotation first) (rotation second) := by
    intro hsame
    exact hseparate ((hfirst.trans hsame).trans hsecond.symm)
  exact orbitCount_swap_mul_of_not_sameCycle hsuccessors

/-- If the merged endpoint cycles contain a surviving dart, the
two-dart deletion removes no vertex orbit. The only excluded case is
an isolated edge joining two unary vertices; then the entire component
disappears under the active-vertex Euler convention. -/
theorem orbitCount_contractNonloopRotation_add_one
    (rotation : Equiv.Perm α)
    (first second : α) (hdistinct : first ≠ second)
    (hseparate : ¬ rotation.SameCycle first second)
    (hnonempty :
      rotation first ≠ first ∨ rotation second ≠ second) :
    orbitCount
        (contractNonloopRotation rotation first second hdistinct) + 1 =
      orbitCount rotation := by
  let joined :=
    Equiv.swap (rotation first) (rotation second) * rotation
  have hsuccessors : rotation first ≠ rotation second :=
    fun heq => hdistinct (rotation.injective heq)
  have hfirstCycle : rotation.SameCycle first (rotation first) := by
    exact (Equiv.Perm.sameCycle_apply_right).mpr
      (Equiv.Perm.SameCycle.refl rotation first)
  have hsecondCycle : rotation.SameCycle second (rotation second) := by
    exact (Equiv.Perm.sameCycle_apply_right).mpr
      (Equiv.Perm.SameCycle.refl rotation second)
  have hfirstNotSecond : rotation first ≠ second := by
    intro heq
    exact hseparate (heq ▸ hfirstCycle)
  have hsecondNotFirst : rotation second ≠ first := by
    intro heq
    exact hseparate ((heq ▸ hsecondCycle).symm)
  have hjoinedFirst : joined first = rotation second := by
    simp [joined, Equiv.Perm.mul_apply]
  have hjoinedSecond : joined second = rotation first := by
    simp [joined, Equiv.Perm.mul_apply]
  have hfirstMoved : joined first ≠ first := by
    rw [hjoinedFirst]
    exact hsecondNotFirst
  have hsecondMoved :
      erasePoint joined first
          (secondAfterFirst hdistinct) ≠
        secondAfterFirst hdistinct := by
    intro hfixed
    have hval := congrArg Subtype.val hfixed
    rw [erasePoint_apply_val] at hval
    change (if joined second = first then joined first else joined second) =
      second at hval
    rw [hjoinedSecond, hjoinedFirst] at hval
    by_cases hfirstFixed : rotation first = first
    · simp [hfirstFixed] at hval
      rcases hnonempty with h | h
      · exact h hfirstFixed
      · exact h hval
    · simp [hfirstFixed] at hval
      exact hfirstNotSecond hval
  have hdelete := orbitCount_erasePair_of_both_moved
    joined first second hdistinct hfirstMoved hsecondMoved
  change orbitCount
      (erasePair joined first second hdistinct) + 1 =
    orbitCount rotation
  rw [hdelete]
  exact orbitCount_joinNonloopCycles rotation first second hseparate

end Undec.Core.Holant.Source.Permutation
