module

public import Undec.Core.Holant.Source.PermutationNonloopEdgeFace
public import Undec.Core.Holant.Source.PermutationPairedEdgeDeletionComponents

/-!
# Components under one non-loop edge contraction

The successor transposition joins two different vertex cycles without
changing their generated component. Deleting the paired edge darts then
preserves components when the joined vertex has a surviving dart. The
isolated unary-to-unary edge is handled separately.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.PermutationSystem

open Permutation

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Splice the endpoint vertex cycles, then delete the paired darts. -/
def contractNonloopEdge
    (system : PermutationSystem α)
    (first second : α) (hdistinct : first ≠ second) :
    PermutationSystem (PairSurvivor first second) :=
  (system.swapLeft (system.left first) (system.left second)).erasePairedEdge
    first second hdistinct

/-- The successor transposition changes vertex cycles but not the
generated connected components: its endpoints are already joined by
the selected paired edge. -/
theorem componentCount_joinNonloopCycles
    (system : PermutationSystem α)
    (first second : α)
    (hpair : system.right first = second)
    (hseparate : ¬ system.left.SameCycle first second) :
    (system.swapLeft (system.left first) (system.left second)).componentCount =
      system.componentCount := by
  let firstNext := system.left first
  let secondNext := system.left second
  let joined := system.swapLeft firstNext secondNext
  have hfirstCycle : system.left.SameCycle first firstNext := by
    exact (Equiv.Perm.sameCycle_apply_right).mpr
      (Equiv.Perm.SameCycle.refl system.left first)
  have hsecondCycle : system.left.SameCycle second secondNext := by
    exact (Equiv.Perm.sameCycle_apply_right).mpr
      (Equiv.Perm.SameCycle.refl system.left second)
  have hseparateNext :
      ¬ system.left.SameCycle firstNext secondNext := by
    intro hsame
    exact hseparate ((hfirstCycle.trans hsame).trans hsecondCycle.symm)
  have hpaired : system.Connected first second :=
    system.connected_of_right_sameCycle ⟨1, by simpa using hpair⟩
  have hold : system.Connected firstNext secondNext :=
    Relation.EqvGen.trans _ _ _
      (system.connected_of_left_sameCycle hfirstCycle).symm
      (Relation.EqvGen.trans _ _ _ hpaired
        (system.connected_of_left_sameCycle hsecondCycle))
  have hnew : joined.Connected firstNext secondNext :=
    joined.connected_of_left_sameCycle
      (sameCycle_swap_mul_of_not_sameCycle hseparateNext)
  exact system.componentCount_swapLeft_eq_of_connected hold hnew

/-- When at least the first endpoint vertex has another dart, the
contracted survivor system has exactly the old component count. -/
theorem componentCount_contractNonloopEdge_of_firstMoved
    (system : PermutationSystem α)
    (first second : α) (hdistinct : first ≠ second)
    (hpair : system.right first = second)
    (hinvolutive : Function.Involutive system.right)
    (hseparate : ¬ system.left.SameCycle first second)
    (hfirstMoved : system.left first ≠ first) :
    (system.contractNonloopEdge first second hdistinct).componentCount =
      system.componentCount := by
  let firstNext := system.left first
  let secondNext := system.left second
  let joined := system.swapLeft firstNext secondNext
  have hfirstCycle : system.left.SameCycle first firstNext := by
    exact (Equiv.Perm.sameCycle_apply_right).mpr
      (Equiv.Perm.SameCycle.refl system.left first)
  have hsecondCycle : system.left.SameCycle second secondNext := by
    exact (Equiv.Perm.sameCycle_apply_right).mpr
      (Equiv.Perm.SameCycle.refl system.left second)
  have hseparateNext :
      ¬ system.left.SameCycle firstNext secondNext := by
    intro hsame
    exact hseparate ((hfirstCycle.trans hsame).trans hsecondCycle.symm)
  have hfirstNotSecond : firstNext ≠ second := by
    intro heq
    exact hseparate (heq ▸ hfirstCycle)
  let anchor : PairSurvivor first second :=
    ⟨firstNext, hfirstMoved, hfirstNotSecond⟩
  have hjoinedFirst : joined.left.SameCycle first anchor.val := by
    exact sameCycle_swap_mul_of_sameCycle_of_not_sameCycle
      hseparateNext hfirstCycle
  have hjoinedSecondStep : joined.left second = firstNext := by
    simp [joined, firstNext, secondNext, swapLeft,
      Equiv.Perm.mul_apply]
  have hjoinedSecond : joined.left.SameCycle second anchor.val :=
    ⟨1, by simpa [anchor] using hjoinedSecondStep⟩
  have hjoin := system.componentCount_joinNonloopCycles
    first second hpair hseparate
  have hdelete := joined.componentCount_erasePairedEdge
    first second hdistinct hpair hinvolutive anchor
    hjoinedFirst hjoinedSecond
  exact hdelete.trans hjoin

end Undec.Core.Holant.Source.PermutationSystem
