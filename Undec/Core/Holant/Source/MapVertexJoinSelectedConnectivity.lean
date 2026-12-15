module

public import Undec.Core.Holant.Source.MapVertexJoinConnectivity
public import Undec.Core.Holant.Source.PermutationSwapOrbit

/-!
# The two selected vertices connect after a distinct-vertex join

This is the local bridge between the old components. It applies even
when the whole map has other disconnected components.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.MapCode

open Undec.Core.Holant.Source.Permutation

theorem componentConnected_selected_after_join
    (code : MapCode) (hwell : code.WellFormed)
    (first second : Fin code.dartCount)
    (hseparate :
      ¬(code.rotationPermutation hwell).SameCycle first second) :
    ((code.joinVertexCorners first second).componentPermutationSystem
      (code.joinVertexCorners_wellFormed hwell first second)).Connected
        (code.rotation first) (code.rotation second) := by
  let rotation := code.rotationPermutation hwell
  have hfirst : rotation.SameCycle first (code.rotation first) :=
    (Equiv.Perm.sameCycle_apply_right).mpr
      (Equiv.Perm.SameCycle.refl rotation first)
  have hsecond : rotation.SameCycle second (code.rotation second) :=
    (Equiv.Perm.sameCycle_apply_right).mpr
      (Equiv.Perm.SameCycle.refl rotation second)
  have htargets :
      ¬rotation.SameCycle (code.rotation first) (code.rotation second) := by
    intro hsame
    exact hseparate (hfirst.trans (hsame.trans hsecond.symm))
  rw [code.joinVertexCorners_componentSystem hwell first second]
  exact (code.componentPermutationSystem hwell |>.swapLeft
      (code.rotation first) (code.rotation second))
    |>.connected_of_left_sameCycle
      (sameCycle_swap_mul_of_not_sameCycle htargets)

end Undec.Core.Holant.Source.MapCode
