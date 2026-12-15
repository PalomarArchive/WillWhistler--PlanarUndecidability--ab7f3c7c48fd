module

public import Undec.Core.Holant.Source.MapVertexCornerJoin

/-!
# Distinct-vertex joins preserve old graph connectivity

Joining two old vertex cycles merges them. Every old vertex-rotation
orbit stays in one new orbit, and edge pairing is unchanged. Hence an
old graph-component path remains a path in the joined map.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.MapCode

open Undec.Core.Holant.Source.Permutation

theorem componentConnected_joinVertexCorners_of_connected
    (code : MapCode) (hwell : code.WellFormed)
    (first second left right : Fin code.dartCount)
    (hseparateVertex :
      ¬(code.rotationPermutation hwell).SameCycle first second)
    (hconnected :
      (code.componentPermutationSystem hwell).Connected left right) :
    ((code.joinVertexCorners first second).componentPermutationSystem
      (code.joinVertexCorners_wellFormed hwell first second)).Connected
        left right := by
  let system := code.componentPermutationSystem hwell
  let joined := system.swapLeft
    (code.rotation first) (code.rotation second)
  have hfirst : system.left.SameCycle first (code.rotation first) :=
    (Equiv.Perm.sameCycle_apply_right).mpr
      (Equiv.Perm.SameCycle.refl system.left first)
  have hsecond : system.left.SameCycle second (code.rotation second) :=
    (Equiv.Perm.sameCycle_apply_right).mpr
      (Equiv.Perm.SameCycle.refl system.left second)
  have hnextSeparate :
      ¬system.left.SameCycle
        (code.rotation first) (code.rotation second) := by
    intro hsame
    exact hseparateVertex
      (hfirst.trans (hsame.trans hsecond.symm))
  have hstep (source target : Fin code.dartCount)
      (hold : system.Step source target) :
      joined.Connected source target := by
    rcases hold with hrotation | hpairing
    · have hOldCycle : system.left.SameCycle source target :=
        ⟨1, by simpa [OrbitStep] using hrotation⟩
      exact joined.connected_of_left_sameCycle
        (sameCycle_swap_mul_of_sameCycle_of_not_sameCycle
          hnextSeparate hOldCycle)
    · exact Relation.EqvGen.rel _ _ (Or.inr hpairing)
  have hjoined : joined.Connected left right :=
    eqvGen_map_of_rel id hstep hconnected
  rw [code.joinVertexCorners_componentSystem hwell first second]
  exact hjoined

end Undec.Core.Holant.Source.MapCode
