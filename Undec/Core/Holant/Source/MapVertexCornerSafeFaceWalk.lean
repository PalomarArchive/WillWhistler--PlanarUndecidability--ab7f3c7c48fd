module

public import Undec.Core.Holant.Source.MapVertexCornerJoin
public import Undec.Core.Holant.Source.MapFaceCycleIterate
public import Undec.Core.Holant.Source.PermutationSwapSafeWalk

/-!
# Executable face-walk certificates after a vertex join

For an arbitrary vertex-corner join, a displayed old face walk remains
on one new face when every positive visited dart avoids the two
rotation targets swapped by the join.  The certificate is stated on
the executable `faceRotation` table, so concrete gadget paths can be
checked without reasoning directly about permutation powers.
-/

@[expose] public section

namespace Undec.Core.Holant.Source

namespace MapCode

/-- A safe finite face walk survives the face-permutation swap induced
by joining two vertex corners. -/
theorem joinVertexCorners_sameFace_of_safeWalk
    (code : MapCode) (hwell : code.WellFormed)
    (first second start finish : Fin code.dartCount)
    (count : ℕ)
    (hwalk : (code.faceRotation^[count]) start = finish)
    (havoids : ∀ step : ℕ, 0 < step → step ≤ count →
      (code.faceRotation^[step]) start ≠ code.rotation first ∧
        (code.faceRotation^[step]) start ≠ code.rotation second) :
    ((code.joinVertexCorners first second).facePermutation
      (code.joinVertexCorners_wellFormed hwell first second)).SameCycle
        start finish := by
  rw [code.joinVertexCorners_facePermutation hwell first second]
  apply Permutation.sameCycle_swap_mul_of_safeWalk
    (code.facePermutation hwell)
    (code.rotation first) (code.rotation second)
    start finish count
  · rw [code.facePermutation_pow_apply_eq_iterate hwell]
    exact hwalk
  · intro step hpositive hle
    rw [code.facePermutation_pow_apply_eq_iterate hwell]
    exact havoids step hpositive hle

end MapCode

end Undec.Core.Holant.Source
