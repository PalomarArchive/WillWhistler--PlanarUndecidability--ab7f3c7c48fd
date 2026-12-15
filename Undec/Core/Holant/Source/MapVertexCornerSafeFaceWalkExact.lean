module

public import Undec.Core.Holant.Source.MapVertexCornerSafeFaceWalk

/-!
# Exact face walks after a safe vertex-corner join

The existing safe-walk theorem certifies that two endpoints share a
face. For ordered port attachments, we also need equality of every
visited dart along the old and new walks.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.MapCode

theorem joinVertexCorners_faceRotation_iterate_eq_of_safeWalk
    (code : MapCode) (hwell : code.WellFormed)
    (first second start : Fin code.dartCount)
    (count : ℕ)
    (havoids : ∀ step : ℕ, 0 < step → step ≤ count →
      (code.faceRotation^[step]) start ≠ code.rotation first ∧
        (code.faceRotation^[step]) start ≠ code.rotation second) :
    (((code.joinVertexCorners first second).faceRotation)^[count]) start =
      (code.faceRotation^[count]) start := by
  let joined := code.joinVertexCorners first second
  have hpow := Permutation.swap_mul_pow_apply_eq_of_avoids
    (code.facePermutation hwell)
    (code.rotation first) (code.rotation second) start count
    (by
      intro step hpositive hle
      rw [code.facePermutation_pow_apply_eq_iterate hwell]
      exact havoids step hpositive hle)
  have hleft : (joined.faceRotation^[count]) start =
      ((joined.facePermutation
        (code.joinVertexCorners_wellFormed hwell first second)) ^ count) start :=
    (joined.facePermutation_pow_apply_eq_iterate
      (code.joinVertexCorners_wellFormed hwell first second) count start).symm
  have hjoinedPow :
      ((joined.facePermutation
        (code.joinVertexCorners_wellFormed hwell first second)) ^ count) start =
      ((Equiv.swap (code.rotation first) (code.rotation second) *
        code.facePermutation hwell) ^ count) start := by
    rw [code.joinVertexCorners_facePermutation hwell first second]
    rfl
  have hright : ((code.facePermutation hwell) ^ count) start =
      (code.faceRotation^[count]) start :=
    code.facePermutation_pow_apply_eq_iterate hwell count start
  exact hleft.trans (hjoinedPow.trans (hpow.trans hright))

end Undec.Core.Holant.Source.MapCode
