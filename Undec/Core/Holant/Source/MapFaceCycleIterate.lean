module

public import Undec.Core.Holant.Source.MapPermutations

/-!
# Face-walk certificates for map corners

An explicit positive-length face walk in the executable `faceRotation`
table certifies membership in one face orbit of the proof-side
permutation.  This is useful for checking fixed planar gadget ports by
small table computations.
-/

@[expose] public section

namespace Undec.Core.Holant.Source

namespace MapCode

theorem facePermutation_pow_apply_eq_iterate
    (code : MapCode) (hwell : code.WellFormed)
    (count : ℕ) (dart : Fin code.dartCount) :
    ((code.facePermutation hwell) ^ count) dart =
      (code.faceRotation^[count]) dart := by
  induction count with
  | zero => rfl
  | succ count ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih,
        facePermutation_apply,
        Function.iterate_succ_apply']

/-- Iterating the face permutation as a function agrees with the
executable face-successor table. -/
theorem facePermutation_iterate_apply_eq_faceRotation
    (code : MapCode) (hwell : code.WellFormed)
    (count : ℕ) (dart : Fin code.dartCount) :
    ((code.facePermutation hwell)^[count]) dart =
      (code.faceRotation^[count]) dart := by
  rw [(code.facePermutation hwell).iterate_eq_pow]
  exact code.facePermutation_pow_apply_eq_iterate hwell count dart

/-- A literal finite face walk yields a same-face certificate. -/
theorem sameFace_of_faceRotation_iterate
    (code : MapCode) (hwell : code.WellFormed)
    (count : ℕ) (first second : Fin code.dartCount)
    (hwalk : (code.faceRotation^[count]) first = second) :
    (code.facePermutation hwell).SameCycle first second := by
  refine ⟨(count : ℤ), ?_⟩
  rw [zpow_natCast, code.facePermutation_pow_apply_eq_iterate hwell]
  exact hwalk

end MapCode

end Undec.Core.Holant.Source
