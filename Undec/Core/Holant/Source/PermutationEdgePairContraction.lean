module

public import Undec.Core.Holant.Source.Substitution.PermutationSplice

/-!
# Deleting one complete edge-pairing orbit

The two darts of a selected edge are exchanged by the pairing
involution. Deleting both leaves the pairing of every surviving dart
unchanged, and the survivor permutation is again a fixed-point-free
involution. This is the pairing half of finite-map edge contraction;
the vertex rotation and face-orbit surgery are separate.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.Permutation

variable {α : Type*}

/-- The partner of a surviving dart survives deletion of the complete
selected edge. -/
theorem pairedSurvivor_image_ne
    (pairing : Equiv.Perm α)
    (first second : α) (hpair : pairing first = second)
    (hinvolutive : Function.Involutive pairing)
    (survivor : PairSurvivor first second) :
    pairing survivor.val ≠ first ∧
      pairing survivor.val ≠ second := by
  constructor
  · intro heq
    have h := congrArg pairing heq
    rw [hinvolutive survivor.val, hpair] at h
    exact survivor.prop.2 h
  · intro heq
    have h := congrArg pairing heq
    rw [hinvolutive survivor.val] at h
    have hback : pairing second = first := by
      rw [← hpair]
      exact hinvolutive first
    rw [hback] at h
    exact survivor.prop.1 h

/-- Two-point deletion of a full pairing orbit is literal restriction
of the old pairing on every surviving dart. -/
theorem erasePair_paired_apply_val
    [DecidableEq α]
    (pairing : Equiv.Perm α)
    (first second : α) (hdistinct : first ≠ second)
    (hpair : pairing first = second)
    (hinvolutive : Function.Involutive pairing)
    (survivor : PairSurvivor first second) :
    (erasePair pairing first second hdistinct survivor).val =
      pairing survivor.val := by
  obtain ⟨hneFirst, hneSecond⟩ :=
    pairedSurvivor_image_ne pairing first second hpair hinvolutive survivor
  rw [erasePair_apply_of_image_ne pairing first second hdistinct
    survivor hneFirst hneSecond]

/-- Removing one complete edge preserves the involutive pairing law. -/
theorem erasePair_paired_involutive
    [DecidableEq α]
    (pairing : Equiv.Perm α)
    (first second : α) (hdistinct : first ≠ second)
    (hpair : pairing first = second)
    (hinvolutive : Function.Involutive pairing) :
    Function.Involutive
      (erasePair pairing first second hdistinct) := by
  intro survivor
  apply Subtype.ext
  rw [erasePair_paired_apply_val pairing first second hdistinct hpair
      hinvolutive,
    erasePair_paired_apply_val pairing first second hdistinct hpair
      hinvolutive,
    hinvolutive]

/-- Removing one complete edge preserves the absence of fixed darts. -/
theorem erasePair_paired_fixedPointFree
    [DecidableEq α]
    (pairing : Equiv.Perm α)
    (first second : α) (hdistinct : first ≠ second)
    (hpair : pairing first = second)
    (hinvolutive : Function.Involutive pairing)
    (hfixedPointFree : ∀ point, pairing point ≠ point) :
    ∀ survivor : PairSurvivor first second,
      erasePair pairing first second hdistinct survivor ≠ survivor := by
  intro survivor heq
  have hval := congrArg Subtype.val heq
  rw [erasePair_paired_apply_val pairing first second hdistinct hpair
    hinvolutive] at hval
  exact hfixedPointFree survivor.val hval

end Undec.Core.Holant.Source.Permutation
