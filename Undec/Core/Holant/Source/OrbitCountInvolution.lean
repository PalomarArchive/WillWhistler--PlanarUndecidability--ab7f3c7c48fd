module

public import Undec.Core.Holant.Source.OrbitCountBridge

/-!
# Orbit minima for involutions

For an involutive finite permutation, each orbit contains one or two points.
The executable orbit-minimum table therefore only needs to compare a point
with its image. This lemma supports exact face counts for paired diagrams.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.MapCode

/-- The finite-table orbit-minimum test for an involution compares the two
possible members of the orbit. -/
theorem isOrbitMin_iff_le_of_involutive
    {count : ℕ} (permutation : Fin count → Fin count)
    (hinvolutive : Function.Involutive permutation)
    (dart : Fin count) :
    isOrbitMin permutation dart = true ↔
      dart.val ≤ (permutation dart).val := by
  rw [isOrbitMin_iff]
  have hpositive : 1 ≤ count := by
    have hbound := dart.isLt
    omega
  have hiterate (iterate : ℕ) :
      (permutation^[iterate]) dart = dart ∨
        (permutation^[iterate]) dart = permutation dart := by
    induction iterate with
    | zero => exact Or.inl rfl
    | succ iterate ih =>
        rw [Function.iterate_succ_apply']
        rcases ih with hfirst | hsecond
        · exact Or.inr (by rw [hfirst])
        · exact Or.inl (by rw [hsecond, hinvolutive])
  constructor
  · intro hminimum
    simpa using hminimum 1 (by omega) hpositive
  · intro hminimum iterate _hpositive _hbound
    rcases hiterate iterate with hfirst | hsecond
    · simp [hfirst]
    · simpa [hsecond] using hminimum

end Undec.Core.Holant.Source.MapCode
