module

public import Undec.Core.Holant.Source.MapPermutations

/-!
# Indexed boundary pairing for radial tiles

For every source dart `d` and every boundary type `i : Fin k`,
the left port of `d` is identified with the right port of the next
dart in the source vertex rotation. This is the part of Vertigan's
radial gluing that is independent of the internal tile geometry.
The separate `Bool` coordinate records the left/right choice for
each source dart and boundary type.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source

abbrev RadialIndexedPort (code : MapCode) (k : ℕ) :=
  (Fin code.dartCount × Fin k) × Bool

/-- Pair a left port with the right port after vertex rotation,
and a right port with the corresponding predecessor's left port. -/
noncomputable def radialIndexedPortMate
    (code : MapCode) (hwell : code.WellFormed) (k : ℕ) :
    RadialIndexedPort code k → RadialIndexedPort code k
  | ((d, i), false) => ((code.rotationPermutation hwell d, i), true)
  | ((d, i), true) => (((code.rotationPermutation hwell).symm d, i), false)

@[simp] theorem radialIndexedPortMate_left
    (code : MapCode) (hwell : code.WellFormed) (k : ℕ)
    (d : Fin code.dartCount) (i : Fin k) :
    radialIndexedPortMate code hwell k ((d, i), false) =
      ((code.rotation d, i), true) := by
  simp [radialIndexedPortMate]

@[simp] theorem radialIndexedPortMate_right
    (code : MapCode) (hwell : code.WellFormed) (k : ℕ)
    (d : Fin code.dartCount) (i : Fin k) :
    radialIndexedPortMate code hwell k
      ((code.rotation d, i), true) = ((d, i), false) := by
  change (((code.rotationPermutation hwell).symm (code.rotation d), i), false) =
    ((d, i), false)
  have h : (code.rotationPermutation hwell).symm (code.rotation d) = d := by
    simpa only [code.rotationPermutation_apply] using
      (code.rotationPermutation hwell).symm_apply_apply d
  exact congrArg (fun x => ((x, i), false)) h

theorem radialIndexedPortMate_involutive
    (code : MapCode) (hwell : code.WellFormed) (k : ℕ) :
    Function.Involutive (radialIndexedPortMate code hwell k) := by
  rintro ⟨⟨d, i⟩, side⟩
  cases side
  · change (((code.rotationPermutation hwell).symm
        ((code.rotationPermutation hwell) d), i), false) =
        ((d, i), false)
    exact congrArg (fun x => ((x, i), false))
      ((code.rotationPermutation hwell).symm_apply_apply d)
  · change (((code.rotationPermutation hwell)
        ((code.rotationPermutation hwell).symm d), i), true) =
        ((d, i), true)
    exact congrArg (fun x => ((x, i), true))
      ((code.rotationPermutation hwell).apply_symm_apply d)

/-- This is a perfect matching of all typed ports. -/
noncomputable def radialIndexedPortPairing
    (code : MapCode) (hwell : code.WellFormed) (k : ℕ) :
    Equiv.Perm (RadialIndexedPort code k) where
  toFun := radialIndexedPortMate code hwell k
  invFun := radialIndexedPortMate code hwell k
  left_inv := radialIndexedPortMate_involutive code hwell k
  right_inv := radialIndexedPortMate_involutive code hwell k

theorem radialIndexedPortMate_ne
    (code : MapCode) (hwell : code.WellFormed) (k : ℕ)
    (port : RadialIndexedPort code k) :
    radialIndexedPortMate code hwell k port ≠ port := by
  rcases port with ⟨⟨d, i⟩, side⟩
  cases side <;> simp [radialIndexedPortMate]

theorem radialIndexedPortMate_preserves_type
    (code : MapCode) (hwell : code.WellFormed) (k : ℕ)
    (port : RadialIndexedPort code k) :
    (radialIndexedPortMate code hwell k port).1.2 = port.1.2 := by
  rcases port with ⟨⟨d, i⟩, side⟩
  cases side <;> rfl

end Undec.Core.Holant.Problem
