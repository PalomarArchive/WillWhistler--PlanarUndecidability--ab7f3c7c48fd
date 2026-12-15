module

public import Undec.Core.Holant.Problem.PlanarThreeColouringOneInThreeFrame
public import Mathlib.Data.Fintype.Perm

/-!
# The six global colour frames

If three designated darts always receive distinct colours, every
proper three-colouring has exactly one colour permutation carrying a
normalized `(0,1,2)` frame to those three colours. This is the exact
factor six needed when a planar counting reduction fixes a triangle's
colour names internally.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source

abbrev ProperColours (code : MapCode) :=
  {colour : Fin code.dartCount → Fin 3 //
    ProperThreeColouring code colour}

abbrev NormalizedColours
    (code : MapCode) (anchor : Fin 3 → Fin code.dartCount) :=
  {colour : Fin code.dartCount → Fin 3 //
    ProperThreeColouring code colour ∧
      ∀ index : Fin 3, colour (anchor index) = index}

private noncomputable def colourFrame
    (code : MapCode) (anchor : Fin 3 → Fin code.dartCount)
    (hanchor : ∀ colour, ProperThreeColouring code colour →
      Function.Injective (fun index : Fin 3 => colour (anchor index)))
    (colour : ProperColours code) : Equiv.Perm (Fin 3) :=
  Equiv.ofBijective
    (fun index : Fin 3 => colour.val (anchor index))
    (Finite.injective_iff_bijective.mp
      (hanchor colour.val colour.property))

/-- Exact decomposition of proper colourings into a global colour
permutation and a unique normalized colouring. -/
@[no_expose]
noncomputable def properThreeColouringFrameEquiv
    (code : MapCode) (anchor : Fin 3 → Fin code.dartCount)
    (hanchor : ∀ colour, ProperThreeColouring code colour →
      Function.Injective (fun index : Fin 3 => colour (anchor index))) :
    (Equiv.Perm (Fin 3) × NormalizedColours code anchor) ≃
      ProperColours code where
  toFun pair :=
    ⟨fun dart => pair.1 (pair.2.val dart),
      (properThreeColouring_perm_iff code pair.1 pair.2.val).mpr
        pair.2.property.1⟩
  invFun colour :=
    let frame := colourFrame code anchor hanchor colour
    (frame,
      ⟨fun dart => frame.symm (colour.val dart),
        ⟨(properThreeColouring_perm_iff code frame.symm colour.val).mpr
            colour.property,
          fun index => by
            change frame.symm (frame index) = index
            exact frame.symm_apply_apply index⟩⟩)
  left_inv pair := by
    rcases pair with ⟨frame, normalized⟩
    have hframe :
        colourFrame code anchor hanchor
          ⟨fun dart => frame (normalized.val dart),
            (properThreeColouring_perm_iff code frame normalized.val).mpr
              normalized.property.1⟩ = frame := by
      apply Equiv.ext
      intro index
      change frame (normalized.val (anchor index)) = frame index
      rw [normalized.property.2 index]
    apply Prod.ext
    · exact hframe
    · apply Subtype.ext
      funext dart
      change (colourFrame code anchor hanchor
          ⟨fun dart => frame (normalized.val dart),
            (properThreeColouring_perm_iff code frame normalized.val).mpr
              normalized.property.1⟩).symm
            (frame (normalized.val dart)) = normalized.val dart
      rw [hframe]
      exact frame.symm_apply_apply (normalized.val dart)
  right_inv colour := by
    apply Subtype.ext
    funext dart
    simp [colourFrame]

/-- Every normalized proper colouring accounts for exactly six
ordinary proper colourings when the named anchors are always distinct. -/
theorem properThreeColouring_card_eq_six_mul_normalized
    (code : MapCode) (anchor : Fin 3 → Fin code.dartCount)
    (hanchor : ∀ colour, ProperThreeColouring code colour →
      Function.Injective (fun index : Fin 3 => colour (anchor index))) :
    Fintype.card (ProperColours code) =
      6 * Fintype.card (NormalizedColours code anchor) := by
  calc
    Fintype.card (ProperColours code) =
        Fintype.card
          (Equiv.Perm (Fin 3) × NormalizedColours code anchor) :=
      Fintype.card_congr
        (properThreeColouringFrameEquiv code anchor hanchor).symm
    _ = 6 * Fintype.card (NormalizedColours code anchor) := by
      norm_num [Fintype.card_prod, Fintype.card_perm]

/-- Official planar three-colouring count with the exact global-frame
factor. The anchor injectivity condition is normally supplied by a
properly coloured triangle in the constructed map. -/
theorem planarThreeColouringCount_eq_six_mul_normalized
    (input : PlanarPottsInput)
    (anchor : Fin 3 → Fin input.val.dartCount)
    (hanchor : ∀ colour, ProperThreeColouring input.val colour →
      Function.Injective (fun index : Fin 3 => colour (anchor index))) :
    planarThreeColouringCount input =
      6 * Fintype.card (NormalizedColours input.val anchor) := by
  calc
    planarThreeColouringCount input =
        Fintype.card (ProperColours input.val) := by
      classical
      simp [planarThreeColouringCount, ProperColours,
        Fintype.card_subtype]
    _ = 6 * Fintype.card (NormalizedColours input.val anchor) :=
      properThreeColouring_card_eq_six_mul_normalized
        input.val anchor hanchor

end Undec.Core.Holant.Problem
