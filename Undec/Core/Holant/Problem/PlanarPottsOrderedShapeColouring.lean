module

public import Undec.Core.Holant.Problem.PlanarPottsAnchor
public import Undec.Core.Holant.Source.CanonicalRotation

/-!
# Proper three-colourings on ordered shape slots

The canonical map of an ordered shape numbers flags, while substitution
manipulates ordered vertex ports and boundary positions. This module gives
an exact, multiplicity-one change of coordinates between the two colouring
descriptions. In particular it does not identify distinct boundary slots
before checking that their colours agree around the boundary vertex.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open Undec.Core.Holant.Diagram
open scoped Classical

/-- Reindex a colour table on numbered flags by the ordered shape slots. -/
noncomputable def orderedShapeColourEquiv
    (code : ShapeCode) (hwell : code.WellFormed) :
    (Fin code.flagCount → Fin 3) ≃ (FlagSlot code → Fin 3) where
  toFun colour := colour ∘ flagSlotEquiv code hwell
  invFun colour := colour ∘ (flagSlotEquiv code hwell).symm
  left_inv colour := by
    funext flag
    simp
  right_inv colour := by
    funext slot
    simp

/-- Proper colouring stated on ordered ports and boundary positions.
The last condition checks each actual paired edge, including edges incident
to the boundary vertex. -/
def OrderedShapeProperThreeColouring
    (code : ShapeCode) (hwell : code.WellFormed)
    (colour : FlagSlot code → Fin 3) : Prop :=
  (∀ vertex : Fin code.vertexCount,
      ∀ port : Fin (code.arity vertex),
        colour (Sum.inl ⟨vertex,
          (finRotate (code.arity vertex)).symm port⟩) =
          colour (Sum.inl ⟨vertex, port⟩)) ∧
    (∀ boundary : Fin code.boundaryCount,
      colour (Sum.inr
        ((finRotate code.boundaryCount).symm boundary)) =
        colour (Sum.inr boundary)) ∧
    (∀ slot : FlagSlot code,
      colour ((flagSlotEquiv code hwell).symm
        (code.pairing (flagSlotEquiv code hwell slot))) ≠
        colour slot)

/-- The public dart predicate on the canonical closed map is exactly the
ordered-slot predicate. The equivalence carries no colouring multiplier. -/
theorem properThreeColouring_canonicalMap_iff_orderedShape
    (code : ShapeCode) (hwell : code.WellFormed)
    (colour : Fin code.flagCount → Fin 3) :
    ProperThreeColouring (canonicalMap code hwell) colour ↔
      OrderedShapeProperThreeColouring code hwell
        (orderedShapeColourEquiv code hwell colour) := by
  constructor
  · rintro ⟨hrotation, hpairing⟩
    refine ⟨?_, ?_, ?_⟩
    · intro vertex port
      change colour (code.portFlag vertex
          ((finRotate (code.arity vertex)).symm port)) =
        colour (code.portFlag vertex port)
      rw [← canonicalRotation_port code hwell vertex port]
      exact hrotation _
    · intro boundary
      change colour (code.boundaryFlag
          ((finRotate code.boundaryCount).symm boundary)) =
        colour (code.boundaryFlag boundary)
      rw [← canonicalRotation_boundary code hwell boundary]
      exact hrotation _
    · intro slot
      change colour ((flagSlotEquiv code hwell)
          ((flagSlotEquiv code hwell).symm
            (code.pairing (flagSlotEquiv code hwell slot)))) ≠
        colour (flagSlotEquiv code hwell slot)
      simpa [canonicalMap, canonicalEmbeddedShapeCode,
        EmbeddedShapeCode.toMapCode] using
        (hpairing (flagSlotEquiv code hwell slot))
  · rintro ⟨hport, hboundary, hpairing⟩
    constructor
    · intro flag
      obtain ⟨slot, rfl⟩ :=
        (flagSlotEquiv code hwell).surjective flag
      cases slot with
      | inl vp =>
          rcases vp with ⟨vertex, port⟩
          change colour
              (canonicalRotation code hwell
                (code.portFlag vertex port)) =
              colour (code.portFlag vertex port)
          rw [canonicalRotation_port]
          exact hport vertex port
      | inr boundary =>
          change colour
              (canonicalRotation code hwell
                (code.boundaryFlag boundary)) =
              colour (code.boundaryFlag boundary)
          rw [canonicalRotation_boundary]
          exact hboundary boundary
    · intro flag
      have h := hpairing ((flagSlotEquiv code hwell).symm flag)
      have h' : colour (code.pairing flag) ≠ colour flag := by
        change colour ((flagSlotEquiv code hwell)
            ((flagSlotEquiv code hwell).symm
              (code.pairing ((flagSlotEquiv code hwell)
                ((flagSlotEquiv code hwell).symm flag))))) ≠
          colour ((flagSlotEquiv code hwell)
            ((flagSlotEquiv code hwell).symm flag)) at h
        have hident : (flagSlotEquiv code hwell)
            ((flagSlotEquiv code hwell).symm flag) = flag :=
          (flagSlotEquiv code hwell).apply_symm_apply flag
        rw [hident] at h
        simpa using h
      exact h'

/-- Exact cardinality transfer, including the boundary cycle. -/
noncomputable def properThreeColouringOrderedShapeEquiv
    (code : ShapeCode) (hwell : code.WellFormed) :
    {colour : Fin code.flagCount → Fin 3 //
      ProperThreeColouring (canonicalMap code hwell) colour} ≃
    {colour : FlagSlot code → Fin 3 //
      OrderedShapeProperThreeColouring code hwell colour} :=
  Equiv.subtypeEquiv (orderedShapeColourEquiv code hwell)
    (properThreeColouring_canonicalMap_iff_orderedShape code hwell)

theorem card_properThreeColouring_canonicalMap_eq_orderedShape
    (code : ShapeCode) (hwell : code.WellFormed) :
    Nat.card
      {colour : Fin code.flagCount → Fin 3 //
        ProperThreeColouring (canonicalMap code hwell) colour} =
      Nat.card
        {colour : FlagSlot code → Fin 3 //
          OrderedShapeProperThreeColouring code hwell colour} :=
  by
    classical
    exact Nat.card_congr
      (properThreeColouringOrderedShapeEquiv code hwell)

end Undec.Core.Holant.Problem
