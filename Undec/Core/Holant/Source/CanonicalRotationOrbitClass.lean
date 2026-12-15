module

public import Undec.Core.Holant.Source.CanonicalRotation
public import Undec.Core.Holant.Source.PermutationSigmaOrbit
public import Undec.Core.Holant.Source.PermutationOrbitSum

/-!
# Vertex orbit classes of the canonical shape rotation

The canonical rotation follows each internal port cycle and the one
outer boundary cycle. These classes are exact, including zero-arity
internal vertices and an empty boundary, which simply carry no flags.
-/

@[expose] public section

namespace Undec.Core.Holant.Source

open Undec.Core.Holant.Diagram
open Undec.Core.Holant.Source.Permutation

/-- Two occupied slots belong to the same canonical vertex. All
boundary positions occupy the single collapsed outer vertex. -/
def SameVertexSlot (code : ShapeCode)
    (first second : FlagSlot code) : Prop :=
  match first, second with
  | .inl ⟨firstVertex, _⟩,
      .inl ⟨secondVertex, _⟩ =>
        firstVertex = secondVertex
  | .inr _, .inr _ => True
  | _, _ => False

/-- The cycles of slot predecessor are exactly the occupied internal
port fibres and the one outer boundary fibre. -/
theorem slotPredecessor_sameCycle_iff_sameVertexSlot
    (code : ShapeCode) (first second : FlagSlot code) :
    (slotPredecessor code).SameCycle first second ↔
      SameVertexSlot code first second := by
  cases first with
  | inl first =>
      rcases first with ⟨firstVertex, firstPort⟩
      cases second with
      | inl second =>
          rcases second with ⟨secondVertex, secondPort⟩
          change
            (Equiv.Perm.sumCongr
              (Equiv.Perm.sigmaCongrRight
                (fun vertex =>
                  (finRotate (code.arity vertex)).symm))
              (finRotate code.boundaryCount).symm).SameCycle
              (Sum.inl ⟨firstVertex, firstPort⟩)
              (Sum.inl ⟨secondVertex, secondPort⟩) ↔
              firstVertex = secondVertex
          rw [sameCycle_sumCongr_inl]
          constructor
          · intro h
            exact sigmaCongrRight_fst_eq_of_sameCycle
              (fun vertex =>
                (finRotate (code.arity vertex)).symm)
              _ _ h
          · intro hvertex
            subst secondVertex
            exact sameCycle_sigmaCongrRight_of_sameFiber
              (fun vertex =>
                (finRotate (code.arity vertex)).symm)
              firstVertex firstPort secondPort
              (finRotate_symm_sameCycle firstPort secondPort)
      | inr secondBoundary =>
          change
            (Equiv.Perm.sumCongr
              (Equiv.Perm.sigmaCongrRight
                (fun vertex =>
                  (finRotate (code.arity vertex)).symm))
              (finRotate code.boundaryCount).symm).SameCycle
              (Sum.inl ⟨firstVertex, firstPort⟩)
              (Sum.inr secondBoundary) ↔ False
          exact iff_false_intro
            (not_sameCycle_sumCongr_inl_inr _ _ _ _)
  | inr firstBoundary =>
      cases second with
      | inl second =>
          rcases second with ⟨secondVertex, secondPort⟩
          change
            (Equiv.Perm.sumCongr
              (Equiv.Perm.sigmaCongrRight
                (fun vertex =>
                  (finRotate (code.arity vertex)).symm))
              (finRotate code.boundaryCount).symm).SameCycle
              (Sum.inr firstBoundary)
              (Sum.inl ⟨secondVertex, secondPort⟩) ↔ False
          exact iff_false_intro
            (fun h => not_sameCycle_sumCongr_inl_inr _ _ _ _
              h.symm)
      | inr secondBoundary =>
          change
            (Equiv.Perm.sumCongr
              (Equiv.Perm.sigmaCongrRight
                (fun vertex =>
                  (finRotate (code.arity vertex)).symm))
              (finRotate code.boundaryCount).symm).SameCycle
              (Sum.inr firstBoundary)
              (Sum.inr secondBoundary) ↔ True
          rw [sameCycle_sumCongr_inr]
          exact ⟨fun _ => trivial,
            fun _ => finRotate_symm_sameCycle
              firstBoundary secondBoundary⟩

/-- Transport the exact vertex-orbit classification from ordered slots
to the shape's actual flag carrier. -/
theorem canonicalRotation_sameCycle_iff_sameVertexSlot
    (code : ShapeCode) (hwell : code.WellFormed)
    (first second : Fin code.flagCount) :
    (canonicalRotation code hwell).SameCycle first second ↔
      SameVertexSlot code
        ((flagSlotEquiv code hwell).symm first)
        ((flagSlotEquiv code hwell).symm second) := by
  let slots := flagSlotEquiv code hwell
  have hintertwines :
      ∀ slot,
        slots ((slotPredecessor code) slot) =
          (canonicalRotation code hwell) (slots slot) := by
    intro slot
    simp [slots, canonicalRotation]
  have hcongr := sameCycle_congr slots hintertwines
    (slots.symm first) (slots.symm second)
  calc
    (canonicalRotation code hwell).SameCycle first second ↔
        (slotPredecessor code).SameCycle
          (slots.symm first) (slots.symm second) := by
      simpa only [slots.apply_symm_apply] using hcongr.symm
    _ ↔ SameVertexSlot code
        (slots.symm first) (slots.symm second) :=
      slotPredecessor_sameCycle_iff_sameVertexSlot code _ _

end Undec.Core.Holant.Source
