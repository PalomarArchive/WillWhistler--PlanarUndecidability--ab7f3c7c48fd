module

public import Undec.Core.Holant.Source.FiniteRelationRankedEdgeSchedule
public import Undec.Core.Holant.Source.PermutationDistinctEdgeTail
public import Undec.Core.Holant.Source.PermutationPairDeletionNaturality

/-!
# Exact carrier after deleting a finite chosen edge set

The next contraction produces a nested `PairSurvivor` type. This module
identifies it with the original darts outside all edges processed so
far. The construction keeps both signs of every selected edge distinct;
it makes no claim yet about rotation or face permutations.
-/

@[expose] public section

namespace Undec.Core.Holant.Source

open Permutation
open scoped Classical

variable {edge dart : Type*} [DecidableEq edge]

/-- Original darts deleted by a finite processed edge set. -/
def ProcessedEdgeDart
    (start finish : edge → dart) (processed : Finset edge)
    (point : dart) : Prop :=
  ∃ chosen ∈ processed,
    point = start chosen ∨ point = finish chosen

/-- Original darts that survive the processed edges. -/
abbrev RemainingEdgeDart
    (start finish : edge → dart) (processed : Finset edge) :=
  {point : dart // ¬ ProcessedEdgeDart start finish processed point}

/-- Before any edge is processed, every original dart survives. -/
def emptyRemainingEdgeDartEquiv
    (start finish : edge → dart) :
    dart ≃ RemainingEdgeDart start finish ∅ where
  toFun point := ⟨point, by simp [ProcessedEdgeDart]⟩
  invFun point := point.val
  left_inv := by intro point; rfl
  right_inv := by intro point; exact Subtype.ext rfl

theorem processedEdgeDart_insert_iff
    (start finish : edge → dart)
    (processed : Finset edge) (chosen : edge) (point : dart) :
    ProcessedEdgeDart start finish (insert chosen processed) point ↔
      point = start chosen ∨ point = finish chosen ∨
        ProcessedEdgeDart start finish processed point := by
  simp only [ProcessedEdgeDart, Finset.mem_insert]
  constructor
  · rintro ⟨other, hmem, heq⟩
    rcases hmem with rfl | hold
    · rcases heq with hstart | hfinish
      · exact Or.inl hstart
      · exact Or.inr (Or.inl hfinish)
    · exact Or.inr (Or.inr ⟨other, hold, heq⟩)
  · rintro (heq | heq | ⟨other, hold, heq⟩)
    · exact ⟨chosen, Or.inl rfl, Or.inl heq⟩
    · exact ⟨chosen, Or.inl rfl, Or.inr heq⟩
    · exact ⟨other, Or.inr hold, heq⟩

/-- The first dart of an unprocessed edge is still present. -/
def remainingEdgeStart
    (start finish : edge → dart)
    (hinjective : Function.Injective (signedEdgeDart start finish))
    (processed : Finset edge) (chosen : edge)
    (hnew : chosen ∉ processed) :
    RemainingEdgeDart start finish processed := by
  refine ⟨start chosen, ?_⟩
  rintro ⟨other, hold, hpoint⟩
  rcases hpoint with hstart | hfinish
  · have hkey := hinjective (show
        signedEdgeDart start finish (chosen, false) =
          signedEdgeDart start finish (other, false) by
        simpa [signedEdgeDart] using hstart)
    have heq : chosen = other := congrArg Prod.fst hkey
    exact hnew (heq.symm ▸ hold)
  · have hkey := hinjective (show
        signedEdgeDart start finish (chosen, false) =
          signedEdgeDart start finish (other, true) by
        simpa [signedEdgeDart] using hfinish)
    simp at hkey

/-- The second dart of an unprocessed edge is still present. -/
def remainingEdgeFinish
    (start finish : edge → dart)
    (hinjective : Function.Injective (signedEdgeDart start finish))
    (processed : Finset edge) (chosen : edge)
    (hnew : chosen ∉ processed) :
    RemainingEdgeDart start finish processed := by
  refine ⟨finish chosen, ?_⟩
  rintro ⟨other, hold, hpoint⟩
  rcases hpoint with hstart | hfinish
  · have hkey := hinjective (show
        signedEdgeDart start finish (chosen, true) =
          signedEdgeDart start finish (other, false) by
        simpa [signedEdgeDart] using hstart)
    simp at hkey
  · have hkey := hinjective (show
        signedEdgeDart start finish (chosen, true) =
          signedEdgeDart start finish (other, true) by
        simpa [signedEdgeDart] using hfinish)
    have heq : chosen = other := congrArg Prod.fst hkey
    exact hnew (heq.symm ▸ hold)

omit [DecidableEq edge] in
theorem remainingEdgeStart_ne_finish
    (start finish : edge → dart)
    (hinjective : Function.Injective (signedEdgeDart start finish))
    (processed : Finset edge) (chosen : edge)
    (hnew : chosen ∉ processed) :
    remainingEdgeStart start finish hinjective processed chosen hnew ≠
      remainingEdgeFinish start finish hinjective processed chosen hnew := by
  intro h
  have hpoint := congrArg Subtype.val h
  change start chosen = finish chosen at hpoint
  have hkey := hinjective (show
      signedEdgeDart start finish (chosen, false) =
        signedEdgeDart start finish (chosen, true) by
      simpa [signedEdgeDart] using hpoint)
  simp at hkey

/-- One nested pair deletion is precisely a larger deleted-edge set
on the original carrier. -/
noncomputable def pairSurvivorRemainingEquiv
    (start finish : edge → dart)
    (hinjective : Function.Injective (signedEdgeDart start finish))
    (processed : Finset edge) (chosen : edge)
    (hnew : chosen ∉ processed) :
    PairSurvivor
        (remainingEdgeStart start finish hinjective processed chosen hnew)
        (remainingEdgeFinish start finish hinjective processed chosen hnew)
      ≃ RemainingEdgeDart start finish (insert chosen processed) where
  toFun point := by
    refine ⟨point.val.val, ?_⟩
    intro hdeleted
    rcases (processedEdgeDart_insert_iff start finish processed chosen
      point.val.val).mp hdeleted with hfirst | hsecond | hold
    · exact point.prop.1 (Subtype.ext hfirst)
    · exact point.prop.2 (Subtype.ext hsecond)
    · exact point.val.prop hold
  invFun point := by
    have hold : ¬ ProcessedEdgeDart start finish processed point.val := by
      intro h
      exact point.prop ((processedEdgeDart_insert_iff start finish
        processed chosen point.val).mpr (Or.inr (Or.inr h)))
    refine ⟨⟨point.val, hold⟩, ?_, ?_⟩
    · intro h
      exact point.prop ((processedEdgeDart_insert_iff start finish
        processed chosen point.val).mpr (Or.inl
          (congrArg Subtype.val h)))
    · intro h
      exact point.prop ((processedEdgeDart_insert_iff start finish
        processed chosen point.val).mpr (Or.inr (Or.inl
          (congrArg Subtype.val h))))
  left_inv := by
    intro point
    apply Subtype.ext
    apply Subtype.ext
    rfl
  right_inv := by
    intro point
    apply Subtype.ext
    rfl

/-- Transport an arbitrary current carrier to the fixed original-dart
complement, delete the next pair, and flatten the new survivor carrier. -/
noncomputable def pairSurvivorRemainingEquivOfOrigin
    {carrier : Type*}
    (start finish : edge → dart)
    (hinjective : Function.Injective (signedEdgeDart start finish))
    (processed : Finset edge) (chosen : edge)
    (hnew : chosen ∉ processed)
    (origin : carrier ≃ RemainingEdgeDart start finish processed) :
    PairSurvivor
      (origin.symm
        (remainingEdgeStart start finish hinjective processed chosen hnew))
      (origin.symm
        (remainingEdgeFinish start finish hinjective processed chosen hnew))
      ≃ RemainingEdgeDart start finish (insert chosen processed) where
  toFun point := by
    refine ⟨(origin point.val).val, ?_⟩
    intro hdeleted
    rcases (processedEdgeDart_insert_iff start finish processed chosen
      (origin point.val).val).mp hdeleted with hfirst | hsecond | hold
    · have hsame : origin point.val =
          remainingEdgeStart start finish hinjective processed chosen hnew :=
        Subtype.ext hfirst
      exact point.prop.1 (origin.injective
        (hsame.trans (origin.apply_symm_apply _).symm))
    · have hsame : origin point.val =
          remainingEdgeFinish start finish hinjective processed chosen hnew :=
        Subtype.ext hsecond
      exact point.prop.2 (origin.injective
        (hsame.trans (origin.apply_symm_apply _).symm))
    · exact (origin point.val).prop hold
  invFun point := by
    have hold : ¬ ProcessedEdgeDart start finish processed point.val := by
      intro h
      exact point.prop ((processedEdgeDart_insert_iff start finish
        processed chosen point.val).mpr (Or.inr (Or.inr h)))
    let old : RemainingEdgeDart start finish processed := ⟨point.val, hold⟩
    refine ⟨origin.symm old, ?_, ?_⟩
    · intro heq
      have hsame := origin.symm.injective heq
      have hval := congrArg Subtype.val hsame
      exact point.prop ((processedEdgeDart_insert_iff start finish
        processed chosen point.val).mpr (Or.inl hval))
    · intro heq
      have hsame := origin.symm.injective heq
      have hval := congrArg Subtype.val hsame
      exact point.prop ((processedEdgeDart_insert_iff start finish
        processed chosen point.val).mpr (Or.inr (Or.inl hval)))
  left_inv := by
    intro point
    apply Subtype.ext
    change origin.symm ⟨(origin point.val).val, _⟩ = point.val
    have hsame :
        (⟨(origin point.val).val, _⟩ :
          RemainingEdgeDart start finish processed) = origin point.val :=
      Subtype.ext rfl
    rw [hsame, origin.symm_apply_apply]
  right_inv := by
    intro point
    apply Subtype.ext
    change (origin (origin.symm ⟨point.val, _⟩)).val = point.val
    rw [origin.apply_symm_apply]

@[simp]
theorem pairSurvivorRemainingEquivOfOrigin_val
    {carrier : Type*}
    (start finish : edge → dart)
    (hinjective : Function.Injective (signedEdgeDart start finish))
    (processed : Finset edge) (chosen : edge)
    (hnew : chosen ∉ processed)
    (origin : carrier ≃ RemainingEdgeDart start finish processed)
    (point : PairSurvivor
      (origin.symm
        (remainingEdgeStart start finish hinjective processed chosen hnew))
      (origin.symm
        (remainingEdgeFinish start finish hinjective processed chosen hnew))) :
    (pairSurvivorRemainingEquivOfOrigin
      start finish hinjective processed chosen hnew origin point).val =
      (origin point.val).val := by
  rfl

end Undec.Core.Holant.Source
