module

public import Undec.Core.Holant.Bridge.ChallengePaletteCorolla
public import Undec.Core.Holant.Statement.CoefficientChange

/-!
# Palette membership under change of coefficients

Interpreting a fixed presented palette in an extension field changes its
entries but not its side tags, indices, or arities. Thus the exact same
encoded gadgets are source-supported on both sides of the field map.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Diagram

private theorem sideLabelValid_map_iff
    {K L : Type} [CommSemiring K] [CommSemiring L]
    {d : ℕ} (f : K →+* L)
    (side : List (Statement.Signature K d))
    (arity index : ℕ) :
    (∃ selected : Fin (side.map (Statement.Signature.map f)).length,
        selected.val = index ∧
          ((side.map (Statement.Signature.map f)).get selected).arity = arity) ↔
      (∃ selected : Fin side.length,
        selected.val = index ∧ (side.get selected).arity = arity) := by
  constructor
  · rintro ⟨selected, hindex, harity⟩
    let source : Fin side.length :=
      ⟨selected.val, by simpa using selected.isLt⟩
    refine ⟨source, hindex, ?_⟩
    simpa [source, Statement.Signature.map, List.get_eq_getElem,
      List.getElem_map] using harity
  · rintro ⟨selected, hindex, harity⟩
    let target : Fin (side.map (Statement.Signature.map f)).length :=
      ⟨selected.val, by simpa using selected.isLt⟩
    refine ⟨target, hindex, ?_⟩
    simpa [target, Statement.Signature.map, List.get_eq_getElem,
      List.getElem_map] using harity

theorem paletteLabelValid_map_iff
    {K L : Type} [CommSemiring K] [CommSemiring L]
    {d : ℕ} (f : K →+* L)
    (palette : Palette K d) (arity : ℕ) (label : Bool × ℕ) :
    PaletteLabelValid (palette.map f) arity label ↔
      PaletteLabelValid palette arity label := by
  rcases label with ⟨side, index⟩
  cases side with
  | false =>
      simpa [PaletteLabelValid, paletteSide, Palette.map] using
        sideLabelValid_map_iff f palette.left arity index
  | true =>
      simpa [PaletteLabelValid, paletteSide, Palette.map] using
        sideLabelValid_map_iff f palette.right arity index

theorem paletteSupported_map_iff
    {K L : Type} [CommSemiring K] [CommSemiring L]
    {d : ℕ} (f : K →+* L)
    (palette : Palette K d)
    (code : LabelledCode (fun _ => Bool × ℕ)) :
    PaletteSupported (palette.map f) code ↔
      PaletteSupported palette code := by
  constructor
  · intro h vertex
    exact (paletteLabelValid_map_iff f palette
      (code.shape.arity vertex) (code.signatureCode vertex)).mp
        (h vertex)
  · intro h vertex
    exact (paletteLabelValid_map_iff f palette
      (code.shape.arity vertex) (code.signatureCode vertex)).mpr
        (h vertex)

/-- Every supported presented-field gadget is supported by its semantic
`ℚ̄` palette, using the same side and index labels. -/
theorem paletteSupported_denotation_iff
    {d : ℕ} (P : Presentation d)
    (code : LabelledCode (fun _ => Bool × ℕ)) :
    PaletteSupported P.denotation code ↔
      PaletteSupported P.palette code := by
  change PaletteSupported (P.palette.map P.intoQbar) code ↔ _
  exact paletteSupported_map_iff P.intoQbar P.palette code

private theorem sideGet_map
    {K L : Type} [CommSemiring K] [CommSemiring L] {d : ℕ}
    (f : K →+* L) (side : List (Statement.Signature K d))
    (index : ℕ) (hi : index < side.length) :
    (side.map (Statement.Signature.map f)).get
        ⟨index, by simpa using hi⟩ =
      Statement.Signature.map f (side.get ⟨index, hi⟩) := by
  simp [List.get_eq_getElem, List.getElem_map]

private theorem sideValue_map
    {K L : Type} [CommSemiring K] [CommSemiring L] {d arity : ℕ}
    (f : K →+* L) (side : List (Statement.Signature K d))
    (index : ℕ) (input : Fin arity → Fin d) :
    (if hlabel : index < (side.map (Statement.Signature.map f)).length then
      let sig := (side.map (Statement.Signature.map f)).get ⟨index, hlabel⟩
      if harity : arity = sig.arity then
        sig.table (fun port => input (Fin.rev (Fin.cast harity.symm port)))
      else 0
    else 0) =
      f (if hlabel : index < side.length then
        let sig := side.get ⟨index, hlabel⟩
        if harity : arity = sig.arity then
          sig.table (fun port => input (Fin.rev (Fin.cast harity.symm port)))
        else 0
      else 0) := by
  by_cases hi : index < side.length
  · simp only [List.length_map, dite_eq_left hi]
    rw [sideGet_map f side index hi]
    simp only [Statement.Signature.map]
    by_cases ha : arity = side[index].arity <;> simp [ha]
  · simp [hi]

/-- Coefficient change commutes with decoding a palette label, including
invalid labels and arity mismatches that decode to zero. -/
theorem closedPaletteSignature_map
    {K L : Type} [CommSemiring K] [CommSemiring L] {d arity : ℕ}
    (f : K →+* L) (palette : Palette K d)
    (label : Bool × ℕ) (input : Fin arity → Fin d) :
    closedPaletteSignature (palette.map f) arity label input =
      f (closedPaletteSignature palette arity label input) := by
  rcases label with ⟨side, index⟩
  cases side with
  | false => exact sideValue_map f palette.left index input
  | true => exact sideValue_map f palette.right index input

end Undec.Core.Holant.Bridge
