module

public import Undec.Core.Holant.Statement.LabelTableMachine

/-!
# Certified finite signature-table inclusions

Two finite numeric tables identify every source signature with an
identical indexed target signature on its own shore. This permits
arbitrary positions and repeated target signatures. The tables are
actual finite data for the standard TM2 lookup machine; an abstract
palette inclusion or a tensor span is not substituted for them.
-/

@[expose] public section

namespace Undec.Core.Holant.Statement

/-- A literal finite table of target palette indices, with a proof that
each source signature is copied exactly at its selected index. -/
structure PaletteLabelTable
    {K : Type} {d : ℕ}
    (source target : Palette K d) where
  leftImages : List ℕ
  rightImages : List ℕ
  leftCorrect : ∀ i : Fin source.left.length,
    ∃ h : numericImage leftImages i.val < target.left.length,
      target.left.get ⟨numericImage leftImages i.val, h⟩ =
        source.left.get i
  rightCorrect : ∀ i : Fin source.right.length,
    ∃ h : numericImage rightImages i.val < target.right.length,
      target.right.get ⟨numericImage rightImages i.val, h⟩ =
        source.right.get i

/-- A valid row stays valid when its signature is looked up in a table
that copies each indexed source signature exactly. -/
theorem Row.valid_mapLabelTable
    {K : Type} {d e : ℕ}
    (source target : List (Signature K d))
    (images : List ℕ)
    (hcorrect : ∀ i : Fin source.length,
      ∃ h : numericImage images i.val < target.length,
        target.get ⟨numericImage images i.val, h⟩ = source.get i)
    (row : Row e) (hvalid : row.Valid source) :
    (row.mapLabel (numericImage images)).Valid target := by
  obtain ⟨hlabel, harity⟩ := hvalid
  obtain ⟨hmapped, hsignature⟩ := hcorrect ⟨row.label, hlabel⟩
  refine ⟨hmapped, ?_⟩
  change row.ports.length =
    (target.get ⟨numericImage images row.label, hmapped⟩).arity
  rw [hsignature]
  exact harity

/-- Exact row values are retained, including nullary signatures and
zero table entries. -/
theorem rowValue_mapLabelTable
    {K : Type} [Zero K] {d e : ℕ}
    (source target : List (Signature K d))
    (images : List ℕ)
    (hcorrect : ∀ i : Fin source.length,
      ∃ h : numericImage images i.val < target.length,
        target.get ⟨numericImage images i.val, h⟩ = source.get i)
    (assignment : Fin e → Fin d)
    (row : Row e) (hvalid : row.Valid source) :
    rowValue target assignment
      (row.mapLabel (numericImage images)) =
    rowValue source assignment row := by
  obtain ⟨hlabel, harity⟩ := hvalid
  obtain ⟨hmapped, hsignature⟩ := hcorrect ⟨row.label, hlabel⟩
  let value (sig : Signature K d) : K :=
    if h : row.ports.length = sig.arity then
      sig.table (fun i => assignment
        (row.ports.get ⟨i.val, by simp [h, i.isLt]⟩))
    else 0
  have heq := congrArg value hsignature
  change (if h : numericImage images row.label < target.length then
      value (target.get ⟨numericImage images row.label, h⟩)
    else 0) =
    (if h : row.label < source.length then
      value (source.get ⟨row.label, h⟩) else 0)
  simp only [dite_eq_left hmapped, dite_eq_left hlabel]
  exact heq

/-- A well-formed raw code stays well-formed under a certified pair of
shore-specific signature tables. -/
theorem RawCode.wellFormed_mapLabelTable
    {K : Type} {d : ℕ}
    (source target : Palette K d)
    (table : PaletteLabelTable source target)
    (code : RawCode) (hwell : code.WellFormed source) :
    (code.mapLabels (numericImage table.leftImages)
      (numericImage table.rightImages)).WellFormed target := by
  obtain ⟨hleft, hright, hleftEdge, hrightEdge⟩ := hwell
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro row hrow
    obtain ⟨old, hold, rfl⟩ := List.mem_map.mp hrow
    exact Row.valid_mapLabelTable source.left target.left
      table.leftImages table.leftCorrect old (hleft old hold)
  · intro row hrow
    obtain ⟨old, hold, rfl⟩ := List.mem_map.mp hrow
    exact Row.valid_mapLabelTable source.right target.right
      table.rightImages table.rightCorrect old (hright old hold)
  · change ∀ edge : Fin code.edgeCount,
        (sidePorts (code.left.map
          (Row.mapLabel (numericImage table.leftImages)))).count edge = 1
    simpa only [sidePorts_mapLabel] using hleftEdge
  · change ∀ edge : Fin code.edgeCount,
        (sidePorts (code.right.map
          (Row.mapLabel (numericImage table.rightImages)))).count edge = 1
    simpa only [sidePorts_mapLabel] using hrightEdge

/-- A certified finite label table preserves the complete Holant sum.
The proof applies independently to both shores and all isolated rows. -/
theorem RawCode.holant_mapLabelTable
    {K : Type} [CommSemiring K] {d : ℕ}
    (source target : Palette K d)
    (table : PaletteLabelTable source target)
    (code : RawCode) (hwell : code.WellFormed source) :
    holant target
      (code.mapLabels (numericImage table.leftImages)
        (numericImage table.rightImages)) =
      holant source code := by
  exact code.holant_mapLabels source target
    (numericImage table.leftImages)
    (numericImage table.rightImages)
    (fun assignment row hrow =>
      rowValue_mapLabelTable source.left target.left
        table.leftImages table.leftCorrect assignment row
          (hwell.1 row hrow))
    (fun assignment row hrow =>
      rowValue_mapLabelTable source.right target.right
        table.rightImages table.rightCorrect assignment row
          (hwell.2.1 row hrow))

/-- Retain one exact coefficient presentation while replacing only its
fixed finite palette. -/
noncomputable def Presentation.withPalette
    {d : ℕ} (P : Presentation d)
    (palette : Palette P.K d) : Presentation d where
  K := P.K
  field := P.field
  algebra := P.algebra
  dimension := P.dimension
  coordinates := P.coordinates
  intoQbar := P.intoQbar
  palette := palette

/-- A certified finite signature table maps official planar inputs
between fixed palettes over the same exact number field. -/
noncomputable def PaletteLabelTable.mapPlaneInput
    {d : ℕ} (P : Presentation d)
    (target : Palette P.K d)
    (table : PaletteLabelTable P.palette target) :
    PlaneInput P → PlaneInput (P.withPalette target) :=
  fun input =>
    ⟨input.val.mapLabels
      (numericImage table.leftImages)
      (numericImage table.rightImages),
      ⟨input.val.wellFormed_mapLabelTable
          P.palette target table input.property.1,
        input.val.isPlane_mapLabels _ _ input.property.2⟩⟩

theorem PaletteLabelTable.mapPlaneInput_value
    {d : ℕ} (P : Presentation d)
    (target : Palette P.K d)
    (table : PaletteLabelTable P.palette target)
    (input : PlaneInput P) :
    holant target (table.mapPlaneInput P target input).val =
      holant P.palette input.val :=
  input.val.holant_mapLabelTable
    P.palette target table input.property.1

end Undec.Core.Holant.Statement
