module

public import Undec.Core.Holant.Bridge.GadgetCertifiedStepMachine
public import Undec.Core.Holant.Complexity.Structured.FramedListLength

/-!
# Decide whether the current host has a foreign vertex

The first-foreign scanner returns the physical list length as a sentinel.
A second framed-list scan obtains that length from the same raw-backed
host word. A binary comparison gives the branch bit for a future bounded
substitution loop.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Diagram
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Encoding

local notation "labelEncoding" =>
  prodBitEncoding boolBitEncoding natBitEncoding

/-- Read the physical vertex count from the framed label list in the
raw-backed code word. -/
noncomputable def paletteVertexCountProgram :
    Program (LabelledCode (fun _ => Bool × ℕ)) ℕ
      closedLabelledRawBackedBitEncoding natBitEncoding :=
  (lengthFramedList labelEncoding).comp paletteLabelsCodeProgram

@[simp]
theorem paletteVertexCountProgram_run
    (code : LabelledCode (fun _ => Bool × ℕ)) :
    paletteVertexCountProgram.run code =
      code.shape.vertexCount := by
  simp [paletteVertexCountProgram, paletteLabelsCodeProgram,
    paletteLabels_length]

/-- A standard polynomial-time TM2 compares the first foreign index
with the physical vertex count. -/
noncomputable def foreignPresentProgram
    {K : Type} {d : ℕ} (palette : Palette K d) :
    Program (LabelledCode (fun _ => Bool × ℕ)) Bool
      closedLabelledRawBackedBitEncoding boolBitEncoding :=
  lessThan.comp
    ((firstForeignVertexProgram palette).fanout
      paletteVertexCountProgram)

/-- The branch bit is true exactly when the foreign count is positive. -/
theorem foreignPresentProgram_run
    {K : Type} {d : ℕ} (palette : Palette K d)
    (code : LabelledCode (fun _ => Bool × ℕ)) :
    (foreignPresentProgram palette).run code =
      decide (0 < foreignVertexCount palette code) := by
  have hiff :
      firstForeignLabelIndex palette (paletteLabels code) <
          (paletteLabels code).length ↔
        0 < foreignVertexCount palette code := by
    rw [firstForeignLabelIndex_lt_length_iff,
      foreignVertexCount_pos_iff_exists_foreign]
    constructor
    · rintro ⟨label, hmem, hforeign⟩
      obtain ⟨vertex, rfl⟩ := List.mem_ofFn.mp hmem
      exact ⟨vertex, hforeign⟩
    · rintro ⟨vertex, hforeign⟩
      exact ⟨code.signatureCode vertex,
        List.mem_ofFn.mpr ⟨vertex, rfl⟩, hforeign⟩
  simp [foreignPresentProgram,
    firstForeignVertexProgram_run,
    paletteVertexCountProgram_run,
    ← paletteLabels_length, hiff]

/-- The same branch test on a certified closed extended-palette host;
the certificate changes no input bytes. -/
noncomputable def closedForeignPresentProgram
    {d : ℕ} (P : Presentation d)
    (newLeft newRight : List (Statement.Signature P.K d)) :
    Program
      (ClosedPalettePlaneCode
        (P.palette.extend newLeft newRight)) Bool
      (closedPalettePlaneCodeBitEncoding
        (P.palette.extend newLeft newRight))
      boolBitEncoding where
  run host := decide (0 < foreignVertexCount P.palette host.code)
  outputSize := by
    apply PolynomialOutputSize.transport_encoding
      (inputMap := ClosedPalettePlaneCode.code)
      (function := fun host : ClosedPalettePlaneCode
        (P.palette.extend newLeft newRight) =>
          decide (0 < foreignVertexCount P.palette host.code))
      (raw := (foreignPresentProgram P.palette).outputSize)
    · intro host
      rfl
    · intro host
      rw [foreignPresentProgram_run]
  polytime := by
    apply PolytimeComputable.transport_encoding
      (inputMap := ClosedPalettePlaneCode.code)
      (function := fun host : ClosedPalettePlaneCode
        (P.palette.extend newLeft newRight) =>
          decide (0 < foreignVertexCount P.palette host.code))
      (raw := (foreignPresentProgram P.palette).polytime)
    · intro host
      rfl
    · intro host
      rw [foreignPresentProgram_run]

end Undec.Core.Holant.Bridge
