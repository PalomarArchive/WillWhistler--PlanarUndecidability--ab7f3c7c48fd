module

public import Undec.Core.Holant.Bridge.PaletteLabelTableSemantics
public import Undec.Core.Holant.Bridge.ChallengeOfficialOutputEncoding
public import Undec.Core.Holant.Complexity.Structured.FramedListMap

/-!
# Official polynomial-time finite signature-table translation

The two finite label-image lists of a certified palette inclusion are
compiled as constants into a standard TM2. The machine parses an
official planar source input, applies the actual row-label table
lookup, and emits an official planar target input. Runtime and output
size are polynomial in the public source code; the fixed table bits
are constants of the machine.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured

local notation "paletteLabelPairEncoding" =>
  prodBitEncoding (listBitEncoding natBitEncoding)
    (listBitEncoding natBitEncoding)

/-- Package the physically supplied tables and the raw input code
before running the total label-table TM2. -/
noncomputable def fixedPaletteLabelRawProgram
    (leftImages rightImages : List ℕ) :
    Program RawCode RawCode rawCodeBitEncoding rawCodeBitEncoding := by
  let table := constant rawCodeBitEncoding
    paletteLabelPairEncoding (leftImages, rightImages)
  let input := table.fanout (Program.identity rawCodeBitEncoding)
  let relabel : Program
      ((List ℕ × List ℕ) × RawCode) RawCode
      (prodBitEncoding paletteLabelPairEncoding rawCodeBitEncoding)
      rawCodeBitEncoding :=
    { run := fun pair =>
        pair.2.mapLabels (numericImage pair.1.1)
          (numericImage pair.1.2)
      outputSize := RawCode.mapLabelTables_outputSize
      polytime := RawCode.mapLabelTables_polytime }
  exact relabel.comp input

@[simp] theorem fixedPaletteLabelRawProgram_run
    (leftImages rightImages : List ℕ)
    (code : RawCode) :
    (fixedPaletteLabelRawProgram leftImages rightImages).run code =
      code.mapLabels (numericImage leftImages)
        (numericImage rightImages) := by
  rfl

/-- The same raw TM2 interpreted as a proof-carrying planar
translation. The target subtype certificate is supplied by the
literal signature-table proof, not by running a planarity checker. -/
noncomputable def paletteLabelRawBackedProgram
    {d : ℕ} (P : Presentation d)
    (target : Palette P.K d)
    (table : PaletteLabelTable P.palette target) :
    Program (PlaneInput P) (PlaneInput (P.withPalette target))
      (planeInputBitEncoding P)
      (planeInputRawBackedBitEncoding (P.withPalette target)) := by
  let raw := (fixedPaletteLabelRawProgram
    table.leftImages table.rightImages).comp
      (erasePlaneInputProgram P)
  let translated := table.mapPlaneInput P target
  refine
    { run := translated
      outputSize := ?_
      polytime := ?_ }
  · exact PolynomialOutputSize.transport_encoding
      (inputMap := id)
      (rawFunction := raw.run)
      (function := translated)
      (fun _ => rfl)
      (fun _ => rfl)
      raw.outputSize
  · exact PolytimeComputable.transport_encoding
      (inputMap := id)
      (rawFunction := raw.run)
      (function := translated)
      (fun _ => rfl)
      (fun _ => rfl)
      raw.polytime

/-- Official source and target words, with all intermediate framed
code sizes certified by the program composition. -/
noncomputable def paletteLabelOfficialProgram
    {d : ℕ} (P : Presentation d)
    (target : Palette P.K d)
    (table : PaletteLabelTable P.palette target) :
    Program (PlaneInput P) (PlaneInput (P.withPalette target))
      (planeInputBitEncoding P)
      (planeInputBitEncoding (P.withPalette target)) :=
  (planeInputRawBackedToOfficialProgram
    (P.withPalette target)).comp
      (paletteLabelRawBackedProgram P target table)

@[simp] theorem paletteLabelOfficialProgram_run
    {d : ℕ} (P : Presentation d)
    (target : Palette P.K d)
    (table : PaletteLabelTable P.palette target)
    (input : PlaneInput P) :
    (paletteLabelOfficialProgram P target table).run input =
      table.mapPlaneInput P target input := by
  rfl

end Undec.Core.Holant.Bridge
