module

public import Undec.Core.Holant.Problem.PlanarPottsSeriesNumericTables
public import Undec.Core.Holant.Problem.PlanarPottsPendantFieldsProgram

/-!
# Physical one-step series table writer

This standard-TM2 structured program implements the total one-step
numeric subdivision. It reads one pairing entry, replaces two old
pairing entries, appends the new two-cycle, and retains the old
rotation table before appending its two-cycle.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.Potts

open Undec.Core.Holant.Complexity.Structured

local notation "N" => natBitEncoding
local notation "NL" => listBitEncoding N
local notation "Rows" => prodBitEncoding NL NL
local notation "Input" => prodBitEncoding N Rows
local notation "Fields" => prodBitEncoding N NL

local notation "seriesTablesField" => projectSecond N Rows
local notation "seriesRotationField" => Program.comp (projectFirst NL NL) seriesTablesField
local notation "seriesOldCountField" => Program.comp (lengthFramedList N) seriesRotationField
local notation "seriesNextCountField" => Program.comp successor seriesOldCountField

/-- A standard-TM2 program for one total numeric series update. -/
noncomputable def seriesTables :
    Program (ℕ × (List ℕ × List ℕ)) (List ℕ × List ℕ)
      Input Rows :=
  let site := projectFirst N Rows
  let pairing := (projectSecond NL NL).comp seriesTablesField
  let partner := (selectFramedListGetD N 0).comp (site.fanout pairing)
  let pairingAtSite := (setFramedList N).comp
    ((site.fanout seriesOldCountField).fanout pairing)
  let pairingAtPartner := (setFramedList N).comp
    ((partner.fanout seriesNextCountField).fanout pairingAtSite)
  let rotationSuffix := twoNaturalEntries.comp
    (Program.fanout seriesNextCountField seriesOldCountField)
  let pairingSuffix := twoNaturalEntries.comp (site.fanout partner)
  let newRotation := (appendFramedList N).comp
    (Program.fanout seriesRotationField rotationSuffix)
  let newPairing := (appendFramedList N).comp
    (pairingAtPartner.fanout pairingSuffix)
  newRotation.fanout newPairing

@[simp] theorem seriesTables_run (site : ℕ)
    (tables : List ℕ × List ℕ) :
    seriesTables.run (site, tables) =
      seriesNumericTables site tables := by
  rcases tables with ⟨rotation, pairing⟩
  rfl

/-- The same update printed as public numeric count and table fields. -/
noncomputable def seriesFields :
    Program (ℕ × (List ℕ × List ℕ)) (ℕ × List ℕ)
      Input Fields :=
  let newCount := successor.comp seriesNextCountField
  let wholeTable := (appendFramedList N).comp seriesTables
  newCount.fanout wholeTable

@[simp] theorem seriesFields_run (site : ℕ)
    (rotation pairing : List ℕ) :
    seriesFields.run (site, (rotation, pairing)) =
      let changed := seriesNumericTables site (rotation, pairing)
      (rotation.length + 2, changed.1 ++ changed.2) := by
  rfl

theorem seriesFields_correct
    (input : PlanarPottsInput) (site : Fin input.val.dartCount) :
    seriesFields.run (site.val, numericPottsTables input) =
      numericPottsPublicFields
        (seriesSubdividePlanarPottsInput input site) := by
  rw [seriesFields_run]
  rw [seriesNumericTables_correct]
  simp [numericPottsPublicFields, seriesSubdividePlanarPottsInput,
    seriesSubdivideMapCode]

end Undec.Core.Holant.Problem.Potts
