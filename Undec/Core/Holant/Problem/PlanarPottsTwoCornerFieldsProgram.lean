module

public import Undec.Core.Holant.Problem.PlanarPottsTwoCornerNumericTables
public import Undec.Core.Holant.Problem.PlanarPottsPendantFieldsProgram

/-!
# Physical framed fields for a two-corner map edge

This standard TM2 composition reads the rotation-row length, selects
both old successors, changes two row entries, appends the two fresh
rotation and pairing entries, and returns the complete public fields.
The two site indices are physically framed binary naturals. Correctness
for certified distinct sites is an exact output equality.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.Potts

open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured

local notation "N" => natBitEncoding
local notation "NL" => listBitEncoding N
local notation "Rows" => prodBitEncoding NL NL
local notation "Sites" => prodBitEncoding N N
local notation "Input" => prodBitEncoding Sites Rows
local notation "Fields" => prodBitEncoding N NL

/-- Standard TM2 producing the numeric count and concatenated tables. -/
noncomputable def twoCornerFields :
    Program ((ℕ × ℕ) × (List ℕ × List ℕ)) (ℕ × List ℕ)
      Input Fields :=
  let sitesField := projectFirst Sites Rows
  let firstField := (projectFirst N N).comp sitesField
  let secondField := (projectSecond N N).comp sitesField
  let tablesField := projectSecond Sites Rows
  let rotationField := (projectFirst NL NL).comp tablesField
  let pairingField := (projectSecond NL NL).comp tablesField
  let oldCountField := (lengthFramedList N).comp rotationField
  let nextCountField := successor.comp oldCountField
  let newCountField := successor.comp nextCountField
  let firstSuccessorField :=
    (selectFramedListGetD N 0).comp (firstField.fanout rotationField)
  let secondSuccessorField :=
    (selectFramedListGetD N 0).comp (secondField.fanout rotationField)
  let firstChangedRotationField := (setFramedList N).comp
    ((firstField.fanout oldCountField).fanout rotationField)
  let changedRotationField := (setFramedList N).comp
    ((secondField.fanout nextCountField).fanout firstChangedRotationField)
  let rotationSuffixField := twoNaturalEntries.comp
    (firstSuccessorField.fanout secondSuccessorField)
  let pairingSuffixField := twoNaturalEntries.comp
    (nextCountField.fanout oldCountField)
  let newRotationField := (appendFramedList N).comp
    (changedRotationField.fanout rotationSuffixField)
  let newPairingField := (appendFramedList N).comp
    (pairingField.fanout pairingSuffixField)
  let newWholeTableField := (appendFramedList N).comp
    (newRotationField.fanout newPairingField)
  newCountField.fanout newWholeTableField

/-- Total semantic function computed by the physical field program. -/
def twoCornerNumericFields (first second : ℕ)
    (tables : List ℕ × List ℕ) : ℕ × List ℕ :=
  let changed := twoCornerNumericTables first second tables
  (tables.1.length + 2, changed.1 ++ changed.2)

@[simp]
theorem twoCornerFields_run (first second : ℕ)
    (rotation pairing : List ℕ) :
    twoCornerFields.run ((first, second), (rotation, pairing)) =
      twoCornerNumericFields first second (rotation, pairing) := by
  rfl

/-- The physically produced fields agree exactly with the certified
enlarged plane map. -/
theorem twoCornerFields_correct
    (input : PlanarPottsInput)
    (first second : Fin input.val.dartCount) (hdistinct : first ≠ second)
    (hsame : (input.val.facePermutation input.property.1).SameCycle
      (input.val.rotation first) (input.val.rotation second)) :
    twoCornerFields.run
        ((first.val, second.val), numericPottsTables input) =
      numericPottsPublicFields
        (twoCornerPlanarPottsInput input first second hdistinct hsame) := by
  rw [twoCornerFields_run]
  unfold twoCornerNumericFields
  rw [twoCornerNumericTables_correct input first second hdistinct hsame]
  simp [numericPottsPublicFields]

end Undec.Core.Holant.Problem.Potts
