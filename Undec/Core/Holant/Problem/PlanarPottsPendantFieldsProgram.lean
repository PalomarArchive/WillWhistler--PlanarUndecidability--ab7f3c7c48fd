module

public import Undec.Core.Holant.Problem.PlanarPottsPendantNumericTables
public import Undec.Core.Holant.Complexity.Structured.FramedListSet
public import Undec.Core.Holant.Complexity.Structured.FramedListSelect
public import Undec.Core.Holant.Complexity.Structured.FramedListLength
public import Undec.Core.Holant.Complexity.Structured.FramedListAppend
public import Undec.Core.Holant.Complexity.Structured.FramedListSingleton
public import Undec.Core.Holant.Complexity.Structured.Natural
public import Undec.Core.Holant.Complexity.Structured.ProductRouting

/-!
# Physical framed-field writer for a pendant plane-map edge

This is a literal standard-TM2 composition. It gets the old dart count
from the framed rotation-row length, reads one old successor, replaces
one rotation entry, appends the two fresh entries to both tables, and
returns the updated count plus concatenated tables. The indexed site is
a canonical binary natural; out-of-range sites are handled by the total
list primitives, although the certified comparison uses a true dart.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.Potts

open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured

local notation "N" => natBitEncoding
local notation "NL" => listBitEncoding N
local notation "Rows" => prodBitEncoding NL NL
local notation "Input" => prodBitEncoding N Rows
local notation "Fields" => prodBitEncoding N NL

/-- Wrap two binary naturals as a two-element framed list. -/
noncomputable def twoNaturalEntries :
    Program (ℕ × ℕ) (List ℕ)
      (prodBitEncoding N N) NL :=
  (appendFramedList N).comp
    ((singletonFramedList N).parallel (singletonFramedList N))

@[simp] theorem twoNaturalEntries_run (first second : ℕ) :
    twoNaturalEntries.run (first, second) = [first, second] := rfl

local notation "siteField" => projectFirst N Rows

local notation "tablesField" => projectSecond N Rows

local notation "rotationField" =>
  Program.comp (projectFirst NL NL) tablesField

local notation "pairingField" =>
  Program.comp (projectSecond NL NL) tablesField

local notation "oldCountField" =>
  Program.comp (lengthFramedList N) rotationField

local notation "nextCountField" =>
  Program.comp successor oldCountField

local notation "newCountField" =>
  Program.comp successor nextCountField

local notation "oldSuccessorField" =>
  Program.comp (selectFramedListGetD N 0)
    (Program.fanout siteField rotationField)

local notation "changedRotationField" =>
  Program.comp (setFramedList N)
    (Program.fanout (Program.fanout siteField oldCountField) rotationField)

local notation "rotationSuffixField" =>
  Program.comp twoNaturalEntries
    (Program.fanout oldSuccessorField nextCountField)

local notation "pairingSuffixField" =>
  Program.comp twoNaturalEntries
    (Program.fanout nextCountField oldCountField)

local notation "newRotationField" =>
  Program.comp (appendFramedList N)
    (Program.fanout changedRotationField rotationSuffixField)

local notation "newPairingField" =>
  Program.comp (appendFramedList N)
    (Program.fanout pairingField pairingSuffixField)

/-- Retain the two enlarged rows separately for subsequent physical map
operations, rather than serializing them immediately. -/
noncomputable def pendantTables :
    Program (ℕ × (List ℕ × List ℕ)) (List ℕ × List ℕ)
      Input Rows :=
  Program.fanout newRotationField newPairingField

@[simp]
theorem pendantTables_run (site : ℕ)
    (tables : List ℕ × List ℕ) :
    pendantTables.run (site, tables) =
      pendantNumericTables site tables := by
  rcases tables with ⟨rotation, pairing⟩
  rfl

local notation "newWholeTableField" =>
  Program.comp (appendFramedList N) pendantTables

/-- Total canonical framed-field program for the enlarged map. -/
noncomputable def pendantFields :
    Program (ℕ × (List ℕ × List ℕ)) (ℕ × List ℕ)
      Input Fields :=
  Program.fanout newCountField newWholeTableField

/-- Semantic total field operation matching the physical program. -/
def pendantNumericFields (site : ℕ) (tables : List ℕ × List ℕ) :
    ℕ × List ℕ :=
  let changed := pendantNumericTables site tables
  (tables.1.length + 2, changed.1 ++ changed.2)

@[simp] theorem pendantFields_run
    (site : ℕ) (rotation pairing : List ℕ) :
    pendantFields.run (site, (rotation, pairing)) =
      pendantNumericFields site (rotation, pairing) := by
  rfl

/-- The physical fields equal those of the certified inserted plane map. -/
theorem pendantFields_correct
    (input : PlanarPottsInput) (site : Fin input.val.dartCount) :
    pendantFields.run (site.val, numericPottsTables input) =
      numericPottsPublicFields
        (pendantPlanarPottsInput input site) := by
  rw [pendantFields_run]
  unfold pendantNumericFields
  rw [pendantNumericTables_correct]
  simp [numericPottsPublicFields]

end Undec.Core.Holant.Problem.Potts
