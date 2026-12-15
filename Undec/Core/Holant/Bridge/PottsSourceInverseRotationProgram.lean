module

public import Undec.Core.Holant.Bridge.PottsBitizedSourceTablesProgram
public import Undec.Core.Holant.Complexity.Structured.FramedListFirstIndex
public import Undec.Core.Holant.Complexity.Structured.FramedListEnumerate
public import Undec.Core.Holant.Complexity.Structured.RetainedWordRow

/-!
# Source-paid inverse rotation table

The ordered port rows need the successor in the chosen row order,
which is the inverse of the public map rotation. Each inverse entry is
the first index where the original permutation table takes that dart
value. A physically enumerated retained row computes all entries and
the public parser pays for the complete source table.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Problem
open Undec.Core.Holant.Problem.Potts
open Undec.Core.Holant.Source
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured

local notation "N" => natBitEncoding
local notation "NL" => listBitEncoding N
local notation "NN" => prodBitEncoding N N

/-- Locate one dart in the complete rotation-successor list. -/
noncomputable def numericIndexedInverseRotation :
    Program (List ℕ × (ℕ × ℕ)) ℕ
      (prodBitEncoding NL NN) N := by
  let table : Program _ _ _ NL := projectFirst NL NN
  let indexed : Program _ _ _ NN := projectSecond NL NN
  let dart : Program _ _ _ N := (projectFirst N N).comp indexed
  exact (firstIndexFramedList N).comp (dart.fanout table)

@[simp] theorem numericIndexedInverseRotation_run
    (table : List ℕ) (dart value : ℕ) :
    numericIndexedInverseRotation.run (table, (dart, value)) =
      table.idxOf dart :=
  rfl

/-- Compute the full inverse table by scans paid for by the physical
rotation table's own number of entries. -/
noncomputable def numericInverseRotationTable :
    Program (List ℕ) (List ℕ) NL NL := by
  exact (retainedWordRow numericIndexedInverseRotation).comp
    ((Program.identity NL).fanout (enumerateFramedList N))

theorem numericInverseRotationTable_run (table : List ℕ) :
    numericInverseRotationTable.run table =
      table.mapIdx fun dart _ => table.idxOf dart := by
  simp only [numericInverseRotationTable, Program.comp_run,
    Program.fanout_run, Program.identity_run,
    retainedWordRow_run, enumerateFramedList_run]
  rw [List.mapIdx_eq_ofFn, List.map_ofFn,
    List.mapIdx_eq_ofFn]
  rfl

/-- Complete physical source-word to inverse-rotation-table program. -/
noncomputable def pottsSourceInverseRotationProgram :
    Program PlanarPottsInput (List ℕ)
      pottsInputBitEncoding NL :=
  numericInverseRotationTable.comp
    ((projectFirst NL NL).comp pottsBitizedSourceTablesProgram)

/-- On a certified map this is exactly its inverse permutation table,
still indexed in the original public dart order. -/
theorem pottsSourceInverseRotationProgram_correct
    (input : PlanarPottsInput) :
    pottsSourceInverseRotationProgram.run input =
      List.ofFn (fun dart : Fin input.val.dartCount =>
        ((input.val.rotationPermutation input.property.1).symm dart).val) := by
  change numericInverseRotationTable.run
      (numericPottsTables input).1 = _
  rw [numericInverseRotationTable_run, List.mapIdx_eq_ofFn]
  simp only [numericPottsTables_rotation_length]
  congr 1
  funext dart
  exact numericPreviousDart_map input dart

end Undec.Core.Holant.Bridge
