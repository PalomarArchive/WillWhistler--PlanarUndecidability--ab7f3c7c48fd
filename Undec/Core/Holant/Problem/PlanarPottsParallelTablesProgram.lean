module

public import Undec.Core.Holant.Problem.PlanarPottsParallelNumericTables
public import Undec.Core.Holant.Problem.PlanarPottsTwoCornerTablesProgram
public import Undec.Core.Holant.Complexity.Structured.FramedListFirstIndex
public import Undec.Core.Holant.Complexity.Structured.Conditional

/-!
# Standard-TM2 one-edge parallel table writer

The program scans the current pairing and rotation tables to locate
the second corner. It computes both the generic two-corner update and
the equal-corner loop update, then selects the correct result.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.Potts

open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured

local notation "N" => natBitEncoding
local notation "NL" => listBitEncoding N
local notation "Rows" => prodBitEncoding NL NL
private abbrev Sites := prodBitEncoding N N
local notation "Input" => prodBitEncoding N Rows

private noncomputable def parallelSiteField :
    Program (ℕ × (List ℕ × List ℕ)) ℕ Input N :=
  projectFirst N Rows

private noncomputable def parallelRowsField :
    Program (ℕ × (List ℕ × List ℕ)) (List ℕ × List ℕ) Input Rows :=
  projectSecond N Rows

private noncomputable def parallelRotationField :
    Program (ℕ × (List ℕ × List ℕ)) (List ℕ) Input NL :=
  (projectFirst NL NL).comp parallelRowsField

private noncomputable def parallelPairingField :
    Program (ℕ × (List ℕ × List ℕ)) (List ℕ) Input NL :=
  (projectSecond NL NL).comp parallelRowsField

private noncomputable def parallelPartnerField :
    Program (ℕ × (List ℕ × List ℕ)) ℕ Input N :=
  (selectFramedListGetD N 0).comp
    (parallelSiteField.fanout parallelPairingField)

private noncomputable def parallelSecondField :
    Program (ℕ × (List ℕ × List ℕ)) ℕ Input N :=
  (firstIndexFramedList N).comp
    (parallelPartnerField.fanout parallelRotationField)

private noncomputable def parallelSitesField :
    Program (ℕ × (List ℕ × List ℕ)) (ℕ × ℕ) Input Sites :=
  parallelSiteField.fanout parallelSecondField

private noncomputable def parallelRawRows :
    Program (ℕ × (List ℕ × List ℕ)) (List ℕ × List ℕ) Input Rows :=
  twoCornerTables.comp
    (parallelSitesField.fanout parallelRowsField)

private noncomputable def parallelCountField :
    Program (ℕ × (List ℕ × List ℕ)) ℕ Input N :=
  (lengthFramedList N).comp parallelRotationField

private noncomputable def parallelNextCountField :
    Program (ℕ × (List ℕ × List ℕ)) ℕ Input N :=
  successor.comp parallelCountField

private noncomputable def parallelOldSuccessorField :
    Program (ℕ × (List ℕ × List ℕ)) ℕ Input N :=
  (selectFramedListGetD N 0).comp
    (parallelSiteField.fanout parallelRotationField)

private noncomputable def parallelSameChangedRotation :
    Program (ℕ × (List ℕ × List ℕ)) (List ℕ) Input NL :=
  (setFramedList N).comp
    ((parallelSiteField.fanout parallelCountField).fanout
      parallelRotationField)

private noncomputable def parallelSameSuffix :
    Program (ℕ × (List ℕ × List ℕ)) (List ℕ) Input NL :=
  twoNaturalEntries.comp
    (parallelNextCountField.fanout parallelOldSuccessorField)

private noncomputable def parallelSameRotation :
    Program (ℕ × (List ℕ × List ℕ)) (List ℕ) Input NL :=
  (appendFramedList N).comp
    (parallelSameChangedRotation.fanout parallelSameSuffix)

private noncomputable def parallelSameRows :
    Program (ℕ × (List ℕ × List ℕ)) (List ℕ × List ℕ) Input Rows :=
  parallelSameRotation.fanout
    ((projectSecond NL NL).comp parallelRawRows)

private noncomputable def parallelEqualCorners :
    Program (ℕ × (List ℕ × List ℕ)) Bool Input boolBitEncoding :=
  equal.comp (parallelSiteField.fanout parallelSecondField)

/-- Physical one-step parallel writer on total framed numeric rows. -/
@[no_expose] noncomputable def parallelTablesProgram :
    Program (ℕ × (List ℕ × List ℕ)) (List ℕ × List ℕ) Input Rows :=
  (selectByBool Rows).comp
    (parallelEqualCorners.fanout
      (parallelSameRows.fanout parallelRawRows))

@[simp] theorem parallelTablesProgram_run
    (site : ℕ) (tables : List ℕ × List ℕ) :
    parallelTablesProgram.run (site, tables) =
      parallelNumericTables site tables := by
  change (if decide (site = tables.1.idxOf (tables.2[site]?.getD 0))
      then (tables.1.set site tables.1.length ++
          [tables.1.length + 1, tables.1[site]?.getD 0],
        (twoCornerTables.run
          ((site, tables.1.idxOf (tables.2[site]?.getD 0)), tables)).2)
      else twoCornerTables.run
        ((site, tables.1.idxOf (tables.2[site]?.getD 0)), tables)) = _
  rw [twoCornerTables_run]
  simp [parallelNumericTables, twoCornerNumericTables]

/-- The physical one-step program prints exactly the certified
parallel-inserted plane map's two numeric tables. -/
theorem parallelTablesProgram_correct
    (input : PlanarPottsInput) (site : Fin input.val.dartCount) :
    parallelTablesProgram.run (site.val, numericPottsTables input) =
      numericPottsTables (parallelInsertPlanarPottsInput input site) := by
  rw [parallelTablesProgram_run]
  exact parallelNumericTables_correct input site

end Undec.Core.Holant.Problem.Potts
