module

public import Undec.Core.Holant.Problem.CountingOneInThreeCrossoverNumericSplice
public import Undec.Core.Holant.Complexity.Structured.FramedListLength

/-!
# Source-paid six-join crossover map tables

The host's complete framed rotation/pairing rows pay for the numeric
spliced table. Four binary dart indices identify the two old
occurrences and the two stage-specific predecessors. This is a raw
table construction; plane corridors remain a separate certificate.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.Potts

open Undec.Core.Holant.Source
open Undec.Core.Holant.Complexity.Structured

local notation "N" => natBitEncoding
local notation "Row" => listBitEncoding N
local notation "Rows" => prodBitEncoding Row Row
local notation "Pair" => prodBitEncoding N N
local notation "Sites" => prodBitEncoding Pair Pair
local notation "Input" => prodBitEncoding Sites Rows
private abbrev TransferSites := prodBitEncoding N (prodBitEncoding N N)

private noncomputable def sitesField :
    Program (((ℕ × ℕ) × (ℕ × ℕ)) × (List ℕ × List ℕ))
      ((ℕ × ℕ) × (ℕ × ℕ)) Input Sites :=
  projectFirst Sites Rows

private noncomputable def oldSites :
    Program (((ℕ × ℕ) × (ℕ × ℕ)) × (List ℕ × List ℕ))
      (ℕ × ℕ) Input Pair :=
  (projectFirst Pair Pair).comp sitesField

private noncomputable def predecessors :
    Program (((ℕ × ℕ) × (ℕ × ℕ)) × (List ℕ × List ℕ))
      (ℕ × ℕ) Input Pair :=
  (projectSecond Pair Pair).comp sitesField

private noncomputable def occurrenceX :
    Program (((ℕ × ℕ) × (ℕ × ℕ)) × (List ℕ × List ℕ))
      ℕ Input N :=
  (projectFirst N N).comp oldSites

private noncomputable def occurrenceY :
    Program (((ℕ × ℕ) × (ℕ × ℕ)) × (List ℕ × List ℕ))
      ℕ Input N :=
  (projectSecond N N).comp oldSites

private noncomputable def predecessorX :
    Program (((ℕ × ℕ) × (ℕ × ℕ)) × (List ℕ × List ℕ))
      ℕ Input N :=
  (projectFirst N N).comp predecessors

private noncomputable def predecessorY :
    Program (((ℕ × ℕ) × (ℕ × ℕ)) × (List ℕ × List ℕ))
      ℕ Input N :=
  (projectSecond N N).comp predecessors

private noncomputable def hostTables :
    Program (((ℕ × ℕ) × (ℕ × ℕ)) × (List ℕ × List ℕ))
      (List ℕ × List ℕ) Input Rows :=
  projectSecond Sites Rows

private noncomputable def hostRotation :
    Program (((ℕ × ℕ) × (ℕ × ℕ)) × (List ℕ × List ℕ))
      (List ℕ) Input Row :=
  (projectFirst Row Row).comp hostTables

private noncomputable def hostCount :
    Program (((ℕ × ℕ) × (ℕ × ℕ)) × (List ℕ × List ℕ))
      ℕ Input N :=
  (lengthFramedList N).comp hostRotation

private noncomputable def cellIndex (offset : ℕ) :
    Program (((ℕ × ℕ) × (ℕ × ℕ)) × (List ℕ × List ℕ))
      ℕ Input N :=
  add.comp (hostCount.fanout (constant Input N offset))

private noncomputable def cellTables :
    Program (((ℕ × ℕ) × (ℕ × ℕ)) × (List ℕ × List ℕ))
      (List ℕ × List ℕ) Input Rows :=
  constant Input Rows
    (rawPottsTables oneInThreeCrossoverIncidenceCode)

private noncomputable def summedTables :
    Program (((ℕ × ℕ) × (ℕ × ℕ)) × (List ℕ × List ℕ))
      (List ℕ × List ℕ) Input Rows :=
  disjointSumTablesProgram.comp (hostTables.fanout cellTables)

private noncomputable def afterInputX :
    Program (((ℕ × ℕ) × (ℕ × ℕ)) × (List ℕ × List ℕ))
      (List ℕ × List ℕ) Input Rows :=
  joinVertexTables.comp
    ((occurrenceX.fanout (cellIndex 61)).fanout summedTables)

private noncomputable def afterInputY :
    Program (((ℕ × ℕ) × (ℕ × ℕ)) × (List ℕ × List ℕ))
      (List ℕ × List ℕ) Input Rows :=
  joinVertexTables.comp
    ((occurrenceY.fanout (cellIndex 7)).fanout afterInputX)

private noncomputable def afterOutputX :
    Program (((ℕ × ℕ) × (ℕ × ℕ)) × (List ℕ × List ℕ))
      (List ℕ × List ℕ) Input Rows :=
  transferTables.comp
    ((predecessorX.fanout
      (occurrenceX.fanout (cellIndex 25))).fanout afterInputY)

/-- Literal standard-TM2 physical splice table writer. -/
@[no_expose] noncomputable def crossoverSpliceTables :
    Program (((ℕ × ℕ) × (ℕ × ℕ)) × (List ℕ × List ℕ))
      (List ℕ × List ℕ) Input Rows :=
  transferTables.comp
    ((predecessorY.fanout
      (occurrenceY.fanout (cellIndex 43))).fanout afterOutputX)

@[simp] theorem crossoverSpliceTables_run
    (occurrenceX occurrenceY predecessorX predecessorY : ℕ)
    (tables : List ℕ × List ℕ) :
    crossoverSpliceTables.run
        (((occurrenceX, occurrenceY),
          (predecessorX, predecessorY)), tables) =
      crossoverSpliceNumericTables
        occurrenceX occurrenceY predecessorX predecessorY tables := by
  simp [crossoverSpliceTables, afterOutputX, afterInputY, afterInputX,
    summedTables, cellIndex, cellTables, hostCount, hostRotation,
    hostTables, Potts.occurrenceX, Potts.occurrenceY,
    Potts.predecessorX, Potts.predecessorY,
    oldSites, predecessors, sitesField,
    crossoverSpliceNumericTables, crossoverSpliceNumericTablesAtInputX]

/-- The physical standard-TM2 table writer equals the actual
join-first map's two successor rows. -/
theorem crossoverSpliceTables_raw
    (host : MapCode) (hwell : host.WellFormed)
    (sites : CrossoverJoinFirstSites host) :
    crossoverSpliceTables.run
        (((sites.occurrenceX.val, sites.occurrenceY.val),
          (sites.predecessorX.val, sites.predecessorY.val)),
          rawPottsTables host) =
      rawPottsTables sites.splice := by
  rw [crossoverSpliceTables_run]
  exact crossoverSpliceNumericTables_raw host hwell sites

end Undec.Core.Holant.Problem.Potts
