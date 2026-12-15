module

public import Undec.Core.Holant.Problem.CountingOneInThreeCrossoverNumericSpliceProgram

/-!
# Source-paid physical splice with a selectable first cell corner

The first cell contact can be chosen by the plane geometry. In
particular, this writer does not assume the obstructed corner 1. The
two stage predecessors are still explicit binary input indices; a
separate face/corridor certificate must justify planarity.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.Potts

open Undec.Core.Holant.Complexity.Structured

local notation "N" => natBitEncoding
local notation "Row" => listBitEncoding N
local notation "Rows" => prodBitEncoding Row Row
local notation "Pair" => prodBitEncoding N N
local notation "Sites" => prodBitEncoding Pair Pair
local notation "OldInput" => prodBitEncoding Sites Rows
local notation "Input" => prodBitEncoding N OldInput
private abbrev TransferSites := prodBitEncoding N (prodBitEncoding N N)

private noncomputable def corner :
    Program (ℕ × (((ℕ × ℕ) × (ℕ × ℕ)) ×
      (List ℕ × List ℕ))) ℕ Input N :=
  projectFirst N OldInput

private noncomputable def payload :
    Program (ℕ × (((ℕ × ℕ) × (ℕ × ℕ)) ×
      (List ℕ × List ℕ)))
      (((ℕ × ℕ) × (ℕ × ℕ)) × (List ℕ × List ℕ))
      Input OldInput :=
  projectSecond N OldInput

private noncomputable def oldSites :
    Program (ℕ × (((ℕ × ℕ) × (ℕ × ℕ)) ×
      (List ℕ × List ℕ))) (ℕ × ℕ) Input Pair :=
  (projectFirst Pair Pair).comp
    ((projectFirst Sites Rows).comp payload)

private noncomputable def predecessors :
    Program (ℕ × (((ℕ × ℕ) × (ℕ × ℕ)) ×
      (List ℕ × List ℕ))) (ℕ × ℕ) Input Pair :=
  (projectSecond Pair Pair).comp
    ((projectFirst Sites Rows).comp payload)

private noncomputable def occurrenceX :
    Program (ℕ × (((ℕ × ℕ) × (ℕ × ℕ)) ×
      (List ℕ × List ℕ))) ℕ Input N :=
  (projectFirst N N).comp oldSites

private noncomputable def occurrenceY :
    Program (ℕ × (((ℕ × ℕ) × (ℕ × ℕ)) ×
      (List ℕ × List ℕ))) ℕ Input N :=
  (projectSecond N N).comp oldSites

private noncomputable def predecessorX :
    Program (ℕ × (((ℕ × ℕ) × (ℕ × ℕ)) ×
      (List ℕ × List ℕ))) ℕ Input N :=
  (projectFirst N N).comp predecessors

private noncomputable def predecessorY :
    Program (ℕ × (((ℕ × ℕ) × (ℕ × ℕ)) ×
      (List ℕ × List ℕ))) ℕ Input N :=
  (projectSecond N N).comp predecessors

private noncomputable def hostTables :
    Program (ℕ × (((ℕ × ℕ) × (ℕ × ℕ)) ×
      (List ℕ × List ℕ))) (List ℕ × List ℕ) Input Rows :=
  (projectSecond Sites Rows).comp payload

private noncomputable def hostCount :
    Program (ℕ × (((ℕ × ℕ) × (ℕ × ℕ)) ×
      (List ℕ × List ℕ))) ℕ Input N :=
  (lengthFramedList N).comp
    ((projectFirst Row Row).comp hostTables)

private noncomputable def cellIndex (offset : ℕ) :
    Program (ℕ × (((ℕ × ℕ) × (ℕ × ℕ)) ×
      (List ℕ × List ℕ))) ℕ Input N :=
  add.comp (hostCount.fanout (constant Input N offset))

private noncomputable def firstCellIndex :
    Program (ℕ × (((ℕ × ℕ) × (ℕ × ℕ)) ×
      (List ℕ × List ℕ))) ℕ Input N :=
  add.comp (hostCount.fanout corner)

private noncomputable def cellTables :
    Program (ℕ × (((ℕ × ℕ) × (ℕ × ℕ)) ×
      (List ℕ × List ℕ))) (List ℕ × List ℕ) Input Rows :=
  constant Input Rows
    (rawPottsTables oneInThreeCrossoverIncidenceCode)

private noncomputable def summedTables :
    Program (ℕ × (((ℕ × ℕ) × (ℕ × ℕ)) ×
      (List ℕ × List ℕ))) (List ℕ × List ℕ) Input Rows :=
  disjointSumTablesProgram.comp (hostTables.fanout cellTables)

private noncomputable def afterInputX :
    Program (ℕ × (((ℕ × ℕ) × (ℕ × ℕ)) ×
      (List ℕ × List ℕ))) (List ℕ × List ℕ) Input Rows :=
  joinVertexTables.comp
    ((occurrenceX.fanout firstCellIndex).fanout summedTables)

private noncomputable def afterInputY :
    Program (ℕ × (((ℕ × ℕ) × (ℕ × ℕ)) ×
      (List ℕ × List ℕ))) (List ℕ × List ℕ) Input Rows :=
  joinVertexTables.comp
    ((occurrenceY.fanout (cellIndex 7)).fanout afterInputX)

private noncomputable def afterOutputX :
    Program (ℕ × (((ℕ × ℕ) × (ℕ × ℕ)) ×
      (List ℕ × List ℕ))) (List ℕ × List ℕ) Input Rows :=
  transferTables.comp
    ((predecessorX.fanout
      (occurrenceX.fanout (cellIndex 25))).fanout afterInputY)

/-- Standard-TM2 raw map-table writer for a supplied first contact. -/
@[no_expose] noncomputable def crossoverSpliceTablesAtInputX :
    Program (ℕ × (((ℕ × ℕ) × (ℕ × ℕ)) ×
      (List ℕ × List ℕ))) (List ℕ × List ℕ) Input Rows :=
  transferTables.comp
    ((predecessorY.fanout
      (occurrenceY.fanout (cellIndex 43))).fanout afterOutputX)

@[simp] theorem crossoverSpliceTablesAtInputX_run
    (inputXCorner occurrenceX occurrenceY predecessorX predecessorY : ℕ)
    (tables : List ℕ × List ℕ) :
    crossoverSpliceTablesAtInputX.run
      (inputXCorner,
        (((occurrenceX, occurrenceY),
          (predecessorX, predecessorY)), tables)) =
      crossoverSpliceNumericTablesAtInputX inputXCorner
        occurrenceX occurrenceY predecessorX predecessorY tables := by
  simp [crossoverSpliceTablesAtInputX, afterOutputX, afterInputY, afterInputX,
    summedTables, firstCellIndex, cellIndex, cellTables, hostCount, hostTables,
    Potts.occurrenceX, Potts.occurrenceY, Potts.predecessorX, Potts.predecessorY,
    oldSites, predecessors, corner, payload, crossoverSpliceNumericTablesAtInputX]

end Undec.Core.Holant.Problem.Potts
