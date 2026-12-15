module

public import Undec.Core.Holant.Problem.CountingOneInThreeCrossoverNumericFlexibleSpliceProgram
public import Undec.Core.Holant.Complexity.Structured.CappedThreadFold

/-!
# Costed schedule of physical crossover table splices

Every schedule entry contains a chosen first cell corner, two old
occurrence darts and two stage-specific rotation predecessors. The
literal standard-TM2 fold carries the complete rotation/pairing
tables. A physically supplied unary cap gives an unconditional
polynomial-time machine; exact ordinary fold semantics requires its
stated prefix-size certificate. Geometry must separately justify each
stage's face corridors and map interpretation.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.Potts.CrossoverNumericScheduleProgram

open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Complexity.TM2ThreadedListFold

local notation "N" => natBitEncoding
local notation "Row" => listBitEncoding N
local notation "Rows" => prodBitEncoding Row Row
local notation "Pair" => prodBitEncoding N N
local notation "Sites" => prodBitEncoding Pair Pair
local notation "Entry" => prodBitEncoding N Sites
local notation "StepInput" => prodBitEncoding Rows Entry

private noncomputable def tables :
    Program ((List ℕ × List ℕ) ×
      (ℕ × ((ℕ × ℕ) × (ℕ × ℕ))))
      (List ℕ × List ℕ) StepInput Rows :=
  projectFirst Rows Entry

private noncomputable def entry :
    Program ((List ℕ × List ℕ) ×
      (ℕ × ((ℕ × ℕ) × (ℕ × ℕ))))
      (ℕ × ((ℕ × ℕ) × (ℕ × ℕ))) StepInput Entry :=
  projectSecond Rows Entry

private noncomputable def firstCorner :
    Program ((List ℕ × List ℕ) ×
      (ℕ × ((ℕ × ℕ) × (ℕ × ℕ))))
      ℕ StepInput N :=
  (projectFirst N Sites).comp entry

private noncomputable def siteIndices :
    Program ((List ℕ × List ℕ) ×
      (ℕ × ((ℕ × ℕ) × (ℕ × ℕ))))
      ((ℕ × ℕ) × (ℕ × ℕ)) StepInput Sites :=
  (projectSecond N Sites).comp entry

/-- One physical source-paid table update, with no first-corner
specialization. -/
@[no_expose] noncomputable def step :
    Program ((List ℕ × List ℕ) ×
      (ℕ × ((ℕ × ℕ) × (ℕ × ℕ))))
      (List ℕ × List ℕ) StepInput Rows :=
  crossoverSpliceTablesAtInputX.comp
    (firstCorner.fanout (siteIndices.fanout tables))

@[simp] theorem step_run
    (oldTables : List ℕ × List ℕ)
    (corner x y predecessorX predecessorY : ℕ) :
    step.run
      (oldTables, (corner, ((x, y),
        (predecessorX, predecessorY)))) =
    crossoverSpliceNumericTablesAtInputX corner
      x y predecessorX predecessorY oldTables := by
  simp [step, firstCorner, siteIndices, tables, entry]

local notation "State" =>
  cappedThreadStateEncoding Rows

/-- All-input standard-TM2 polynomial-time fold. The unary cap is
part of the public input and physically bounds each intermediate row
pair. -/
noncomputable def cappedSchedule :
    Program ((ℕ × (List ℕ × List ℕ)) ×
      List (ℕ × ((ℕ × ℕ) × (ℕ × ℕ))))
      (ℕ × (List ℕ × List ℕ))
      (inputEncoding State Entry) State :=
  cappedThreadFold Rows Entry step ([], [])

/-- Exactness is conditional on a prefix-size bound for the chosen
physical schedule. The cap is a resource, not an inferred fact about
arbitrary supplied predecessor indices. -/
theorem cappedSchedule_exact
    (cap : ℕ) (initial : List ℕ × List ℕ)
    (entries : List (ℕ × ((ℕ × ℕ) × (ℕ × ℕ))))
    (hprefix : ∀ consumed remaining,
      entries = consumed ++ remaining →
      (Rows).size (stateAfter step.run initial consumed) ≤ cap) :
    cappedSchedule.run ((cap, initial), entries) =
      (cap, foldWords step.run (initial, entries)) :=
  cappedThreadFold_run_of_prefixBound
    Rows Entry step ([], []) initial cap entries hprefix

end Undec.Core.Holant.Problem.Potts.CrossoverNumericScheduleProgram
