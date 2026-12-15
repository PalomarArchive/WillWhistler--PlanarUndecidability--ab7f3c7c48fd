module

public import Undec.Core.Holant.Complexity.Structured.Natural
public import Undec.Core.Holant.Complexity.Structured.Conditional
public import Undec.Core.Holant.Complexity.Structured.FramedListSelect
public import Undec.Core.Holant.Complexity.Structured.ProductRouting

/-!
# Standard TM2 primitives for numeric face-orbit scans

The canonical face-ID computation repeatedly reads a successor from
an encoded finite table and keeps the smallest index seen. This module
constructs proof-carrying standard TM2 programs for the binary minimum
and one table-scan step. A size-bounded threaded fold will turn these
primitives into the complete orbit-minimum program.
-/

@[expose] public section

namespace Undec.Core.Holant.Algorithm.Pfaffian

open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured

local notation "N" => natBitEncoding
local notation "pairN" => prodBitEncoding N N
local notation "natRow" => listBitEncoding N
local notation "orbitScanStateEncoding" => prodBitEncoding natRow pairN

/-- The minimum of two canonical binary natural numbers. -/
noncomputable def numericMinProgram :
    Program (ℕ × ℕ) ℕ pairN N := by
  let choose := (selectByBool N).comp
    (lessThan.fanout (Program.identity pairN))
  exact choose.transport
    (fun input => min input.1 input.2)
    (fun input => by
      rcases input with ⟨first, second⟩
      by_cases hlt : first < second
      · have hle : first ≤ second := hlt.le
        simp [choose, hlt, Nat.min_eq_left hle]
      · have hle : second ≤ first := by omega
        simp [choose, hlt, Nat.min_eq_right hle])

@[simp] theorem numericMinProgram_run (first second : ℕ) :
    numericMinProgram.run (first, second) = min first second :=
  rfl

/-- One successor-table read and minimum update. Out-of-range table
indices use zero; valid permutation tables never take that branch. -/
def numericOrbitScanStep
    (input : List ℕ × (ℕ × ℕ)) :
    List ℕ × (ℕ × ℕ) :=
  let successor := input.1[input.2.1]?.getD 0
  (input.1, (successor, min input.2.2 successor))

/-- A standard TM2 for one numeric orbit-scan step. The table is
retained literally in the output state. -/
noncomputable def numericOrbitScanStepProgram :
    Program (List ℕ × (ℕ × ℕ))
      (List ℕ × (ℕ × ℕ))
      orbitScanStateEncoding orbitScanStateEncoding := by
  let table : Program _ _ orbitScanStateEncoding natRow :=
    projectFirst natRow pairN
  let state : Program _ _ orbitScanStateEncoding pairN :=
    projectSecond natRow pairN
  let current : Program _ _ orbitScanStateEncoding N :=
    (projectFirst N N).comp state
  let minimum : Program _ _ orbitScanStateEncoding N :=
    (projectSecond N N).comp state
  let successor : Program _ _ orbitScanStateEncoding N :=
    (selectFramedListGetD N 0).comp
      (current.fanout table)
  let newMinimum : Program _ _ orbitScanStateEncoding N :=
    numericMinProgram.comp (minimum.fanout successor)
  let nextState : Program _ _ orbitScanStateEncoding pairN :=
    successor.fanout newMinimum
  let complete : Program _ _ orbitScanStateEncoding
      orbitScanStateEncoding :=
    table.fanout nextState
  exact complete.transport numericOrbitScanStep
    (fun input => by
      rcases input with ⟨table, current, minimum⟩
      rfl)

@[simp] theorem numericOrbitScanStepProgram_run
    (table : List ℕ) (current minimum : ℕ) :
    numericOrbitScanStepProgram.run
        (table, (current, minimum)) =
      numericOrbitScanStep (table, (current, minimum)) :=
  rfl

end Undec.Core.Holant.Algorithm.Pfaffian
