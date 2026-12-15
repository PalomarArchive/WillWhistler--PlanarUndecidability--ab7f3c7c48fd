module

public import Undec.Core.Holant.Diagram.RawGlueMachine
public import Undec.Core.Holant.Diagram.RawGlueFold
public import Undec.Core.Holant.Complexity.TM2.ThreadedListFold.Semantics

/-!
# One finite step of the interface-glue fold

The state keeps the outer boundary count, the number of interface pairs
still to glue, and the current raw diagram.  A physical entry from the
original boundary table triggers one step.  The entry's payload is ignored;
when no pairs remain, the step is the identity.  This lets a later framed
list fold be driven by actual input bytes rather than iterating an arbitrary
binary arity as a unary counter.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.RawShapeCode

open Undec.Core.Holant.Complexity.Structured

/-- State threaded through a physically framed boundary-table scan. -/
abbrev GlueFoldMachineState :=
  (ℕ × ℕ) × RawShapeCode

/-- Exact nested-product encoding of the fold state. -/
abbrev glueFoldMachineStateEncoding :
    BitEncoding GlueFoldMachineState :=
  prodBitEncoding
    (prodBitEncoding natBitEncoding natBitEncoding)
    bitEncoding

/-- One conditional raw pair glue, driven by a retained original table
entry.  Its value is irrelevant; its physical presence accounts for one
possible interface pair. -/
def glueFoldMachineStep
    (input : GlueFoldMachineState × ℕ) :
    GlueFoldMachineState :=
  let outer := input.1.1.1
  let remaining := input.1.1.2
  let code := input.1.2
  if remaining = 0 then
    input.1
  else
    let next := remaining - 1
    ((outer, next),
      code.gluePair
        (outer + next)
        (outer + remaining + next))

/-- A finite standard TM2 program for one interface-glue state update. -/
noncomputable def glueFoldMachineStepProgram :
    Program (GlueFoldMachineState × ℕ)
      GlueFoldMachineState
      (prodBitEncoding glueFoldMachineStateEncoding
        natBitEncoding)
      glueFoldMachineStateEncoding := by
  let state :=
    projectFirst glueFoldMachineStateEncoding natBitEncoding
  let counts :=
    (projectFirst
      (prodBitEncoding natBitEncoding natBitEncoding)
      bitEncoding).comp state
  let code :=
    (projectSecond
      (prodBitEncoding natBitEncoding natBitEncoding)
      bitEncoding).comp state
  let outer :=
    (projectFirst natBitEncoding natBitEncoding).comp
      counts
  let remaining :=
    (projectSecond natBitEncoding natBitEncoding).comp
      counts
  let next :=
    subtract.comp
      (remaining.fanout
        (constant _ natBitEncoding 1))
  let firstBoundary :=
    add.comp (outer.fanout next)
  let secondBoundary :=
    add.comp
      ((add.comp (outer.fanout remaining)).fanout next)
  let glued :=
    gluePairProgram.comp
      (code.fanout
        (firstBoundary.fanout secondBoundary))
  let candidate :=
    (outer.fanout next).fanout glued
  let positive :=
    lessThan.comp
      ((constant _ natBitEncoding 0).fanout
        remaining)
  exact
    ((selectByBool glueFoldMachineStateEncoding).comp
      (positive.fanout (candidate.fanout state))).transport
        glueFoldMachineStep
        (fun input => by
          rcases input with ⟨⟨⟨o, n⟩, c⟩, entry⟩
          by_cases hn : n = 0
          · simp [glueFoldMachineStep, state, counts,
              code, outer, remaining, next,
              firstBoundary, secondBoundary,
              glued, candidate, positive, hn]
          · have hpositive : 0 < n := Nat.pos_of_ne_zero hn
            simp [glueFoldMachineStep, state, counts,
              code, outer, remaining, next,
              firstBoundary, secondBoundary,
              glued, candidate, positive,
              hn, hpositive]; rfl)

@[simp]
theorem glueFoldMachineStepProgram_run
    (state : GlueFoldMachineState)
    (entry : ℕ) :
    glueFoldMachineStepProgram.run
        (state, entry) =
      glueFoldMachineStep (state, entry) :=
  rfl

/-- Any physical driver with at least the requested number of entries
executes precisely the specified interface fold; extra entries leave the
completed state untouched. -/
theorem glueFoldMachineStep_full
    (outer remaining : ℕ)
    (code : RawShapeCode)
    (entries : List ℕ)
    (henough : remaining ≤ entries.length) :
    Undec.Core.Holant.Complexity.TM2ThreadedListFold.stateAfter
        glueFoldMachineStep
        ((outer, remaining), code) entries =
      ((outer, 0),
        glueInterface outer remaining code) := by
  induction remaining generalizing code entries with
  | zero =>
      induction entries with
      | nil =>
          rfl
      | cons entry rest induction =>
          change
            Undec.Core.Holant.Complexity.TM2ThreadedListFold.stateAfter
                glueFoldMachineStep
                (glueFoldMachineStep
                  (((outer, 0), code), entry)) rest =
              ((outer, 0), glueInterface outer 0 code)
          simpa [glueFoldMachineStep] using induction
  | succ n induction =>
      cases entries with
      | nil =>
          simp at henough
      | cons entry rest =>
          have hrest : n ≤ rest.length := by
            simpa using henough
          let nextCode :=
            code.gluePair
              (outer + n)
              (outer + (n + 1) + n)
          have hstep := induction nextCode rest hrest
          change
            Undec.Core.Holant.Complexity.TM2ThreadedListFold.stateAfter
                glueFoldMachineStep
                (glueFoldMachineStep
                  (((outer, n + 1), code), entry)) rest =
              ((outer, 0),
                glueInterface outer (n + 1) code)
          simpa [glueFoldMachineStep, glueInterface_succ,
            nextCode] using hstep

end Undec.Core.Holant.Diagram.RawShapeCode
