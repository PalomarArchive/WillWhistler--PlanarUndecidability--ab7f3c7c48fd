module

public import Undec.Core.Holant.Complexity.Structured.ProductRouting
public import Undec.Core.Holant.Reduction.Basic

/-!
# Structured exact reductions

The semantic reduction records in `Undec.Core.Holant.Reduction.Basic` deliberately keep
their polynomial-time interface small.  Long reduction chains additionally
need the polynomial output-size evidence consumed at every composition
boundary.  This file packages exact reductions around
`Complexity.Structured.Program`, which carries both facts.

`ProgramParsimonious` is the proof-producing currency for exact
value-preserving reductions.  `ProgramRecovery` gives both the instance
compiler and the recovery map as structured standard-bit programs.  Its
recovery input always uses the project's canonical self-delimiting product
encoding.  The latter choice makes arbitrary recovery chains composable
without hidden pairing conventions.
-/

@[expose] public section

namespace Undec.Core.Holant.Reduction.Exact

open Undec.Core.Holant.Complexity

/-- A parsimonious reduction whose transformation is a structured
standard-bit program. -/
structure ProgramParsimonious
    {Source Target Value : Type}
    (sourceEncoding : BitEncoding Source)
    (targetEncoding : BitEncoding Target)
    (source : Source → Value)
    (target : Target → Value) where
  /-- Proof-carrying target-instance compiler. -/
  transformProgram :
    Structured.Program
      Source Target sourceEncoding targetEncoding
  /-- Exact preservation of the evaluated value. -/
  correct :
    ∀ input,
      target (transformProgram.run input) =
        source input

namespace ProgramParsimonious

/-- Forget bundled output growth while retaining the standard-bit
polynomial-time parsimonious endpoint. -/
def toPolytimeParsimonious
    {Source Target Value : Type}
    {sourceEncoding : BitEncoding Source}
    {targetEncoding : BitEncoding Target}
    {source : Source → Value}
    {target : Target → Value}
    (reduction :
      ProgramParsimonious
        sourceEncoding targetEncoding source target) :
    PolytimeParsimonious
      sourceEncoding targetEncoding source target where
  transform := reduction.transformProgram.run
  correct := reduction.correct
  polytime := reduction.transformProgram.polytime

/-- Structured identity parsimonious reduction. -/
def identity
    {Input Value : Type}
    (encoding : BitEncoding Input)
    (problem : Input → Value) :
    ProgramParsimonious encoding encoding problem problem where
  transformProgram :=
    Structured.Program.identity encoding
  correct := fun _ => rfl

/-- Structured parsimonious reductions compose without a separate size
side-condition: the first program already bundles it. -/
def comp
    {First Middle Last Value : Type}
    {firstEncoding : BitEncoding First}
    {middleEncoding : BitEncoding Middle}
    {lastEncoding : BitEncoding Last}
    {first : First → Value}
    {middle : Middle → Value}
    {last : Last → Value}
    (second :
      ProgramParsimonious
        middleEncoding lastEncoding middle last)
    (initial :
      ProgramParsimonious
        firstEncoding middleEncoding first middle) :
    ProgramParsimonious
      firstEncoding lastEncoding first last where
  transformProgram :=
    second.transformProgram.comp
      initial.transformProgram
  correct input :=
    (second.correct
      (initial.transformProgram.run input)).trans
        (initial.correct input)

@[simp]
theorem comp_transformProgram_run
    {First Middle Last Value : Type}
    {firstEncoding : BitEncoding First}
    {middleEncoding : BitEncoding Middle}
    {lastEncoding : BitEncoding Last}
    {first : First → Value}
    {middle : Middle → Value}
    {last : Last → Value}
    (second :
      ProgramParsimonious
        middleEncoding lastEncoding middle last)
    (initial :
      ProgramParsimonious
        firstEncoding middleEncoding first middle)
    (input : First) :
    (second.comp initial).transformProgram.run input =
      second.transformProgram.run
        (initial.transformProgram.run input) :=
  rfl

end ProgramParsimonious

/-- A recoverable exact reduction with structured programs for both the
instance transformation and value recovery. -/
structure ProgramRecovery
    {Source Target SourceValue TargetValue : Type}
    (sourceEncoding : BitEncoding Source)
    (targetEncoding : BitEncoding Target)
    (sourceValueEncoding : BitEncoding SourceValue)
    (targetValueEncoding : BitEncoding TargetValue)
    (source : Source → SourceValue)
    (target : Target → TargetValue) where
  /-- Proof-carrying target-instance compiler. -/
  transformProgram :
    Structured.Program
      Source Target sourceEncoding targetEncoding
  /-- Proof-carrying recovery algorithm.  Its input is the source instance
  paired with the target value. -/
  recoverProgram :
    Structured.Program
      (Source × TargetValue) SourceValue
      (prodBitEncoding
        sourceEncoding targetValueEncoding)
      sourceValueEncoding
  /-- Exact recovery equation. -/
  correct :
    ∀ input,
      recoverProgram.run
          (input,
            target (transformProgram.run input)) =
        source input

namespace ProgramRecovery

/-- Forget bundled output growth while retaining the standard-bit
polynomial-time recovery endpoint. -/
def toPolytimeRecovery
    {Source Target SourceValue TargetValue : Type}
    {sourceEncoding : BitEncoding Source}
    {targetEncoding : BitEncoding Target}
    {sourceValueEncoding : BitEncoding SourceValue}
    {targetValueEncoding : BitEncoding TargetValue}
    {source : Source → SourceValue}
    {target : Target → TargetValue}
    (reduction :
      ProgramRecovery
        sourceEncoding targetEncoding
        sourceValueEncoding targetValueEncoding
        source target) :
    PolytimeRecovery
      sourceEncoding
      targetEncoding
      (prodBitEncoding
        sourceEncoding targetValueEncoding)
      sourceValueEncoding
      source target where
  transform := reduction.transformProgram.run
  recover := reduction.recoverProgram.run
  correct := reduction.correct
  transform_polytime :=
    reduction.transformProgram.polytime
  recover_polytime :=
    reduction.recoverProgram.polytime

/-- A structured parsimonious reduction is a structured recovery reduction
whose recovery program projects the returned target value. -/
noncomputable def ofParsimonious
    {Source Target Value : Type}
    {sourceEncoding : BitEncoding Source}
    {targetEncoding : BitEncoding Target}
    (valueEncoding : BitEncoding Value)
    {source : Source → Value}
    {target : Target → Value}
    (reduction :
      ProgramParsimonious
        sourceEncoding targetEncoding source target) :
    ProgramRecovery
      sourceEncoding targetEncoding
      valueEncoding valueEncoding
      source target where
  transformProgram :=
    reduction.transformProgram
  recoverProgram :=
    Structured.projectSecond
      sourceEncoding valueEncoding
  correct input :=
    reduction.correct input

/-- Structured identity recovery reduction.  Recovery simply projects the
returned value from the canonical source-instance/value pair. -/
noncomputable def identity
    {Input Value : Type}
    (inputEncoding : BitEncoding Input)
    (valueEncoding : BitEncoding Value)
    (problem : Input → Value) :
    ProgramRecovery
      inputEncoding inputEncoding
      valueEncoding valueEncoding
      problem problem :=
  ofParsimonious valueEncoding
    (ProgramParsimonious.identity
      inputEncoding problem)

/-- Structured recovery reductions compose.  The recovery program retains
the original source instance, recovers the intermediate value from the
second reduction, and then invokes the first recovery algorithm. -/
noncomputable def comp
    {First Middle Last FirstValue MiddleValue LastValue : Type}
    {firstEncoding : BitEncoding First}
    {middleEncoding : BitEncoding Middle}
    {lastEncoding : BitEncoding Last}
    {firstValueEncoding : BitEncoding FirstValue}
    {middleValueEncoding : BitEncoding MiddleValue}
    {lastValueEncoding : BitEncoding LastValue}
    {first : First → FirstValue}
    {middle : Middle → MiddleValue}
    {last : Last → LastValue}
    (second :
      ProgramRecovery
        middleEncoding lastEncoding
        middleValueEncoding lastValueEncoding
        middle last)
    (initial :
      ProgramRecovery
        firstEncoding middleEncoding
        firstValueEncoding middleValueEncoding
        first middle) :
    ProgramRecovery
      firstEncoding lastEncoding
      firstValueEncoding lastValueEncoding
      first last where
  transformProgram :=
    second.transformProgram.comp
      initial.transformProgram
  recoverProgram := by
    let retainFirst :=
      Structured.projectFirst
        firstEncoding lastValueEncoding
    let compileMiddleWithLast :=
      initial.transformProgram.mapFirst
        lastValueEncoding
    let recoverMiddle :=
      second.recoverProgram.comp
        compileMiddleWithLast
    exact
      initial.recoverProgram.comp
        (retainFirst.fanout recoverMiddle)
  correct input := by
    change
      initial.recoverProgram.run
          (input,
            second.recoverProgram.run
              (initial.transformProgram.run input,
                last
                  (second.transformProgram.run
                    (initial.transformProgram.run input)))) =
        first input
    rw [second.correct, initial.correct]

/-- Postcompose a structured recovery reduction by a structured
parsimonious target compiler. -/
noncomputable def postcomposeParsimonious
    {Source Middle Last SourceValue TargetValue : Type}
    {sourceEncoding : BitEncoding Source}
    {middleEncoding : BitEncoding Middle}
    {lastEncoding : BitEncoding Last}
    {sourceValueEncoding : BitEncoding SourceValue}
    {targetValueEncoding : BitEncoding TargetValue}
    {source : Source → SourceValue}
    {middle : Middle → TargetValue}
    {last : Last → TargetValue}
    (second :
      ProgramParsimonious
        middleEncoding lastEncoding middle last)
    (initial :
      ProgramRecovery
        sourceEncoding middleEncoding
        sourceValueEncoding targetValueEncoding
        source middle) :
    ProgramRecovery
      sourceEncoding lastEncoding
      sourceValueEncoding targetValueEncoding
      source last :=
  (ofParsimonious targetValueEncoding second).comp initial

/-- Precompose a structured recovery reduction by a structured
parsimonious source compiler. -/
noncomputable def precomposeParsimonious
    {First Middle Target SourceValue TargetValue : Type}
    {firstEncoding : BitEncoding First}
    {middleEncoding : BitEncoding Middle}
    {targetEncoding : BitEncoding Target}
    {sourceValueEncoding : BitEncoding SourceValue}
    {targetValueEncoding : BitEncoding TargetValue}
    {first : First → SourceValue}
    {middle : Middle → SourceValue}
    {target : Target → TargetValue}
    (second :
      ProgramRecovery
        middleEncoding targetEncoding
        sourceValueEncoding targetValueEncoding
        middle target)
    (initial :
      ProgramParsimonious
        firstEncoding middleEncoding first middle) :
    ProgramRecovery
      firstEncoding targetEncoding
      sourceValueEncoding targetValueEncoding
      first target :=
  second.comp
    (ofParsimonious sourceValueEncoding initial)

end ProgramRecovery

end Undec.Core.Holant.Reduction.Exact
