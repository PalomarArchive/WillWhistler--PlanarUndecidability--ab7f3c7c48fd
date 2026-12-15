module

public import Undec.Core.Holant.Reduction.StructuredFiniteQueryComposition
public import Undec.Core.Holant.Reduction.StructuredFiniteQueryQueryProgram

/-!
# Bit-costed finite-query reductions and their composition

A structured reduction carries complete standard two-tape bit-machine
programs for its ordered query list and recovery map. The programs
include polynomial output-size certificates. Composition uses the
framed-list scheduler and answer splitter, so no separate query or
recovery machine is assumed for the composite.
-/

@[expose] public section

namespace Undec.Core.Holant.Reduction.Exact

open Undec.Core.Holant.Complexity.Structured

noncomputable section

/-- A finite-query reduction with concrete polynomial-time programs
for both stages under explicitly supplied bit encodings. -/
structure StructuredFiniteQuery
    {Source Target SourceValue TargetValue : Type}
    (sourceEncoding : BitEncoding Source)
    (targetEncoding : BitEncoding Target)
    (sourceValueEncoding : BitEncoding SourceValue)
    (targetValueEncoding : BitEncoding TargetValue)
    (source : Source → SourceValue)
    (target : Target → TargetValue)
    extends FiniteQuery source target where
  queryProgram : Program Source (List Target)
    sourceEncoding (listBitEncoding targetEncoding)
  recoveryProgram : Program (Source × List TargetValue) SourceValue
    (prodBitEncoding sourceEncoding
      (listBitEncoding targetValueEncoding)) sourceValueEncoding
  queryProgram_run : ∀ input,
    queryProgram.run input = queries input
  recoveryProgram_run : ∀ input,
    recoveryProgram.run input = recover input.1 input.2

namespace StructuredFiniteQuery

variable {Source Middle Last SourceValue MiddleValue LastValue : Type}
variable {sourceEncoding : BitEncoding Source}
variable {middleEncoding : BitEncoding Middle}
variable {lastEncoding : BitEncoding Last}
variable {sourceValueEncoding : BitEncoding SourceValue}
variable {middleValueEncoding : BitEncoding MiddleValue}
variable {lastValueEncoding : BitEncoding LastValue}
variable {source : Source → SourceValue}
variable {middle : Middle → MiddleValue}
variable {last : Last → LastValue}

/-- Full costed composition. Both output transcripts and the recovery
map have standard polynomial-time bit-machine witnesses constructed
from the stage programs. -/
noncomputable def comp
    (second : StructuredFiniteQuery middleEncoding lastEncoding
      middleValueEncoding lastValueEncoding middle last)
    (initial : StructuredFiniteQuery sourceEncoding middleEncoding
      sourceValueEncoding middleValueEncoding source middle) :
    StructuredFiniteQuery sourceEncoding lastEncoding
      sourceValueEncoding lastValueEncoding source last where
  toFiniteQuery := second.toFiniteQuery.comp initial.toFiniteQuery
  queryProgram := structuredComposedQueryProgram
    sourceEncoding middleEncoding lastEncoding
    initial.toFiniteQuery second.toFiniteQuery
    initial.queryProgram second.queryProgram
    initial.queryProgram_run second.queryProgram_run
  recoveryProgram := structuredComposedRecoveryProgram
    sourceEncoding middleEncoding lastEncoding
    sourceValueEncoding middleValueEncoding lastValueEncoding
    initial.toFiniteQuery second.toFiniteQuery
    initial.queryProgram second.queryProgram
    initial.recoveryProgram second.recoveryProgram
    initial.queryProgram_run second.queryProgram_run
    initial.recoveryProgram_run second.recoveryProgram_run
  queryProgram_run input := by
    exact structuredComposedQueryProgram_run
      sourceEncoding middleEncoding lastEncoding
      initial.toFiniteQuery second.toFiniteQuery
      initial.queryProgram second.queryProgram
      initial.queryProgram_run second.queryProgram_run input
  recoveryProgram_run input := rfl

@[simp] theorem comp_queries
    (second : StructuredFiniteQuery middleEncoding lastEncoding
      middleValueEncoding lastValueEncoding middle last)
    (initial : StructuredFiniteQuery sourceEncoding middleEncoding
      sourceValueEncoding middleValueEncoding source middle)
    (input : Source) :
    (second.comp initial).queries input =
      (initial.queries input).flatMap second.queries := rfl

end StructuredFiniteQuery

end

end Undec.Core.Holant.Reduction.Exact
