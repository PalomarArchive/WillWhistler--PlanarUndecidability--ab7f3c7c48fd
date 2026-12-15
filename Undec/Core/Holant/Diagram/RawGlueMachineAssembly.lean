module

public import Undec.Core.Holant.Diagram.RawGlueMachineFields
public import Undec.Core.Holant.Complexity.Structured.FramedListAppend
public import Undec.Core.Holant.Complexity.Structured.FramedListSingleton
public import Undec.Core.Holant.Complexity.Structured.RawPairGlueRows

/-!
# Finite assembly of raw shape-record rows

An output raw record has eight fixed framed rows followed by the port-table
suffix.  These helpers use only finite singleton, product-routing, and list
append machines to prepend fields.  Their exact run theorems support the
field-by-field audit of the complete pair-glue router.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.RawShapeCode

open Undec.Core.Holant.Complexity.Structured

local notation "natRowEncoding" => listBitEncoding natBitEncoding
local notation "rawRowsEncoding" => listBitEncoding natRowEncoding

/-- Prepend one framed natural-number row to a framed row list. -/
noncomputable def prependNaturalOuterRowProgram :
    Program
      (List ℕ × List (List ℕ))
      (List (List ℕ))
      (prodBitEncoding natRowEncoding rawRowsEncoding)
      rawRowsEncoding :=
  ((appendFramedList natRowEncoding).comp
    ((singletonFramedList natRowEncoding).mapFirst
      rawRowsEncoding)).transport
        (fun input => input.1 :: input.2)
        (fun input => by
          rcases input with ⟨row, tail⟩
          rfl)

@[simp]
theorem prependNaturalOuterRowProgram_run
    (row : List ℕ) (tail : List (List ℕ)) :
    prependNaturalOuterRowProgram.run (row, tail) =
      row :: tail :=
  rfl

/-- Prepend an independently computed framed row to an independently
computed framed row-list tail, sharing the same encoded input. -/
noncomputable def prependNaturalFieldProgram
    {Input : Type}
    {inputEncoding : BitEncoding Input}
    (row : Program Input (List ℕ)
      inputEncoding natRowEncoding)
    (tail : Program Input (List (List ℕ))
      inputEncoding rawRowsEncoding) :
    Program Input (List (List ℕ))
      inputEncoding rawRowsEncoding :=
  prependNaturalOuterRowProgram.comp
    (row.fanout tail)

@[simp]
theorem prependNaturalFieldProgram_run
    {Input : Type}
    {inputEncoding : BitEncoding Input}
    (row : Program Input (List ℕ)
      inputEncoding natRowEncoding)
    (tail : Program Input (List (List ℕ))
      inputEncoding rawRowsEncoding)
    (input : Input) :
    (prependNaturalFieldProgram row tail).run input =
      row.run input :: tail.run input :=
  rfl

/-- Frame one computed natural scalar as a singleton record row. -/
noncomputable def naturalScalarFieldProgram
    {Input : Type}
    {inputEncoding : BitEncoding Input}
    (scalar : Program Input ℕ
      inputEncoding natBitEncoding) :
    Program Input (List ℕ)
      inputEncoding natRowEncoding :=
  (singletonFramedList natBitEncoding).comp scalar

@[simp]
theorem naturalScalarFieldProgram_run
    {Input : Type}
    {inputEncoding : BitEncoding Input}
    (scalar : Program Input ℕ
      inputEncoding natBitEncoding)
    (input : Input) :
    (naturalScalarFieldProgram scalar).run input =
      [scalar.run input] :=
  rfl

end Undec.Core.Holant.Diagram.RawShapeCode
