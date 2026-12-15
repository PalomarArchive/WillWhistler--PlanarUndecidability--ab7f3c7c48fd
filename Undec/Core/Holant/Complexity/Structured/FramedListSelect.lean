module

public import Undec.Core.Holant.Complexity.Structured.Basic
public import Undec.Core.Holant.Complexity.Structured.Option
public import Undec.Core.Holant.Complexity.Structured.Product
public import Undec.Core.Holant.Complexity.TM2.FramedListSelectErase

/-!
# Structured framed-list selection

This file registers the one-pass select/erase machine and derives two
smaller public interfaces by audited structured composition:

* optional indexed selection; and
* total indexed selection with one fixed default value.

The derived programs deliberately reuse the select/erase machine.  Their
composition chain is visible in the definitions, making the standard-bit
claim easy to audit without introducing another list parser.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.Structured

/-- Select an optional element and erase its position when it exists. -/
noncomputable def selectEraseFramedList
    {α : Type}
    (encoding : BitEncoding α) :
    Program
      (ℕ × List α)
      (Option α × List α)
      (TM2FramedListSelectErase.inputEncoding encoding)
      (TM2FramedListSelectErase.outputEncoding encoding) where
  run := TM2FramedListSelectErase.selectEraseValues
  outputSize :=
    TM2FramedListSelectErase.selectErase_polynomialOutputSize
      encoding
  polytime :=
    TM2FramedListSelectErase.selectErase_polytime
      encoding

@[simp]
theorem selectEraseFramedList_run
    {α : Type}
    (encoding : BitEncoding α)
    (index : ℕ)
    (values : List α) :
    (selectEraseFramedList encoding).run
        (index, values) =
      (values[index]?, values.eraseIdx index) :=
  rfl

/-- Optional indexed selection, derived by projecting the first component
of the select/erase result. -/
noncomputable def selectOptionalFramedList
    {α : Type}
    (encoding : BitEncoding α) :
    Program
      (ℕ × List α)
      (Option α)
      (TM2FramedListSelectErase.inputEncoding encoding)
      (optionBitEncoding encoding) :=
  ((projectFirst
      (optionBitEncoding encoding)
      (listBitEncoding encoding)).comp
    (selectEraseFramedList encoding)).transport
      (fun input => input.2[input.1]?)
      (fun input => by
        rcases input with ⟨index, values⟩
        rfl)

@[simp]
theorem selectOptionalFramedList_run
    {α : Type}
    (encoding : BitEncoding α)
    (index : ℕ)
    (values : List α) :
    (selectOptionalFramedList encoding).run
        (index, values) =
      values[index]? :=
  rfl

/-- Total indexed selection with a fixed default for an out-of-range
index. -/
noncomputable def selectFramedListGetD
    {α : Type}
    (encoding : BitEncoding α)
    (default : α) :
    Program
      (ℕ × List α)
      α
      (TM2FramedListSelectErase.inputEncoding encoding)
      encoding :=
  ((optionGetD encoding default).comp
    (selectOptionalFramedList encoding)).transport
      (fun input => input.2[input.1]?.getD default)
      (fun input => by
        rcases input with ⟨index, values⟩
        rfl)

@[simp]
theorem selectFramedListGetD_run
    {α : Type}
    (encoding : BitEncoding α)
    (default : α)
    (index : ℕ)
    (values : List α) :
    (selectFramedListGetD encoding default).run
        (index, values) =
      values[index]?.getD default :=
  rfl

end Undec.Core.Holant.Complexity.Structured
