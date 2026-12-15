module

public import Undec.Core.Holant.Complexity.TM2.BinaryDisjointRecord.ClientStacks

/-!
# Selected table-client stack families for disjoint union

This module isolates the two nested table leaves used only by the final
port-tail phase: retained flag offset over a table, and opaque append of two
encoded tables.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2BinaryDisjointRecord

open Turing

noncomputable section

local instance tableClientStacksInnerKDecidableEq :
    DecidableEq inner.K :=
  inner.kDecidableEq

/-! ## Nested table-offset leaf -/

def tableOffsetInputSymbols (bits : List Bool) :
    List (tableOffsetAux.tm.Γ tableOffsetAux.tm.k₀) :=
  bits.map tableOffsetAux.inputAlphabet.invFun

def tableOffsetInitInnerStacks (bits : List Bool) :
    ∀ stack : inner.K,
      List (inner.Γ stack) :=
  TM2Composition.Layout.liftFirstStacks
    arithmeticAux appendAux
    (TM2Composition.Layout.liftSecondStacks
      scalarAttachmentAux rowTableOffsetAux
      (TM2Composition.Layout.liftSecondStacks
        rowOffsetAux tableOffsetAux
        (Turing.initList tableOffsetAux.tm
          (tableOffsetInputSymbols bits)).stk))

@[simp]
theorem tableOffsetInitInnerStacks_input
    (bits : List Bool) :
    tableOffsetInitInnerStacks bits
        tableOffsetInputStack =
      tableOffsetInputSymbols bits := by
  simp [tableOffsetInitInnerStacks,
    tableOffsetInputStack, tableOffsetInputSymbols,
    Turing.initList,
    TM2Composition.Layout.liftFirstStacks,
    TM2Composition.Layout.liftSecondStacks]

@[simp]
theorem tableOffsetInitInnerStacks_nil :
    tableOffsetInitInnerStacks [] =
      emptyInnerStacks := by
  funext stack
  rcases stack with stack | stack
  · rcases stack with stack | stack
    · simp [tableOffsetInitInnerStacks,
        emptyInnerStacks,
        TM2Composition.Layout.liftFirstStacks,
        TM2Composition.Layout.liftSecondStacks]
    · rcases stack with stack | stack
      · rcases stack with stack | stack
        · simp [tableOffsetInitInnerStacks,
            emptyInnerStacks,
            TM2Composition.Layout.liftFirstStacks,
            TM2Composition.Layout.liftSecondStacks]
        · rcases stack with stack | stack
          · by_cases h :
                stack = tableOffsetAux.tm.k₀
            · subst stack
              simp [tableOffsetInitInnerStacks,
                emptyInnerStacks,
                tableOffsetInputSymbols,
                Turing.initList,
                TM2Composition.Layout.liftFirstStacks,
                TM2Composition.Layout.liftSecondStacks]
            · simp [tableOffsetInitInnerStacks,
                emptyInnerStacks,
                tableOffsetInputSymbols,
                Turing.initList,
                TM2Composition.Layout.liftFirstStacks,
                TM2Composition.Layout.liftSecondStacks,
                h]
          · simp [tableOffsetInitInnerStacks,
              emptyInnerStacks,
              TM2Composition.Layout.liftFirstStacks,
              TM2Composition.Layout.liftSecondStacks]
      · simp [tableOffsetInitInnerStacks,
          emptyInnerStacks,
          TM2Composition.Layout.liftFirstStacks,
          TM2Composition.Layout.liftSecondStacks]
  · simp [tableOffsetInitInnerStacks,
      emptyInnerStacks,
      TM2Composition.Layout.liftFirstStacks]

@[simp]
theorem tableOffsetInitInnerStacks_update
    (source target : List Bool) :
    Function.update
        (tableOffsetInitInnerStacks source)
        tableOffsetInputStack
        (tableOffsetInputSymbols target) =
      tableOffsetInitInnerStacks target := by
  have base :
      Function.update
          (Turing.initList tableOffsetAux.tm
            (tableOffsetInputSymbols source)).stk
          tableOffsetAux.tm.k₀
          (tableOffsetInputSymbols target) =
        (Turing.initList tableOffsetAux.tm
          (tableOffsetInputSymbols target)).stk := by
    funext stack
    by_cases h : stack = tableOffsetAux.tm.k₀
    · subst stack
      simp [Turing.initList, tableOffsetInputSymbols]
    · simp [Turing.initList,
        tableOffsetInputSymbols, h]
  unfold tableOffsetInitInnerStacks
    tableOffsetInputStack
  rw [←
    TM2Composition.Layout.liftFirstStacks_update
      arithmeticAux appendAux]
  rw [←
    TM2Composition.Layout.liftSecondStacks_update
      scalarAttachmentAux rowTableOffsetAux]
  rw [←
    TM2Composition.Layout.liftSecondStacks_update
      rowOffsetAux tableOffsetAux]
  rw [base]

@[simp]
theorem tableOffsetInitInnerStacks_push
    (bit : Bool) (bits : List Bool) :
    Function.update
        (tableOffsetInitInnerStacks bits)
        tableOffsetInputStack
        (tableOffsetAux.inputAlphabet.invFun bit ::
          tableOffsetInputSymbols bits) =
      tableOffsetInitInnerStacks
        (bit :: bits) := by
  simpa [tableOffsetInputSymbols] using
    tableOffsetInitInnerStacks_update bits
      (bit :: bits)

@[simp]
theorem tableOffsetInitInnerStacks_push_two
    (first second : Bool) (bits : List Bool) :
    Function.update
        (tableOffsetInitInnerStacks bits)
        tableOffsetInputStack
        (tableOffsetAux.inputAlphabet.invFun first ::
          tableOffsetAux.inputAlphabet.invFun second ::
          tableOffsetInputSymbols bits) =
      tableOffsetInitInnerStacks
        (first :: second :: bits) := by
  simpa [tableOffsetInputSymbols] using
    tableOffsetInitInnerStacks_update bits
      (first :: second :: bits)

def tableOffsetOutputSymbols (bits : List Bool) :
    List (tableOffsetAux.tm.Γ tableOffsetAux.tm.k₁) :=
  bits.map tableOffsetAux.outputAlphabet.invFun

@[simp]
theorem tableOffsetOutputSymbols_nil :
    tableOffsetOutputSymbols [] = [] :=
  rfl

@[simp]
theorem tableOffsetOutputSymbols_cons
    (bit : Bool) (bits : List Bool) :
    tableOffsetOutputSymbols (bit :: bits) =
      tableOffsetAux.outputAlphabet.invFun bit ::
        tableOffsetOutputSymbols bits :=
  rfl

def tableOffsetReturnInnerStacks (bits : List Bool) :
    ∀ stack : inner.K,
      List (inner.Γ stack) :=
  TM2Composition.Layout.liftFirstStacks
    arithmeticAux appendAux
    (TM2Composition.Layout.liftSecondStacks
      scalarAttachmentAux rowTableOffsetAux
      (TM2Composition.Layout.liftSecondStacks
        rowOffsetAux tableOffsetAux
        (Turing.haltList tableOffsetAux.tm
          (tableOffsetOutputSymbols bits)).stk))

@[simp]
theorem tableOffsetReturnInnerStacks_output
    (bits : List Bool) :
    tableOffsetReturnInnerStacks bits
        tableOffsetOutputStack =
      tableOffsetOutputSymbols bits := by
  simp [tableOffsetReturnInnerStacks,
    tableOffsetOutputStack, tableOffsetOutputSymbols,
    Turing.haltList,
    TM2Composition.Layout.liftFirstStacks,
    TM2Composition.Layout.liftSecondStacks]

@[simp]
theorem tableOffsetReturnInnerStacks_nil :
    tableOffsetReturnInnerStacks [] =
      emptyInnerStacks := by
  funext stack
  rcases stack with stack | stack
  · rcases stack with stack | stack
    · simp [tableOffsetReturnInnerStacks,
        emptyInnerStacks,
        TM2Composition.Layout.liftFirstStacks,
        TM2Composition.Layout.liftSecondStacks]
    · rcases stack with stack | stack
      · rcases stack with stack | stack
        · simp [tableOffsetReturnInnerStacks,
            emptyInnerStacks,
            TM2Composition.Layout.liftFirstStacks,
            TM2Composition.Layout.liftSecondStacks]
        · rcases stack with stack | stack
          · by_cases h :
                stack = tableOffsetAux.tm.k₁
            · subst stack
              simp [tableOffsetReturnInnerStacks,
                emptyInnerStacks,
                tableOffsetOutputSymbols,
                Turing.haltList,
                TM2Composition.Layout.liftFirstStacks,
                TM2Composition.Layout.liftSecondStacks]
            · simp [tableOffsetReturnInnerStacks,
                emptyInnerStacks,
                tableOffsetOutputSymbols,
                Turing.haltList,
                TM2Composition.Layout.liftFirstStacks,
                TM2Composition.Layout.liftSecondStacks,
                h]
          · simp [tableOffsetReturnInnerStacks,
              emptyInnerStacks,
              TM2Composition.Layout.liftFirstStacks,
              TM2Composition.Layout.liftSecondStacks]
      · simp [tableOffsetReturnInnerStacks,
          emptyInnerStacks,
          TM2Composition.Layout.liftFirstStacks,
          TM2Composition.Layout.liftSecondStacks]
  · simp [tableOffsetReturnInnerStacks,
      emptyInnerStacks,
      TM2Composition.Layout.liftFirstStacks]

@[simp]
theorem tableOffsetReturnInnerStacks_update
    (source target : List Bool) :
    Function.update
        (tableOffsetReturnInnerStacks source)
        tableOffsetOutputStack
        (tableOffsetOutputSymbols target) =
      tableOffsetReturnInnerStacks target := by
  have base :
      Function.update
          (Turing.haltList tableOffsetAux.tm
            (tableOffsetOutputSymbols source)).stk
          tableOffsetAux.tm.k₁
          (tableOffsetOutputSymbols target) =
        (Turing.haltList tableOffsetAux.tm
          (tableOffsetOutputSymbols target)).stk := by
    funext stack
    by_cases h : stack = tableOffsetAux.tm.k₁
    · subst stack
      simp [Turing.haltList, tableOffsetOutputSymbols]
    · simp [Turing.haltList,
        tableOffsetOutputSymbols, h]
  unfold tableOffsetReturnInnerStacks
    tableOffsetOutputStack
  rw [←
    TM2Composition.Layout.liftFirstStacks_update
      arithmeticAux appendAux]
  rw [←
    TM2Composition.Layout.liftSecondStacks_update
      scalarAttachmentAux rowTableOffsetAux]
  rw [←
    TM2Composition.Layout.liftSecondStacks_update
      rowOffsetAux tableOffsetAux]
  rw [base]

@[simp]
theorem tableOffsetReturnInnerStacks_pop
    (bit : Bool) (bits : List Bool) :
    Function.update
        (tableOffsetReturnInnerStacks (bit :: bits))
        tableOffsetOutputStack
        (tableOffsetOutputSymbols bits) =
      tableOffsetReturnInnerStacks bits :=
  tableOffsetReturnInnerStacks_update
    (bit :: bits) bits

/-! ## Port-table append leaf -/

def tableAppendInputSymbols (bits : List Bool) :
    List (tableAppendAux.tm.Γ tableAppendAux.tm.k₀) :=
  bits.map tableAppendAux.inputAlphabet.invFun

def tableAppendInitInnerStacks (bits : List Bool) :
    ∀ stack : inner.K,
      List (inner.Γ stack) :=
  TM2Composition.Layout.liftSecondStacks
    arithmeticAux appendAux
    (TM2Composition.Layout.liftSecondStacks
      rowAppendAux tableAppendAux
      (Turing.initList tableAppendAux.tm
        (tableAppendInputSymbols bits)).stk)

@[simp]
theorem tableAppendInitInnerStacks_input
    (bits : List Bool) :
    tableAppendInitInnerStacks bits
        tableAppendInputStack =
      tableAppendInputSymbols bits := by
  simp [tableAppendInitInnerStacks,
    tableAppendInputStack, tableAppendInputSymbols,
    Turing.initList,
    TM2Composition.Layout.liftSecondStacks]

@[simp]
theorem tableAppendInitInnerStacks_nil :
    tableAppendInitInnerStacks [] =
      emptyInnerStacks := by
  funext stack
  rcases stack with stack | stack
  · simp [tableAppendInitInnerStacks,
      emptyInnerStacks,
      TM2Composition.Layout.liftSecondStacks]
  · rcases stack with stack | stack
    · rcases stack with stack | stack
      · simp [tableAppendInitInnerStacks,
          emptyInnerStacks,
          TM2Composition.Layout.liftSecondStacks]
      · rcases stack with stack | stack
        · by_cases h :
              stack = tableAppendAux.tm.k₀
          · subst stack
            simp [tableAppendInitInnerStacks,
              emptyInnerStacks,
              tableAppendInputSymbols,
              Turing.initList,
              TM2Composition.Layout.liftSecondStacks]
          · simp [tableAppendInitInnerStacks,
              emptyInnerStacks,
              tableAppendInputSymbols,
              Turing.initList,
              TM2Composition.Layout.liftSecondStacks,
              h]
        · simp [tableAppendInitInnerStacks,
            emptyInnerStacks,
            TM2Composition.Layout.liftSecondStacks]
    · simp [tableAppendInitInnerStacks,
        emptyInnerStacks,
        TM2Composition.Layout.liftSecondStacks]

@[simp]
theorem tableAppendInitInnerStacks_update
    (source target : List Bool) :
    Function.update
        (tableAppendInitInnerStacks source)
        tableAppendInputStack
        (tableAppendInputSymbols target) =
      tableAppendInitInnerStacks target := by
  have base :
      Function.update
          (Turing.initList tableAppendAux.tm
            (tableAppendInputSymbols source)).stk
          tableAppendAux.tm.k₀
          (tableAppendInputSymbols target) =
        (Turing.initList tableAppendAux.tm
          (tableAppendInputSymbols target)).stk := by
    funext stack
    by_cases h : stack = tableAppendAux.tm.k₀
    · subst stack
      simp [Turing.initList, tableAppendInputSymbols]
    · simp [Turing.initList,
        tableAppendInputSymbols, h]
  unfold tableAppendInitInnerStacks
    tableAppendInputStack
  rw [←
    TM2Composition.Layout.liftSecondStacks_update
      arithmeticAux appendAux]
  rw [←
    TM2Composition.Layout.liftSecondStacks_update
      rowAppendAux tableAppendAux]
  rw [base]

@[simp]
theorem tableAppendInitInnerStacks_push
    (bit : Bool) (bits : List Bool) :
    Function.update
        (tableAppendInitInnerStacks bits)
        tableAppendInputStack
        (tableAppendAux.inputAlphabet.invFun bit ::
          tableAppendInputSymbols bits) =
      tableAppendInitInnerStacks
        (bit :: bits) := by
  simpa [tableAppendInputSymbols] using
    tableAppendInitInnerStacks_update bits
      (bit :: bits)

@[simp]
theorem tableAppendInitInnerStacks_push_two
    (first second : Bool) (bits : List Bool) :
    Function.update
        (tableAppendInitInnerStacks bits)
        tableAppendInputStack
        (tableAppendAux.inputAlphabet.invFun first ::
          tableAppendAux.inputAlphabet.invFun second ::
          tableAppendInputSymbols bits) =
      tableAppendInitInnerStacks
        (first :: second :: bits) := by
  simpa [tableAppendInputSymbols] using
    tableAppendInitInnerStacks_update bits
      (first :: second :: bits)

def tableAppendOutputSymbols (bits : List Bool) :
    List (tableAppendAux.tm.Γ tableAppendAux.tm.k₁) :=
  bits.map tableAppendAux.outputAlphabet.invFun

@[simp]
theorem tableAppendOutputSymbols_nil :
    tableAppendOutputSymbols [] = [] :=
  rfl

@[simp]
theorem tableAppendOutputSymbols_cons
    (bit : Bool) (bits : List Bool) :
    tableAppendOutputSymbols (bit :: bits) =
      tableAppendAux.outputAlphabet.invFun bit ::
        tableAppendOutputSymbols bits :=
  rfl

def tableAppendReturnInnerStacks (bits : List Bool) :
    ∀ stack : inner.K,
      List (inner.Γ stack) :=
  TM2Composition.Layout.liftSecondStacks
    arithmeticAux appendAux
    (TM2Composition.Layout.liftSecondStacks
      rowAppendAux tableAppendAux
      (Turing.haltList tableAppendAux.tm
        (tableAppendOutputSymbols bits)).stk)

@[simp]
theorem tableAppendReturnInnerStacks_output
    (bits : List Bool) :
    tableAppendReturnInnerStacks bits
        tableAppendOutputStack =
      tableAppendOutputSymbols bits := by
  simp [tableAppendReturnInnerStacks,
    tableAppendOutputStack, tableAppendOutputSymbols,
    Turing.haltList,
    TM2Composition.Layout.liftSecondStacks]

@[simp]
theorem tableAppendReturnInnerStacks_nil :
    tableAppendReturnInnerStacks [] =
      emptyInnerStacks := by
  funext stack
  rcases stack with stack | stack
  · simp [tableAppendReturnInnerStacks,
      emptyInnerStacks,
      TM2Composition.Layout.liftSecondStacks]
  · rcases stack with stack | stack
    · rcases stack with stack | stack
      · simp [tableAppendReturnInnerStacks,
          emptyInnerStacks,
          TM2Composition.Layout.liftSecondStacks]
      · rcases stack with stack | stack
        · by_cases h :
              stack = tableAppendAux.tm.k₁
          · subst stack
            simp [tableAppendReturnInnerStacks,
              emptyInnerStacks,
              tableAppendOutputSymbols,
              Turing.haltList,
              TM2Composition.Layout.liftSecondStacks]
          · simp [tableAppendReturnInnerStacks,
              emptyInnerStacks,
              tableAppendOutputSymbols,
              Turing.haltList,
              TM2Composition.Layout.liftSecondStacks,
              h]
        · simp [tableAppendReturnInnerStacks,
            emptyInnerStacks,
            TM2Composition.Layout.liftSecondStacks]
    · simp [tableAppendReturnInnerStacks,
        emptyInnerStacks,
        TM2Composition.Layout.liftSecondStacks]

@[simp]
theorem tableAppendReturnInnerStacks_update
    (source target : List Bool) :
    Function.update
        (tableAppendReturnInnerStacks source)
        tableAppendOutputStack
        (tableAppendOutputSymbols target) =
      tableAppendReturnInnerStacks target := by
  have base :
      Function.update
          (Turing.haltList tableAppendAux.tm
            (tableAppendOutputSymbols source)).stk
          tableAppendAux.tm.k₁
          (tableAppendOutputSymbols target) =
        (Turing.haltList tableAppendAux.tm
          (tableAppendOutputSymbols target)).stk := by
    funext stack
    by_cases h : stack = tableAppendAux.tm.k₁
    · subst stack
      simp [Turing.haltList, tableAppendOutputSymbols]
    · simp [Turing.haltList,
        tableAppendOutputSymbols, h]
  unfold tableAppendReturnInnerStacks
    tableAppendOutputStack
  rw [←
    TM2Composition.Layout.liftSecondStacks_update
      arithmeticAux appendAux]
  rw [←
    TM2Composition.Layout.liftSecondStacks_update
      rowAppendAux tableAppendAux]
  rw [base]

@[simp]
theorem tableAppendReturnInnerStacks_pop
    (bit : Bool) (bits : List Bool) :
    Function.update
        (tableAppendReturnInnerStacks (bit :: bits))
        tableAppendOutputStack
        (tableAppendOutputSymbols bits) =
      tableAppendReturnInnerStacks bits :=
  tableAppendReturnInnerStacks_update
    (bit :: bits) bits

end

end Undec.Core.Holant.Complexity.TM2BinaryDisjointRecord
