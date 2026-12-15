module

public import Undec.Core.Holant.Complexity.TM2.BinaryDisjointRecord.FirstRecord

/-!
# Selected client stack families for disjoint union

This module isolates the dependent-stack bookkeeping needed to prepare a
leaf of the balanced six-client alternative tree.  A preparation proof may
work entirely with external Boolean words and finish with one of these
standard initial stack families.  The corresponding call module then
identifies that family with the selected client's genuine `initList`
configuration.

Only the scalar leaf is exposed initially.  The remaining five leaf
interfaces will be added when their preparation passes are proved, so that
this file remains an audit of stack paths actually used by the router.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2BinaryDisjointRecord

open Turing

noncomputable section

local instance clientStacksInnerKDecidableEq :
    DecidableEq inner.K :=
  inner.kDecidableEq

/-! ## Empty family -/

/-- Updating one stack of the completely empty client family by another
empty stack changes nothing. -/
@[simp]
theorem emptyInnerStacks_update_empty
    (stack : inner.K) :
    Function.update emptyInnerStacks stack [] =
      emptyInnerStacks := by
  funext target
  by_cases h : target = stack
  · subst target
    simp [emptyInnerStacks]
  · rw [Function.update_of_ne h]

/-! ## Scalar-addition leaf -/

/-- Internal scalar-client input symbols corresponding to an arbitrary
external Boolean word. -/
def scalarInputSymbols (bits : List Bool) :
    List (scalarAux.tm.Γ scalarAux.tm.k₀) :=
  bits.map scalarAux.inputAlphabet.invFun

/-- Complete six-client stack family containing precisely one standard
scalar-client input word. -/
def scalarInitInnerStacks (bits : List Bool) :
    ∀ stack : inner.K,
      List (inner.Γ stack) :=
  TM2Composition.Layout.liftFirstStacks
    arithmeticAux appendAux
    (TM2Composition.Layout.liftFirstStacks
      scalarAttachmentAux rowTableOffsetAux
      (TM2Composition.Layout.liftFirstStacks
        scalarAux attachmentShiftAux
        (Turing.initList scalarAux.tm
          (scalarInputSymbols bits)).stk))

@[simp]
theorem scalarInitInnerStacks_input
    (bits : List Bool) :
    scalarInitInnerStacks bits scalarInputStack =
      scalarInputSymbols bits := by
  simp [scalarInitInnerStacks, scalarInputStack,
    scalarInputSymbols, Turing.initList,
    TM2Composition.Layout.liftFirstStacks]

/-- An empty selected scalar input is the completely empty six-client
stack family. -/
@[simp]
theorem scalarInitInnerStacks_nil :
    scalarInitInnerStacks [] = emptyInnerStacks := by
  funext stack
  rcases stack with stack | stack
  · rcases stack with stack | stack
    · rcases stack with stack | stack
      · by_cases h : stack = scalarAux.tm.k₀
        · subst stack
          simp [scalarInitInnerStacks,
            emptyInnerStacks, scalarInputSymbols,
            Turing.initList,
            TM2Composition.Layout.liftFirstStacks]
        · simp [scalarInitInnerStacks,
            emptyInnerStacks, scalarInputSymbols,
            Turing.initList,
            TM2Composition.Layout.liftFirstStacks,
            h]
      · simp [scalarInitInnerStacks,
          emptyInnerStacks,
          TM2Composition.Layout.liftFirstStacks]
    · simp [scalarInitInnerStacks,
        emptyInnerStacks,
        TM2Composition.Layout.liftFirstStacks]
  · simp [scalarInitInnerStacks,
      emptyInnerStacks,
      TM2Composition.Layout.liftFirstStacks]

/-- Replacing the selected scalar input stack by a complete translated
word yields that word's standard selected-leaf stack family. -/
@[simp]
theorem scalarInitInnerStacks_update
    (source target : List Bool) :
    Function.update
        (scalarInitInnerStacks source)
        scalarInputStack
        (scalarInputSymbols target) =
      scalarInitInnerStacks target := by
  have base :
      Function.update
          (Turing.initList scalarAux.tm
            (scalarInputSymbols source)).stk
          scalarAux.tm.k₀
          (scalarInputSymbols target) =
        (Turing.initList scalarAux.tm
          (scalarInputSymbols target)).stk := by
    funext stack
    by_cases h : stack = scalarAux.tm.k₀
    · subst stack
      simp [Turing.initList, scalarInputSymbols]
    · simp [Turing.initList, scalarInputSymbols, h]
  unfold scalarInitInnerStacks scalarInputStack
  rw [←
    TM2Composition.Layout.liftFirstStacks_update
      arithmeticAux appendAux]
  rw [←
    TM2Composition.Layout.liftFirstStacks_update
      scalarAttachmentAux rowTableOffsetAux]
  rw [←
    TM2Composition.Layout.liftFirstStacks_update
      scalarAux attachmentShiftAux]
  rw [base]

/-- Pushing one translated Boolean onto the selected scalar input updates
the external input word by one bit. -/
@[simp]
theorem scalarInitInnerStacks_push
    (bit : Bool) (bits : List Bool) :
    Function.update
        (scalarInitInnerStacks bits)
        scalarInputStack
        (scalarAux.inputAlphabet.invFun bit ::
          scalarInputSymbols bits) =
      scalarInitInnerStacks (bit :: bits) := by
  simpa [scalarInputSymbols] using
    scalarInitInnerStacks_update bits (bit :: bits)

/-- Two translated pushes fused into the update produced by one TM2
statement. -/
@[simp]
theorem scalarInitInnerStacks_push_two
    (first second : Bool) (bits : List Bool) :
    Function.update
        (scalarInitInnerStacks bits)
        scalarInputStack
        (scalarAux.inputAlphabet.invFun first ::
          scalarAux.inputAlphabet.invFun second ::
          scalarInputSymbols bits) =
      scalarInitInnerStacks
        (first :: second :: bits) := by
  simpa [scalarInputSymbols] using
    scalarInitInnerStacks_update bits
      (first :: second :: bits)

/-! ## Scalar-addition return -/

/-- Internal scalar-client output symbols corresponding to an arbitrary
external Boolean word. -/
def scalarOutputSymbols (bits : List Bool) :
    List (scalarAux.tm.Γ scalarAux.tm.k₁) :=
  bits.map scalarAux.outputAlphabet.invFun

@[simp]
theorem scalarOutputSymbols_nil :
    scalarOutputSymbols [] = [] :=
  rfl

@[simp]
theorem scalarOutputSymbols_cons
    (bit : Bool) (bits : List Bool) :
    scalarOutputSymbols (bit :: bits) =
      scalarAux.outputAlphabet.invFun bit ::
        scalarOutputSymbols bits :=
  rfl

/-- Complete six-client stack family after the scalar leaf has halted and
returned through all three left branches. -/
def scalarReturnInnerStacks (bits : List Bool) :
    ∀ stack : inner.K,
      List (inner.Γ stack) :=
  TM2Composition.Layout.liftFirstStacks
    arithmeticAux appendAux
    (TM2Composition.Layout.liftFirstStacks
      scalarAttachmentAux rowTableOffsetAux
      (TM2Composition.Layout.liftFirstStacks
        scalarAux attachmentShiftAux
        (Turing.haltList scalarAux.tm
          (scalarOutputSymbols bits)).stk))

@[simp]
theorem scalarReturnInnerStacks_output
    (bits : List Bool) :
    scalarReturnInnerStacks bits scalarOutputStack =
      scalarOutputSymbols bits := by
  simp [scalarReturnInnerStacks, scalarOutputStack,
    scalarOutputSymbols, Turing.haltList,
    TM2Composition.Layout.liftFirstStacks]

/-- An exhausted scalar return is the completely empty six-client stack
family. -/
@[simp]
theorem scalarReturnInnerStacks_nil :
    scalarReturnInnerStacks [] = emptyInnerStacks := by
  funext stack
  rcases stack with stack | stack
  · rcases stack with stack | stack
    · rcases stack with stack | stack
      · by_cases h : stack = scalarAux.tm.k₁
        · subst stack
          simp [scalarReturnInnerStacks,
            emptyInnerStacks, scalarOutputSymbols,
            Turing.haltList,
            TM2Composition.Layout.liftFirstStacks]
        · simp [scalarReturnInnerStacks,
            emptyInnerStacks, scalarOutputSymbols,
            Turing.haltList,
            TM2Composition.Layout.liftFirstStacks,
            h]
      · simp [scalarReturnInnerStacks,
          emptyInnerStacks,
          TM2Composition.Layout.liftFirstStacks]
    · simp [scalarReturnInnerStacks,
        emptyInnerStacks,
        TM2Composition.Layout.liftFirstStacks]
  · simp [scalarReturnInnerStacks,
      emptyInnerStacks,
      TM2Composition.Layout.liftFirstStacks]

/-- Replacing the selected scalar output stack by a complete translated
word yields that word's standard returned stack family. -/
@[simp]
theorem scalarReturnInnerStacks_update
    (source target : List Bool) :
    Function.update
        (scalarReturnInnerStacks source)
        scalarOutputStack
        (scalarOutputSymbols target) =
      scalarReturnInnerStacks target := by
  have base :
      Function.update
          (Turing.haltList scalarAux.tm
            (scalarOutputSymbols source)).stk
          scalarAux.tm.k₁
          (scalarOutputSymbols target) =
        (Turing.haltList scalarAux.tm
          (scalarOutputSymbols target)).stk := by
    funext stack
    by_cases h : stack = scalarAux.tm.k₁
    · subst stack
      simp [Turing.haltList, scalarOutputSymbols]
    · simp [Turing.haltList, scalarOutputSymbols, h]
  unfold scalarReturnInnerStacks scalarOutputStack
  rw [←
    TM2Composition.Layout.liftFirstStacks_update
      arithmeticAux appendAux]
  rw [←
    TM2Composition.Layout.liftFirstStacks_update
      scalarAttachmentAux rowTableOffsetAux]
  rw [←
    TM2Composition.Layout.liftFirstStacks_update
      scalarAux attachmentShiftAux]
  rw [base]

/-- Popping the leading translated scalar result bit advances the standard
returned stack family to its tail. -/
@[simp]
theorem scalarReturnInnerStacks_pop
    (bit : Bool) (bits : List Bool) :
    Function.update
        (scalarReturnInnerStacks (bit :: bits))
        scalarOutputStack
        (scalarOutputSymbols bits) =
      scalarReturnInnerStacks bits := by
  exact
    scalarReturnInnerStacks_update
      (bit :: bits) bits

/-! ## Flat row-append leaf -/

def rowAppendInputSymbols (bits : List Bool) :
    List (rowAppendAux.tm.Γ rowAppendAux.tm.k₀) :=
  bits.map rowAppendAux.inputAlphabet.invFun

def rowAppendInitInnerStacks (bits : List Bool) :
    ∀ stack : inner.K,
      List (inner.Γ stack) :=
  TM2Composition.Layout.liftSecondStacks
    arithmeticAux appendAux
    (TM2Composition.Layout.liftFirstStacks
      rowAppendAux tableAppendAux
      (Turing.initList rowAppendAux.tm
        (rowAppendInputSymbols bits)).stk)

@[simp]
theorem rowAppendInitInnerStacks_input
    (bits : List Bool) :
    rowAppendInitInnerStacks bits rowAppendInputStack =
      rowAppendInputSymbols bits := by
  simp [rowAppendInitInnerStacks,
    rowAppendInputStack, rowAppendInputSymbols,
    Turing.initList,
    TM2Composition.Layout.liftSecondStacks,
    TM2Composition.Layout.liftFirstStacks]

@[simp]
theorem rowAppendInitInnerStacks_nil :
    rowAppendInitInnerStacks [] = emptyInnerStacks := by
  funext stack
  rcases stack with stack | stack
  · simp [rowAppendInitInnerStacks,
      emptyInnerStacks,
      TM2Composition.Layout.liftSecondStacks]
  · rcases stack with stack | stack
    · rcases stack with stack | stack
      · by_cases h : stack = rowAppendAux.tm.k₀
        · subst stack
          simp [rowAppendInitInnerStacks,
            emptyInnerStacks, rowAppendInputSymbols,
            Turing.initList,
            TM2Composition.Layout.liftSecondStacks,
            TM2Composition.Layout.liftFirstStacks]
        · simp [rowAppendInitInnerStacks,
            emptyInnerStacks, rowAppendInputSymbols,
            Turing.initList,
            TM2Composition.Layout.liftSecondStacks,
            TM2Composition.Layout.liftFirstStacks, h]
      · simp [rowAppendInitInnerStacks,
          emptyInnerStacks,
          TM2Composition.Layout.liftSecondStacks,
          TM2Composition.Layout.liftFirstStacks]
    · simp [rowAppendInitInnerStacks,
        emptyInnerStacks,
        TM2Composition.Layout.liftSecondStacks]

@[simp]
theorem rowAppendInitInnerStacks_update
    (source target : List Bool) :
    Function.update
        (rowAppendInitInnerStacks source)
        rowAppendInputStack
        (rowAppendInputSymbols target) =
      rowAppendInitInnerStacks target := by
  have base :
      Function.update
          (Turing.initList rowAppendAux.tm
            (rowAppendInputSymbols source)).stk
          rowAppendAux.tm.k₀
          (rowAppendInputSymbols target) =
        (Turing.initList rowAppendAux.tm
          (rowAppendInputSymbols target)).stk := by
    funext stack
    by_cases h : stack = rowAppendAux.tm.k₀
    · subst stack
      simp [Turing.initList, rowAppendInputSymbols]
    · simp [Turing.initList, rowAppendInputSymbols, h]
  unfold rowAppendInitInnerStacks rowAppendInputStack
  rw [←
    TM2Composition.Layout.liftSecondStacks_update
      arithmeticAux appendAux]
  rw [←
    TM2Composition.Layout.liftFirstStacks_update
      rowAppendAux tableAppendAux]
  rw [base]

@[simp]
theorem rowAppendInitInnerStacks_push
    (bit : Bool) (bits : List Bool) :
    Function.update
        (rowAppendInitInnerStacks bits)
        rowAppendInputStack
        (rowAppendAux.inputAlphabet.invFun bit ::
          rowAppendInputSymbols bits) =
      rowAppendInitInnerStacks (bit :: bits) := by
  simpa [rowAppendInputSymbols] using
    rowAppendInitInnerStacks_update bits
      (bit :: bits)

@[simp]
theorem rowAppendInitInnerStacks_push_two
    (first second : Bool) (bits : List Bool) :
    Function.update
        (rowAppendInitInnerStacks bits)
        rowAppendInputStack
        (rowAppendAux.inputAlphabet.invFun first ::
          rowAppendAux.inputAlphabet.invFun second ::
          rowAppendInputSymbols bits) =
      rowAppendInitInnerStacks
        (first :: second :: bits) := by
  simpa [rowAppendInputSymbols] using
    rowAppendInitInnerStacks_update bits
      (first :: second :: bits)

def rowAppendOutputSymbols (bits : List Bool) :
    List (rowAppendAux.tm.Γ rowAppendAux.tm.k₁) :=
  bits.map rowAppendAux.outputAlphabet.invFun

@[simp]
theorem rowAppendOutputSymbols_nil :
    rowAppendOutputSymbols [] = [] :=
  rfl

@[simp]
theorem rowAppendOutputSymbols_cons
    (bit : Bool) (bits : List Bool) :
    rowAppendOutputSymbols (bit :: bits) =
      rowAppendAux.outputAlphabet.invFun bit ::
        rowAppendOutputSymbols bits :=
  rfl

def rowAppendReturnInnerStacks (bits : List Bool) :
    ∀ stack : inner.K,
      List (inner.Γ stack) :=
  TM2Composition.Layout.liftSecondStacks
    arithmeticAux appendAux
    (TM2Composition.Layout.liftFirstStacks
      rowAppendAux tableAppendAux
      (Turing.haltList rowAppendAux.tm
        (rowAppendOutputSymbols bits)).stk)

@[simp]
theorem rowAppendReturnInnerStacks_output
    (bits : List Bool) :
    rowAppendReturnInnerStacks bits rowAppendOutputStack =
      rowAppendOutputSymbols bits := by
  simp [rowAppendReturnInnerStacks,
    rowAppendOutputStack, rowAppendOutputSymbols,
    Turing.haltList,
    TM2Composition.Layout.liftSecondStacks,
    TM2Composition.Layout.liftFirstStacks]

@[simp]
theorem rowAppendReturnInnerStacks_nil :
    rowAppendReturnInnerStacks [] =
      emptyInnerStacks := by
  funext stack
  rcases stack with stack | stack
  · simp [rowAppendReturnInnerStacks,
      emptyInnerStacks,
      TM2Composition.Layout.liftSecondStacks]
  · rcases stack with stack | stack
    · rcases stack with stack | stack
      · by_cases h : stack = rowAppendAux.tm.k₁
        · subst stack
          simp [rowAppendReturnInnerStacks,
            emptyInnerStacks, rowAppendOutputSymbols,
            Turing.haltList,
            TM2Composition.Layout.liftSecondStacks,
            TM2Composition.Layout.liftFirstStacks]
        · simp [rowAppendReturnInnerStacks,
            emptyInnerStacks, rowAppendOutputSymbols,
            Turing.haltList,
            TM2Composition.Layout.liftSecondStacks,
            TM2Composition.Layout.liftFirstStacks, h]
      · simp [rowAppendReturnInnerStacks,
          emptyInnerStacks,
          TM2Composition.Layout.liftSecondStacks,
          TM2Composition.Layout.liftFirstStacks]
    · simp [rowAppendReturnInnerStacks,
        emptyInnerStacks,
        TM2Composition.Layout.liftSecondStacks]

@[simp]
theorem rowAppendReturnInnerStacks_update
    (source target : List Bool) :
    Function.update
        (rowAppendReturnInnerStacks source)
        rowAppendOutputStack
        (rowAppendOutputSymbols target) =
      rowAppendReturnInnerStacks target := by
  have base :
      Function.update
          (Turing.haltList rowAppendAux.tm
            (rowAppendOutputSymbols source)).stk
          rowAppendAux.tm.k₁
          (rowAppendOutputSymbols target) =
        (Turing.haltList rowAppendAux.tm
          (rowAppendOutputSymbols target)).stk := by
    funext stack
    by_cases h : stack = rowAppendAux.tm.k₁
    · subst stack
      simp [Turing.haltList, rowAppendOutputSymbols]
    · simp [Turing.haltList, rowAppendOutputSymbols, h]
  unfold rowAppendReturnInnerStacks rowAppendOutputStack
  rw [←
    TM2Composition.Layout.liftSecondStacks_update
      arithmeticAux appendAux]
  rw [←
    TM2Composition.Layout.liftFirstStacks_update
      rowAppendAux tableAppendAux]
  rw [base]

@[simp]
theorem rowAppendReturnInnerStacks_pop
    (bit : Bool) (bits : List Bool) :
    Function.update
        (rowAppendReturnInnerStacks (bit :: bits))
        rowAppendOutputStack
        (rowAppendOutputSymbols bits) =
      rowAppendReturnInnerStacks bits :=
  rowAppendReturnInnerStacks_update
    (bit :: bits) bits

/-! ## Flat row-offset leaf -/

def rowOffsetInputSymbols (bits : List Bool) :
    List (rowOffsetAux.tm.Γ rowOffsetAux.tm.k₀) :=
  bits.map rowOffsetAux.inputAlphabet.invFun

def rowOffsetInitInnerStacks (bits : List Bool) :
    ∀ stack : inner.K,
      List (inner.Γ stack) :=
  TM2Composition.Layout.liftFirstStacks
    arithmeticAux appendAux
    (TM2Composition.Layout.liftSecondStacks
      scalarAttachmentAux rowTableOffsetAux
      (TM2Composition.Layout.liftFirstStacks
        rowOffsetAux tableOffsetAux
        (Turing.initList rowOffsetAux.tm
          (rowOffsetInputSymbols bits)).stk))

@[simp]
theorem rowOffsetInitInnerStacks_input
    (bits : List Bool) :
    rowOffsetInitInnerStacks bits rowOffsetInputStack =
      rowOffsetInputSymbols bits := by
  simp [rowOffsetInitInnerStacks,
    rowOffsetInputStack, rowOffsetInputSymbols,
    Turing.initList,
    TM2Composition.Layout.liftFirstStacks,
    TM2Composition.Layout.liftSecondStacks]

@[simp]
theorem rowOffsetInitInnerStacks_nil :
    rowOffsetInitInnerStacks [] =
      emptyInnerStacks := by
  funext stack
  rcases stack with stack | stack
  · rcases stack with stack | stack
    · simp [rowOffsetInitInnerStacks,
        emptyInnerStacks,
        TM2Composition.Layout.liftFirstStacks,
        TM2Composition.Layout.liftSecondStacks]
    · rcases stack with stack | stack
      · rcases stack with stack | stack
        · by_cases h : stack = rowOffsetAux.tm.k₀
          · subst stack
            simp [rowOffsetInitInnerStacks,
              emptyInnerStacks,
              rowOffsetInputSymbols,
              Turing.initList,
              TM2Composition.Layout.liftFirstStacks,
              TM2Composition.Layout.liftSecondStacks]
          · simp [rowOffsetInitInnerStacks,
              emptyInnerStacks,
              rowOffsetInputSymbols,
              Turing.initList,
              TM2Composition.Layout.liftFirstStacks,
              TM2Composition.Layout.liftSecondStacks,
              h]
        · simp [rowOffsetInitInnerStacks,
            emptyInnerStacks,
            TM2Composition.Layout.liftFirstStacks,
            TM2Composition.Layout.liftSecondStacks]
      · simp [rowOffsetInitInnerStacks,
          emptyInnerStacks,
          TM2Composition.Layout.liftFirstStacks,
          TM2Composition.Layout.liftSecondStacks]
  · simp [rowOffsetInitInnerStacks,
      emptyInnerStacks,
      TM2Composition.Layout.liftFirstStacks]

@[simp]
theorem rowOffsetInitInnerStacks_update
    (source target : List Bool) :
    Function.update
        (rowOffsetInitInnerStacks source)
        rowOffsetInputStack
        (rowOffsetInputSymbols target) =
      rowOffsetInitInnerStacks target := by
  have base :
      Function.update
          (Turing.initList rowOffsetAux.tm
            (rowOffsetInputSymbols source)).stk
          rowOffsetAux.tm.k₀
          (rowOffsetInputSymbols target) =
        (Turing.initList rowOffsetAux.tm
          (rowOffsetInputSymbols target)).stk := by
    funext stack
    by_cases h : stack = rowOffsetAux.tm.k₀
    · subst stack
      simp [Turing.initList, rowOffsetInputSymbols]
    · simp [Turing.initList, rowOffsetInputSymbols, h]
  unfold rowOffsetInitInnerStacks rowOffsetInputStack
  rw [←
    TM2Composition.Layout.liftFirstStacks_update
      arithmeticAux appendAux]
  rw [←
    TM2Composition.Layout.liftSecondStacks_update
      scalarAttachmentAux rowTableOffsetAux]
  rw [←
    TM2Composition.Layout.liftFirstStacks_update
      rowOffsetAux tableOffsetAux]
  rw [base]

@[simp]
theorem rowOffsetInitInnerStacks_push
    (bit : Bool) (bits : List Bool) :
    Function.update
        (rowOffsetInitInnerStacks bits)
        rowOffsetInputStack
        (rowOffsetAux.inputAlphabet.invFun bit ::
          rowOffsetInputSymbols bits) =
      rowOffsetInitInnerStacks (bit :: bits) := by
  simpa [rowOffsetInputSymbols] using
    rowOffsetInitInnerStacks_update bits
      (bit :: bits)

@[simp]
theorem rowOffsetInitInnerStacks_push_two
    (first second : Bool) (bits : List Bool) :
    Function.update
        (rowOffsetInitInnerStacks bits)
        rowOffsetInputStack
        (rowOffsetAux.inputAlphabet.invFun first ::
          rowOffsetAux.inputAlphabet.invFun second ::
          rowOffsetInputSymbols bits) =
      rowOffsetInitInnerStacks
        (first :: second :: bits) := by
  simpa [rowOffsetInputSymbols] using
    rowOffsetInitInnerStacks_update bits
      (first :: second :: bits)

def rowOffsetOutputSymbols (bits : List Bool) :
    List (rowOffsetAux.tm.Γ rowOffsetAux.tm.k₁) :=
  bits.map rowOffsetAux.outputAlphabet.invFun

@[simp]
theorem rowOffsetOutputSymbols_nil :
    rowOffsetOutputSymbols [] = [] :=
  rfl

@[simp]
theorem rowOffsetOutputSymbols_cons
    (bit : Bool) (bits : List Bool) :
    rowOffsetOutputSymbols (bit :: bits) =
      rowOffsetAux.outputAlphabet.invFun bit ::
        rowOffsetOutputSymbols bits :=
  rfl

def rowOffsetReturnInnerStacks (bits : List Bool) :
    ∀ stack : inner.K,
      List (inner.Γ stack) :=
  TM2Composition.Layout.liftFirstStacks
    arithmeticAux appendAux
    (TM2Composition.Layout.liftSecondStacks
      scalarAttachmentAux rowTableOffsetAux
      (TM2Composition.Layout.liftFirstStacks
        rowOffsetAux tableOffsetAux
        (Turing.haltList rowOffsetAux.tm
          (rowOffsetOutputSymbols bits)).stk))

@[simp]
theorem rowOffsetReturnInnerStacks_output
    (bits : List Bool) :
    rowOffsetReturnInnerStacks bits rowOffsetOutputStack =
      rowOffsetOutputSymbols bits := by
  simp [rowOffsetReturnInnerStacks,
    rowOffsetOutputStack, rowOffsetOutputSymbols,
    Turing.haltList,
    TM2Composition.Layout.liftFirstStacks,
    TM2Composition.Layout.liftSecondStacks]

@[simp]
theorem rowOffsetReturnInnerStacks_nil :
    rowOffsetReturnInnerStacks [] =
      emptyInnerStacks := by
  funext stack
  rcases stack with stack | stack
  · rcases stack with stack | stack
    · simp [rowOffsetReturnInnerStacks,
        emptyInnerStacks,
        TM2Composition.Layout.liftFirstStacks,
        TM2Composition.Layout.liftSecondStacks]
    · rcases stack with stack | stack
      · rcases stack with stack | stack
        · by_cases h : stack = rowOffsetAux.tm.k₁
          · subst stack
            simp [rowOffsetReturnInnerStacks,
              emptyInnerStacks,
              rowOffsetOutputSymbols,
              Turing.haltList,
              TM2Composition.Layout.liftFirstStacks,
              TM2Composition.Layout.liftSecondStacks]
          · simp [rowOffsetReturnInnerStacks,
              emptyInnerStacks,
              rowOffsetOutputSymbols,
              Turing.haltList,
              TM2Composition.Layout.liftFirstStacks,
              TM2Composition.Layout.liftSecondStacks,
              h]
        · simp [rowOffsetReturnInnerStacks,
            emptyInnerStacks,
            TM2Composition.Layout.liftFirstStacks,
            TM2Composition.Layout.liftSecondStacks]
      · simp [rowOffsetReturnInnerStacks,
          emptyInnerStacks,
          TM2Composition.Layout.liftFirstStacks,
          TM2Composition.Layout.liftSecondStacks]
  · simp [rowOffsetReturnInnerStacks,
      emptyInnerStacks,
      TM2Composition.Layout.liftFirstStacks]

@[simp]
theorem rowOffsetReturnInnerStacks_update
    (source target : List Bool) :
    Function.update
        (rowOffsetReturnInnerStacks source)
        rowOffsetOutputStack
        (rowOffsetOutputSymbols target) =
      rowOffsetReturnInnerStacks target := by
  have base :
      Function.update
          (Turing.haltList rowOffsetAux.tm
            (rowOffsetOutputSymbols source)).stk
          rowOffsetAux.tm.k₁
          (rowOffsetOutputSymbols target) =
        (Turing.haltList rowOffsetAux.tm
          (rowOffsetOutputSymbols target)).stk := by
    funext stack
    by_cases h : stack = rowOffsetAux.tm.k₁
    · subst stack
      simp [Turing.haltList, rowOffsetOutputSymbols]
    · simp [Turing.haltList, rowOffsetOutputSymbols, h]
  unfold rowOffsetReturnInnerStacks rowOffsetOutputStack
  rw [←
    TM2Composition.Layout.liftFirstStacks_update
      arithmeticAux appendAux]
  rw [←
    TM2Composition.Layout.liftSecondStacks_update
      scalarAttachmentAux rowTableOffsetAux]
  rw [←
    TM2Composition.Layout.liftFirstStacks_update
      rowOffsetAux tableOffsetAux]
  rw [base]

@[simp]
theorem rowOffsetReturnInnerStacks_pop
    (bit : Bool) (bits : List Bool) :
    Function.update
        (rowOffsetReturnInnerStacks (bit :: bits))
        rowOffsetOutputStack
        (rowOffsetOutputSymbols bits) =
      rowOffsetReturnInnerStacks bits :=
  rowOffsetReturnInnerStacks_update
    (bit :: bits) bits

/-! ## Attachment-row-shift leaf -/

def attachmentShiftInputSymbols (bits : List Bool) :
    List
      (attachmentShiftAux.tm.Γ
        attachmentShiftAux.tm.k₀) :=
  bits.map attachmentShiftAux.inputAlphabet.invFun

def attachmentShiftInitInnerStacks
    (bits : List Bool) :
    ∀ stack : inner.K,
      List (inner.Γ stack) :=
  TM2Composition.Layout.liftFirstStacks
    arithmeticAux appendAux
    (TM2Composition.Layout.liftFirstStacks
      scalarAttachmentAux rowTableOffsetAux
      (TM2Composition.Layout.liftSecondStacks
        scalarAux attachmentShiftAux
        (Turing.initList attachmentShiftAux.tm
          (attachmentShiftInputSymbols bits)).stk))

@[simp]
theorem attachmentShiftInitInnerStacks_input
    (bits : List Bool) :
    attachmentShiftInitInnerStacks bits
        attachmentShiftInputStack =
      attachmentShiftInputSymbols bits := by
  simp [attachmentShiftInitInnerStacks,
    attachmentShiftInputStack,
    attachmentShiftInputSymbols,
    Turing.initList,
    TM2Composition.Layout.liftFirstStacks,
    TM2Composition.Layout.liftSecondStacks]

@[simp]
theorem attachmentShiftInitInnerStacks_nil :
    attachmentShiftInitInnerStacks [] =
      emptyInnerStacks := by
  funext stack
  rcases stack with stack | stack
  · rcases stack with stack | stack
    · rcases stack with stack | stack
      · simp [attachmentShiftInitInnerStacks,
          emptyInnerStacks,
          TM2Composition.Layout.liftFirstStacks,
          TM2Composition.Layout.liftSecondStacks]
      · rcases stack with stack | stack
        · by_cases h :
              stack = attachmentShiftAux.tm.k₀
          · subst stack
            simp [attachmentShiftInitInnerStacks,
              emptyInnerStacks,
              attachmentShiftInputSymbols,
              Turing.initList,
              TM2Composition.Layout.liftFirstStacks,
              TM2Composition.Layout.liftSecondStacks]
          · simp [attachmentShiftInitInnerStacks,
              emptyInnerStacks,
              attachmentShiftInputSymbols,
              Turing.initList,
              TM2Composition.Layout.liftFirstStacks,
              TM2Composition.Layout.liftSecondStacks,
              h]
        · simp [attachmentShiftInitInnerStacks,
            emptyInnerStacks,
            TM2Composition.Layout.liftFirstStacks,
            TM2Composition.Layout.liftSecondStacks]
    · simp [attachmentShiftInitInnerStacks,
        emptyInnerStacks,
        TM2Composition.Layout.liftFirstStacks]
  · simp [attachmentShiftInitInnerStacks,
      emptyInnerStacks,
      TM2Composition.Layout.liftFirstStacks]

@[simp]
theorem attachmentShiftInitInnerStacks_update
    (source target : List Bool) :
    Function.update
        (attachmentShiftInitInnerStacks source)
        attachmentShiftInputStack
        (attachmentShiftInputSymbols target) =
      attachmentShiftInitInnerStacks target := by
  have base :
      Function.update
          (Turing.initList attachmentShiftAux.tm
            (attachmentShiftInputSymbols source)).stk
          attachmentShiftAux.tm.k₀
          (attachmentShiftInputSymbols target) =
        (Turing.initList attachmentShiftAux.tm
          (attachmentShiftInputSymbols target)).stk := by
    funext stack
    by_cases h : stack = attachmentShiftAux.tm.k₀
    · subst stack
      simp [Turing.initList,
        attachmentShiftInputSymbols]
    · simp [Turing.initList,
        attachmentShiftInputSymbols, h]
  unfold attachmentShiftInitInnerStacks
    attachmentShiftInputStack
  rw [←
    TM2Composition.Layout.liftFirstStacks_update
      arithmeticAux appendAux]
  rw [←
    TM2Composition.Layout.liftFirstStacks_update
      scalarAttachmentAux rowTableOffsetAux]
  rw [←
    TM2Composition.Layout.liftSecondStacks_update
      scalarAux attachmentShiftAux]
  rw [base]

@[simp]
theorem attachmentShiftInitInnerStacks_push
    (bit : Bool) (bits : List Bool) :
    Function.update
        (attachmentShiftInitInnerStacks bits)
        attachmentShiftInputStack
        (attachmentShiftAux.inputAlphabet.invFun bit ::
          attachmentShiftInputSymbols bits) =
      attachmentShiftInitInnerStacks
        (bit :: bits) := by
  simpa [attachmentShiftInputSymbols] using
    attachmentShiftInitInnerStacks_update bits
      (bit :: bits)

@[simp]
theorem attachmentShiftInitInnerStacks_push_two
    (first second : Bool) (bits : List Bool) :
    Function.update
        (attachmentShiftInitInnerStacks bits)
        attachmentShiftInputStack
        (attachmentShiftAux.inputAlphabet.invFun first ::
          attachmentShiftAux.inputAlphabet.invFun second ::
          attachmentShiftInputSymbols bits) =
      attachmentShiftInitInnerStacks
        (first :: second :: bits) := by
  simpa [attachmentShiftInputSymbols] using
    attachmentShiftInitInnerStacks_update bits
      (first :: second :: bits)

@[simp]
theorem attachmentShiftInitInnerStacks_push_four
    (first second third fourth : Bool)
    (bits : List Bool) :
    Function.update
        (attachmentShiftInitInnerStacks bits)
        attachmentShiftInputStack
        (attachmentShiftAux.inputAlphabet.invFun first ::
          attachmentShiftAux.inputAlphabet.invFun second ::
          attachmentShiftAux.inputAlphabet.invFun third ::
          attachmentShiftAux.inputAlphabet.invFun fourth ::
          attachmentShiftInputSymbols bits) =
      attachmentShiftInitInnerStacks
        (first :: second :: third :: fourth ::
          bits) := by
  simpa [attachmentShiftInputSymbols] using
    attachmentShiftInitInnerStacks_update bits
      (first :: second :: third :: fourth :: bits)

def attachmentShiftOutputSymbols (bits : List Bool) :
    List
      (attachmentShiftAux.tm.Γ
        attachmentShiftAux.tm.k₁) :=
  bits.map attachmentShiftAux.outputAlphabet.invFun

@[simp]
theorem attachmentShiftOutputSymbols_nil :
    attachmentShiftOutputSymbols [] = [] :=
  rfl

@[simp]
theorem attachmentShiftOutputSymbols_cons
    (bit : Bool) (bits : List Bool) :
    attachmentShiftOutputSymbols (bit :: bits) =
      attachmentShiftAux.outputAlphabet.invFun bit ::
        attachmentShiftOutputSymbols bits :=
  rfl

def attachmentShiftReturnInnerStacks
    (bits : List Bool) :
    ∀ stack : inner.K,
      List (inner.Γ stack) :=
  TM2Composition.Layout.liftFirstStacks
    arithmeticAux appendAux
    (TM2Composition.Layout.liftFirstStacks
      scalarAttachmentAux rowTableOffsetAux
      (TM2Composition.Layout.liftSecondStacks
        scalarAux attachmentShiftAux
        (Turing.haltList attachmentShiftAux.tm
          (attachmentShiftOutputSymbols bits)).stk))

@[simp]
theorem attachmentShiftReturnInnerStacks_output
    (bits : List Bool) :
    attachmentShiftReturnInnerStacks bits
        attachmentShiftOutputStack =
      attachmentShiftOutputSymbols bits := by
  simp [attachmentShiftReturnInnerStacks,
    attachmentShiftOutputStack,
    attachmentShiftOutputSymbols,
    Turing.haltList,
    TM2Composition.Layout.liftFirstStacks,
    TM2Composition.Layout.liftSecondStacks]

@[simp]
theorem attachmentShiftReturnInnerStacks_nil :
    attachmentShiftReturnInnerStacks [] =
      emptyInnerStacks := by
  funext stack
  rcases stack with stack | stack
  · rcases stack with stack | stack
    · rcases stack with stack | stack
      · simp [attachmentShiftReturnInnerStacks,
          emptyInnerStacks,
          TM2Composition.Layout.liftFirstStacks,
          TM2Composition.Layout.liftSecondStacks]
      · rcases stack with stack | stack
        · by_cases h :
              stack = attachmentShiftAux.tm.k₁
          · subst stack
            simp [attachmentShiftReturnInnerStacks,
              emptyInnerStacks,
              attachmentShiftOutputSymbols,
              Turing.haltList,
              TM2Composition.Layout.liftFirstStacks,
              TM2Composition.Layout.liftSecondStacks]
          · simp [attachmentShiftReturnInnerStacks,
              emptyInnerStacks,
              attachmentShiftOutputSymbols,
              Turing.haltList,
              TM2Composition.Layout.liftFirstStacks,
              TM2Composition.Layout.liftSecondStacks,
              h]
        · simp [attachmentShiftReturnInnerStacks,
            emptyInnerStacks,
            TM2Composition.Layout.liftFirstStacks,
            TM2Composition.Layout.liftSecondStacks]
    · simp [attachmentShiftReturnInnerStacks,
        emptyInnerStacks,
        TM2Composition.Layout.liftFirstStacks]
  · simp [attachmentShiftReturnInnerStacks,
      emptyInnerStacks,
      TM2Composition.Layout.liftFirstStacks]

@[simp]
theorem attachmentShiftReturnInnerStacks_update
    (source target : List Bool) :
    Function.update
        (attachmentShiftReturnInnerStacks source)
        attachmentShiftOutputStack
        (attachmentShiftOutputSymbols target) =
      attachmentShiftReturnInnerStacks target := by
  have base :
      Function.update
          (Turing.haltList attachmentShiftAux.tm
            (attachmentShiftOutputSymbols source)).stk
          attachmentShiftAux.tm.k₁
          (attachmentShiftOutputSymbols target) =
        (Turing.haltList attachmentShiftAux.tm
          (attachmentShiftOutputSymbols target)).stk := by
    funext stack
    by_cases h : stack = attachmentShiftAux.tm.k₁
    · subst stack
      simp [Turing.haltList,
        attachmentShiftOutputSymbols]
    · simp [Turing.haltList,
        attachmentShiftOutputSymbols, h]
  unfold attachmentShiftReturnInnerStacks
    attachmentShiftOutputStack
  rw [←
    TM2Composition.Layout.liftFirstStacks_update
      arithmeticAux appendAux]
  rw [←
    TM2Composition.Layout.liftFirstStacks_update
      scalarAttachmentAux rowTableOffsetAux]
  rw [←
    TM2Composition.Layout.liftSecondStacks_update
      scalarAux attachmentShiftAux]
  rw [base]

@[simp]
theorem attachmentShiftReturnInnerStacks_pop
    (bit : Bool) (bits : List Bool) :
    Function.update
        (attachmentShiftReturnInnerStacks
          (bit :: bits))
        attachmentShiftOutputStack
        (attachmentShiftOutputSymbols bits) =
      attachmentShiftReturnInnerStacks bits :=
  attachmentShiftReturnInnerStacks_update
    (bit :: bits) bits

end

end Undec.Core.Holant.Complexity.TM2BinaryDisjointRecord
