module

public import Undec.Core.Holant.Complexity.TM2.Alternative
public import Undec.Core.Holant.Complexity.TM2.BinaryAddition
public import Undec.Core.Holant.Complexity.TM2.BinaryAdditionRow
public import Undec.Core.Holant.Complexity.TM2.BinaryAdditionTable
public import Undec.Core.Holant.Complexity.TM2.BinaryAttachmentShiftRow
public import Undec.Core.Holant.Complexity.TM2.BinaryDisjointRecord.Representation
public import Undec.Core.Holant.Complexity.TM2.FramedListAppend

/-!
# Finite router for raw-word record disjoint union

This module defines only the finite machine vocabulary, the balanced tree of
independently audited clients, the caller statements, and the complete
configuration representation. Exact local steps, recursive field runs,
client-call transport, the whole-record run, and polynomial bounds are
proved in subsequent modules.

The caller never decodes an entry payload. It retains the first record's
four raw scalar words and five complete list encodings in reverse stacks,
processes the second record in physical field order, and accumulates the
literal output word in reverse.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2BinaryDisjointRecord

open Turing

noncomputable section

/-! ## Independently audited clients -/

/-- Raw binary addition used for each scalar field. -/
abbrev scalarWitness :
    Turing.TM2ComputableInPolyTime
      (prodBitEncoding
        bitstringEncoding bitstringEncoding).encode
      bitstringEncoding.encode
      (TM2BinaryAddition.sumWords false) :=
  TM2BinaryAddition.sumWordsPolytimeWitness false

/-- Retained vertex/boundary shift over the second attachment row. -/
abbrev attachmentShiftWitness :
    Turing.TM2ComputableInPolyTime
      TM2BinaryAttachmentShiftRow.inputEncoding.encode
      TM2BinaryAttachmentShiftRow.outputEncoding.encode
      TM2BinaryAttachmentShiftRow.shiftRowWords :=
  TM2BinaryAttachmentShiftRow.shiftRowWordsPolytimeWitness

/-- Retained flag offset over one flat row. -/
abbrev rowOffsetWitness :
    Turing.TM2ComputableInPolyTime
      (TM2RetainedWordRow.inputEncoding
        bitstringEncoding bitstringEncoding).encode
      (TM2RetainedWordRow.outputEncoding
        bitstringEncoding).encode
      TM2BinaryAdditionRow.addOffsetWords :=
  TM2BinaryAdditionRow.addOffsetWordsPolytimeWitness

/-- Retained flag offset over the nested port table. -/
abbrev tableOffsetWitness :
    Turing.TM2ComputableInPolyTime
      TM2BinaryAdditionTable.inputEncoding.encode
      TM2BinaryAdditionTable.outputEncoding.encode
      TM2BinaryAdditionTable.addOffsetTableWords :=
  TM2BinaryAdditionTable.addOffsetTableWordsPolytimeWitness

/-- Append two flat rows of opaque Boolean words. -/
abbrev rowAppendWitness :
    Turing.TM2ComputableInPolyTime
      (TM2FramedListAppend.inputEncoding
        bitstringEncoding).encode
      (TM2FramedListAppend.outputEncoding
        bitstringEncoding).encode
      TM2FramedListAppend.appendValues :=
  TM2FramedListAppend.appendPolytimeWitness
    bitstringEncoding

/-- Append two port tables, treating each complete row as one opaque
element. -/
abbrev tableAppendWitness :
    Turing.TM2ComputableInPolyTime
      (TM2FramedListAppend.inputEncoding
        RecordWords.rowEncoding).encode
      (TM2FramedListAppend.outputEncoding
        RecordWords.rowEncoding).encode
      TM2FramedListAppend.appendValues :=
  TM2FramedListAppend.appendPolytimeWitness
    RecordWords.rowEncoding

abbrev scalarAux :=
  scalarWitness.toTM2ComputableAux

abbrev attachmentShiftAux :=
  attachmentShiftWitness.toTM2ComputableAux

abbrev rowOffsetAux :=
  rowOffsetWitness.toTM2ComputableAux

abbrev tableOffsetAux :=
  tableOffsetWitness.toTM2ComputableAux

abbrev rowAppendAux :=
  rowAppendWitness.toTM2ComputableAux

abbrev tableAppendAux :=
  tableAppendWitness.toTM2ComputableAux

/-- First pair of arithmetic clients. -/
abbrev scalarAttachmentAux :
    Turing.TM2ComputableAux Bool Bool :=
  TM2Alternative.asAux scalarAux attachmentShiftAux

/-- Second pair of arithmetic clients. -/
abbrev rowTableOffsetAux :
    Turing.TM2ComputableAux Bool Bool :=
  TM2Alternative.asAux rowOffsetAux tableOffsetAux

/-- Four-client arithmetic subtree. -/
abbrev arithmeticAux :
    Turing.TM2ComputableAux Bool Bool :=
  TM2Alternative.asAux
    scalarAttachmentAux rowTableOffsetAux

/-- Two-client append subtree. -/
abbrev appendAux :
    Turing.TM2ComputableAux Bool Bool :=
  TM2Alternative.asAux rowAppendAux tableAppendAux

/-- Balanced six-client alternative embedded once as a returning
subroutine. -/
abbrev inner : Turing.FinTM2 :=
  TM2Alternative.machine arithmeticAux appendAux

/-! ## Field and action vocabulary -/

/-- The four singleton scalar fields, in record order. -/
inductive ScalarField
  | flagCount
  | vertexCount
  | boundaryCount
  | circles
  deriving DecidableEq

instance : Fintype ScalarField where
  elems :=
    {.flagCount, .vertexCount, .boundaryCount, .circles}
  complete field := by
    cases field <;> simp

/-- The four fixed ordinary row fields, in record order. -/
inductive RowField
  | attach
  | pairing
  | arity
  | boundaryFlag
  deriving DecidableEq

instance : Fintype RowField where
  elems := {.attach, .pairing, .arity, .boundaryFlag}
  complete field := by
    cases field <;> simp

/-- A first-record list retained by the router. The port table is stored in
the same representation-level family as the four fixed rows. -/
inductive FirstListField
  | row (field : RowField)
  | portFlag
  deriving DecidableEq, Fintype

/-- Flat rows which receive the retained flag offset. -/
inductive OffsetRowField
  | pairing
  | boundaryFlag
  deriving DecidableEq

instance : Fintype OffsetRowField where
  elems := {.pairing, .boundaryFlag}
  complete field := by
    cases field <;> simp

/-- One selected client invocation and its field-level continuation. -/
inductive Action
  | sum (field : ScalarField)
  | shiftAttachment
  | offsetRow (field : OffsetRowField)
  | offsetTable
  | appendRow (field : RowField)
  | appendTable
  deriving DecidableEq, Fintype

/-- The six leaves of the embedded alternative tree. -/
inductive Client
  | scalar
  | attachmentShift
  | rowOffset
  | tableOffset
  | rowAppend
  | tableAppend
  deriving DecidableEq

instance : Fintype Client where
  elems :=
    {.scalar, .attachmentShift, .rowOffset,
      .tableOffset, .rowAppend, .tableAppend}
  complete client := by
    cases client <;> simp

/-- Position inside a doubly framed singleton scalar field. -/
inductive ScalarStage
  | token
  | payload
  | control
  | done
  deriving DecidableEq

instance : Fintype ScalarStage where
  elems := {.token, .payload, .control, .done}
  complete stage := by
    cases stage <;> simp

/-! ## Named leaf paths -/

/-- Scalar-addition input stack in the complete alternative tree. -/
abbrev scalarInputStack : inner.K :=
  .inl (.inl (.inl scalarAux.tm.k₀))

/-- Scalar-addition output stack in the complete alternative tree. -/
abbrev scalarOutputStack : inner.K :=
  .inl (.inl (.inl scalarAux.tm.k₁))

/-- Attachment-shift input stack in the complete alternative tree. -/
abbrev attachmentShiftInputStack : inner.K :=
  .inl
    (.inl
      (.inr (.inl attachmentShiftAux.tm.k₀)))

/-- Attachment-shift output stack in the complete alternative tree. -/
abbrev attachmentShiftOutputStack : inner.K :=
  .inl
    (.inl
      (.inr (.inl attachmentShiftAux.tm.k₁)))

/-- Flat row-offset input stack in the complete alternative tree. -/
abbrev rowOffsetInputStack : inner.K :=
  .inl
    (.inr
      (.inl
        (.inl rowOffsetAux.tm.k₀)))

/-- Flat row-offset output stack in the complete alternative tree. -/
abbrev rowOffsetOutputStack : inner.K :=
  .inl
    (.inr
      (.inl
        (.inl rowOffsetAux.tm.k₁)))

/-- Nested table-offset input stack in the complete alternative tree. -/
abbrev tableOffsetInputStack : inner.K :=
  .inl
    (.inr
      (.inl
        (.inr (.inl tableOffsetAux.tm.k₀))))

/-- Nested table-offset output stack in the complete alternative tree. -/
abbrev tableOffsetOutputStack : inner.K :=
  .inl
    (.inr
      (.inl
        (.inr (.inl tableOffsetAux.tm.k₁))))

/-- Flat row-append input stack in the complete alternative tree. -/
abbrev rowAppendInputStack : inner.K :=
  .inr
    (.inl
      (.inl rowAppendAux.tm.k₀))

/-- Flat row-append output stack in the complete alternative tree. -/
abbrev rowAppendOutputStack : inner.K :=
  .inr
    (.inl
      (.inl rowAppendAux.tm.k₁))

/-- Port-table append input stack in the complete alternative tree. -/
abbrev tableAppendInputStack : inner.K :=
  .inr
    (.inl
      (.inr (.inl tableAppendAux.tm.k₀)))

/-- Port-table append output stack in the complete alternative tree. -/
abbrev tableAppendOutputStack : inner.K :=
  .inr
    (.inl
      (.inr (.inl tableAppendAux.tm.k₁)))

/-- Scalar-addition entry label in the complete alternative tree. -/
abbrev scalarMainLabel : inner.Λ :=
  .inl (.inl (.inl scalarAux.tm.main))

/-- Attachment-shift entry label in the complete alternative tree. -/
abbrev attachmentShiftMainLabel : inner.Λ :=
  .inl
    (.inl
      (.inr (.inl attachmentShiftAux.tm.main)))

/-- Flat row-offset entry label in the complete alternative tree. -/
abbrev rowOffsetMainLabel : inner.Λ :=
  .inl
    (.inr
      (.inl
        (.inl rowOffsetAux.tm.main)))

/-- Nested table-offset entry label in the complete alternative tree. -/
abbrev tableOffsetMainLabel : inner.Λ :=
  .inl
    (.inr
      (.inl
        (.inr (.inl tableOffsetAux.tm.main))))

/-- Flat row-append entry label in the complete alternative tree. -/
abbrev rowAppendMainLabel : inner.Λ :=
  .inr
    (.inl
      (.inl rowAppendAux.tm.main))

/-- Port-table append entry label in the complete alternative tree. -/
abbrev tableAppendMainLabel : inner.Λ :=
  .inr
    (.inl
      (.inr (.inl tableAppendAux.tm.main)))

/-! ## Caller layout -/

/-- Caller-owned Boolean stacks. Indexed scalar and row constructors make
the retained first-record layout visible without fifteen unrelated stack
names. -/
inductive OuterStack
  | input
  | firstComponentReverse
  | firstComponent
  | firstScalar (field : ScalarField)
  | firstList (field : FirstListField)
  | retainScratch
  | fieldReverse
  | outputReverse
  | output
  deriving DecidableEq, Fintype

/-- Caller phases around product parsing, field routing, six client
invocations, cleanup, and final emission. -/
inductive OuterLabel
  | splitFirstToken
  | splitFirstPayload
  | restoreFirst
  | readFirstScalar (field : ScalarField) (stage : ScalarStage)
  | readFirstRow (field : RowField)
  | readFirstPort
  | readSecondScalar (field : ScalarField) (stage : ScalarStage)
  | readSecondRow (field : RowField)
  | readSecondPort
  | moveField (action : Action)
  | beginSimplePrefix (action : Action)
  | buildSimplePrefix (action : Action)
  | restoreSimplePrefix (action : Action)
  | beginAttachmentPrefix
  | buildAttachmentBoundary
  | restoreAttachmentBoundary
  | buildAttachmentVertex
  | restoreAttachmentVertex
  | returnDispatch
  | collect (action : Action)
  | clearFirstScalar (field : ScalarField)
  | clearFirstList (field : FirstListField)
  | emitOutput
  deriving DecidableEq, Fintype

/-- Finite caller control: one popped Boolean and the selected client
continuation. -/
structure OuterState where
  buffer : Option Bool
  action : Action
  deriving DecidableEq, Fintype

/-- Initial caller control. -/
def initialOuterState : OuterState where
  buffer := none
  action := .sum .flagCount

/-- Every caller-owned stack stores Boolean symbols. -/
abbrev outerAlphabet (_ : OuterStack) : Type :=
  Bool

/-- Complete host/subroutine layouts. -/
abbrev Stack :=
  TM2Subroutine.Stack inner OuterStack

abbrev StackAlphabet :=
  TM2Subroutine.StackAlphabet inner outerAlphabet

abbrev Label :=
  TM2Subroutine.Label inner OuterLabel

abbrev State :=
  TM2Subroutine.State inner OuterState

/-- Store one caller Boolean without disturbing the selected action or
inner finite control. -/
def storeOuter
    (state : State) (value : Option Bool) : State :=
  ({ state.1 with buffer := value }, state.2)

/-- Select one call continuation and clear the caller buffer. -/
def selectAction
    (state : State) (action : Action) : State :=
  ({ buffer := none, action := action }, state.2)

/-- Reset both finite controls at a client boundary or public halt. -/
def resetControls (_ : State) : State :=
  (initialOuterState, inner.initialState)

/-- Client selected by a field action. -/
def clientOfAction : Action → Client
  | .sum _ => .scalar
  | .shiftAttachment => .attachmentShift
  | .offsetRow _ => .rowOffset
  | .offsetTable => .tableOffset
  | .appendRow _ => .rowAppend
  | .appendTable => .tableAppend

/-- Retained first-record stack used to prefix a simple product input.
Attachment shifting has a dedicated nested-product builder. -/
def simpleSourceStack : Action → OuterStack
  | .sum field => .firstScalar field
  | .shiftAttachment => .firstScalar .boundaryCount
  | .offsetRow _ => .firstScalar .flagCount
  | .offsetTable => .firstScalar .flagCount
  | .appendRow field => .firstList (.row field)
  | .appendTable => .firstList .portFlag

/-- Enter the selected leaf from a completely initial inner state. -/
def clientMainLabel : Client → inner.Λ
  | .scalar => scalarMainLabel
  | .attachmentShift => attachmentShiftMainLabel
  | .rowOffset => rowOffsetMainLabel
  | .tableOffset => tableOffsetMainLabel
  | .rowAppend => rowAppendMainLabel
  | .tableAppend => tableAppendMainLabel

/-- Push one external Boolean onto a selected client's internal input
stack. -/
def pushClientBit
    (client : Client)
    (value : State → Bool)
    (next :
      Turing.TM2.Stmt StackAlphabet Label State) :
    Turing.TM2.Stmt StackAlphabet Label State :=
  match client with
  | .scalar =>
      .push (.inr scalarInputStack)
        (fun state =>
          scalarAux.inputAlphabet.invFun
            (value state))
        next
  | .attachmentShift =>
      .push (.inr attachmentShiftInputStack)
        (fun state =>
          attachmentShiftAux.inputAlphabet.invFun
            (value state))
        next
  | .rowOffset =>
      .push (.inr rowOffsetInputStack)
        (fun state =>
          rowOffsetAux.inputAlphabet.invFun
            (value state))
        next
  | .tableOffset =>
      .push (.inr tableOffsetInputStack)
        (fun state =>
          tableOffsetAux.inputAlphabet.invFun
            (value state))
        next
  | .rowAppend =>
      .push (.inr rowAppendInputStack)
        (fun state =>
          rowAppendAux.inputAlphabet.invFun
            (value state))
        next
  | .tableAppend =>
      .push (.inr tableAppendInputStack)
        (fun state =>
          tableAppendAux.inputAlphabet.invFun
            (value state))
        next

/-- Push a fixed physical bit sequence into the reverse output
accumulator. Bits are supplied in forward physical order. -/
def pushOutputBits
    (bits : List Bool)
    (next :
      Turing.TM2.Stmt StackAlphabet Label State) :
    Turing.TM2.Stmt StackAlphabet Label State :=
  match bits with
  | [] => next
  | bit :: remaining =>
      .push (.inl .outputReverse)
        (fun _ => bit)
        (pushOutputBits remaining next)

/-! ## Field-order continuations -/

def afterFirstScalar : ScalarField → OuterLabel
  | .flagCount => .readFirstScalar .vertexCount .token
  | .vertexCount => .readFirstScalar .boundaryCount .token
  | .boundaryCount => .readFirstScalar .circles .token
  | .circles => .readFirstRow .attach

def afterFirstRow : RowField → OuterLabel
  | .attach => .readFirstRow .pairing
  | .pairing => .readFirstRow .arity
  | .arity => .readFirstRow .boundaryFlag
  | .boundaryFlag => .readFirstPort

def afterScalarCollect : ScalarField → OuterLabel
  | .flagCount => .readSecondScalar .vertexCount .token
  | .vertexCount => .readSecondScalar .boundaryCount .token
  | .boundaryCount => .readSecondScalar .circles .token
  | .circles => .readSecondRow .attach

def afterSecondRowRead : RowField → OuterLabel
  | .attach => .moveField .shiftAttachment
  | .pairing => .moveField (.offsetRow .pairing)
  | .arity => .moveField (.appendRow .arity)
  | .boundaryFlag =>
      .moveField (.offsetRow .boundaryFlag)

/-- Ordinary row field corresponding to one of the two offset-row
subphases. -/
def offsetRowTarget : OffsetRowField → RowField
  | .pairing => .pairing
  | .boundaryFlag => .boundaryFlag

def afterRowAppend : RowField → OuterLabel
  | .attach => .readSecondRow .pairing
  | .pairing => .readSecondRow .arity
  | .arity => .readSecondRow .boundaryFlag
  | .boundaryFlag => .readSecondPort

def afterScalarClear : ScalarField → OuterLabel
  | .flagCount => .clearFirstScalar .vertexCount
  | .vertexCount => .clearFirstScalar .boundaryCount
  | .boundaryCount => .clearFirstScalar .circles
  | .circles => .clearFirstList (.row .attach)

def afterFirstListClear : FirstListField → OuterLabel
  | .row .attach => .clearFirstList (.row .pairing)
  | .row .pairing => .clearFirstList (.row .arity)
  | .row .arity => .clearFirstList (.row .boundaryFlag)
  | .row .boundaryFlag => .clearFirstList .portFlag
  | .portFlag => .emitOutput

/-! ## Product and record parsing statements -/

/-- Read one token prefix of the public first-component product frame. -/
def splitFirstTokenStatement :
    Turing.TM2.Stmt StackAlphabet Label State :=
  .pop (.inl .input) storeOuter
    (.branch (fun state => state.1.buffer.isSome)
      (.branch (fun state => state.1.buffer.getD false)
        (.goto fun _ => .inl .restoreFirst)
        (.goto fun _ => .inl .splitFirstPayload))
      .halt)

/-- Store one first-component payload bit in reverse order. -/
def splitFirstPayloadStatement :
    Turing.TM2.Stmt StackAlphabet Label State :=
  .pop (.inl .input) storeOuter
    (.branch (fun state => state.1.buffer.isSome)
      (.push (.inl .firstComponentReverse)
        (fun state => state.1.buffer.getD false)
        (.goto fun _ => .inl .splitFirstToken))
      .halt)

/-- Restore the first component to physical order on its private input
stack. -/
def restoreFirstStatement :
    Turing.TM2.Stmt StackAlphabet Label State :=
  .pop (.inl .firstComponentReverse) storeOuter
    (.branch (fun state => state.1.buffer.isSome)
      (.push (.inl .firstComponent)
        (fun state => state.1.buffer.getD false)
        (.goto fun _ => .inl .restoreFirst))
      (.goto fun _ =>
        .inl
          (.readFirstScalar .flagCount .token)))

/-- Continue after reading one inner-encoding bit from a first scalar. -/
def afterFirstScalarBit
    (field : ScalarField)
    (stage : ScalarStage) :
    Turing.TM2.Stmt StackAlphabet Label State :=
  match stage with
  | .token =>
      .branch (fun state => state.1.buffer.getD false)
        (.goto fun _ =>
          .inl (.readFirstScalar field .control))
        (.goto fun _ =>
          .inl (.readFirstScalar field .payload))
  | .payload =>
      .push (.inl (.firstScalar field))
        (fun state => state.1.buffer.getD false)
        (.goto fun _ =>
          .inl (.readFirstScalar field .token))
  | .control =>
      .branch (fun state => state.1.buffer.getD false)
        (.goto fun _ =>
          .inl (.readFirstScalar field .done))
        (.goto fun _ =>
          .inl (.readFirstScalar field .token))
  | .done =>
      .goto fun _ =>
        .inl (.readFirstScalar field .done)

/-- Scan one doubly framed singleton scalar from the first record and retain
only its raw payload word. -/
def readFirstScalarStatement
    (field : ScalarField)
    (stage : ScalarStage) :
    Turing.TM2.Stmt StackAlphabet Label State :=
  .pop (.inl .firstComponent) storeOuter
    (.branch (fun state => state.1.buffer.isSome)
      (.branch (fun state => state.1.buffer.getD false)
        (.pop (.inl .firstComponent) storeOuter
          (.branch (fun state => state.1.buffer.isSome)
            (.goto fun _ => .inl (afterFirstScalar field))
            .halt))
        (.pop (.inl .firstComponent) storeOuter
          (.branch (fun state => state.1.buffer.isSome)
            (afterFirstScalarBit field stage)
            .halt)))
      .halt)

/-- Unframe one fixed first-record row into its complete reversed row
encoding. -/
def readFirstRowStatement
    (field : RowField) :
    Turing.TM2.Stmt StackAlphabet Label State :=
  .pop (.inl .firstComponent) storeOuter
    (.branch (fun state => state.1.buffer.isSome)
      (.branch (fun state => state.1.buffer.getD false)
        (.pop (.inl .firstComponent) storeOuter
          (.branch (fun state => state.1.buffer.isSome)
            (.goto fun _ => .inl (afterFirstRow field))
            .halt))
        (.pop (.inl .firstComponent) storeOuter
          (.branch (fun state => state.1.buffer.isSome)
            (.push
              (.inl (.firstList (.row field)))
              (fun state =>
                state.1.buffer.getD false)
              (.goto fun _ =>
                .inl (.readFirstRow field)))
            .halt)))
      .halt)

/-- Retain the complete first port-table tail in reverse order. -/
def readFirstPortStatement :
    Turing.TM2.Stmt StackAlphabet Label State :=
  .pop (.inl .firstComponent) storeOuter
    (.branch (fun state => state.1.buffer.isSome)
      (.push (.inl (.firstList .portFlag))
        (fun state => state.1.buffer.getD false)
        (.goto fun _ => .inl .readFirstPort))
      (.goto fun _ =>
        .inl
          (.readSecondScalar .flagCount .token)))

/-- Continue after reading one inner-encoding bit from a second scalar. -/
def afterSecondScalarBit
    (field : ScalarField)
    (stage : ScalarStage) :
    Turing.TM2.Stmt StackAlphabet Label State :=
  match stage with
  | .token =>
      .branch (fun state => state.1.buffer.getD false)
        (.goto fun _ =>
          .inl (.readSecondScalar field .control))
        (.goto fun _ =>
          .inl (.readSecondScalar field .payload))
  | .payload =>
      .push (.inl .fieldReverse)
        (fun state => state.1.buffer.getD false)
        (.goto fun _ =>
          .inl (.readSecondScalar field .token))
  | .control =>
      .branch (fun state => state.1.buffer.getD false)
        (.goto fun _ =>
          .inl (.readSecondScalar field .done))
        (.goto fun _ =>
          .inl (.readSecondScalar field .token))
  | .done =>
      .goto fun _ =>
        .inl (.readSecondScalar field .done)

/-- Scan one doubly framed singleton scalar from the second record. -/
def readSecondScalarStatement
    (field : ScalarField)
    (stage : ScalarStage) :
    Turing.TM2.Stmt StackAlphabet Label State :=
  .pop (.inl .input) storeOuter
    (.branch (fun state => state.1.buffer.isSome)
      (.branch (fun state => state.1.buffer.getD false)
        (.pop (.inl .input) storeOuter
          (.branch (fun state => state.1.buffer.isSome)
            (.goto fun _ =>
              .inl (.moveField (.sum field)))
            .halt))
        (.pop (.inl .input) storeOuter
          (.branch (fun state => state.1.buffer.isSome)
            (afterSecondScalarBit field stage)
            .halt)))
      .halt)

/-- Unframe one fixed second-record row into the common reverse work
stack. -/
def readSecondRowStatement
    (field : RowField) :
    Turing.TM2.Stmt StackAlphabet Label State :=
  .pop (.inl .input) storeOuter
    (.branch (fun state => state.1.buffer.isSome)
      (.branch (fun state => state.1.buffer.getD false)
        (.pop (.inl .input) storeOuter
          (.branch (fun state => state.1.buffer.isSome)
            (.goto fun _ =>
              .inl (afterSecondRowRead field))
            .halt))
        (.pop (.inl .input) storeOuter
          (.branch (fun state => state.1.buffer.isSome)
            (.push (.inl .fieldReverse)
              (fun state =>
                state.1.buffer.getD false)
              (.goto fun _ =>
                .inl (.readSecondRow field)))
            .halt)))
      .halt)

/-- Move the complete second port-table tail into the common reverse work
stack. -/
def readSecondPortStatement :
    Turing.TM2.Stmt StackAlphabet Label State :=
  .pop (.inl .input) storeOuter
    (.branch (fun state => state.1.buffer.isSome)
      (.push (.inl .fieldReverse)
        (fun state => state.1.buffer.getD false)
        (.goto fun _ => .inl .readSecondPort))
      (.goto fun _ =>
        .inl (.moveField .offsetTable)))

/-! ## Client-input construction -/

/-- Restore the current second-field word onto the selected client input
stack. -/
def moveFieldStatement
    (action : Action) :
    Turing.TM2.Stmt StackAlphabet Label State :=
  .pop (.inl .fieldReverse) storeOuter
    (.branch (fun state => state.1.buffer.isSome)
      (pushClientBit (clientOfAction action)
        (fun state => state.1.buffer.getD false)
        (.goto fun _ => .inl (.moveField action)))
      (.load (fun state => selectAction state action)
        (.goto fun _ =>
          .inl
            (match action with
            | .shiftAttachment =>
                .beginAttachmentPrefix
            | _ => .beginSimplePrefix action))))

/-- Push the final delimiter of a simple first-component product frame. -/
def beginSimplePrefixStatement
    (action : Action) :
    Turing.TM2.Stmt StackAlphabet Label State :=
  pushClientBit (clientOfAction action)
    (fun _ => true)
    (.goto fun _ =>
      .inl (.buildSimplePrefix action))

/-- Prefix one retained first-record word while copying it to restoration
scratch. -/
def buildSimplePrefixStatement
    (action : Action) :
    Turing.TM2.Stmt StackAlphabet Label State :=
  .pop (.inl (simpleSourceStack action)) storeOuter
    (.branch (fun state => state.1.buffer.isSome)
      (.push (.inl .retainScratch)
        (fun state => state.1.buffer.getD false)
        (pushClientBit (clientOfAction action)
          (fun state => state.1.buffer.getD false)
          (pushClientBit (clientOfAction action)
            (fun _ => false)
            (.goto fun _ =>
              .inl (.buildSimplePrefix action)))))
      (.goto fun _ =>
        .inl (.restoreSimplePrefix action)))

/-- Restore a retained first-record word after product construction. -/
def restoreSimplePrefixStatement
    (action : Action) :
    Turing.TM2.Stmt StackAlphabet Label State :=
  .pop (.inl .retainScratch) storeOuter
    (.branch (fun state => state.1.buffer.isSome)
      (.push (.inl (simpleSourceStack action))
        (fun state => state.1.buffer.getD false)
        (.goto fun _ =>
          .inl (.restoreSimplePrefix action)))
      (.load
        (fun state =>
          ({ state.1 with buffer := none },
            inner.initialState))
        (.goto fun _ =>
          .inr
            (clientMainLabel
              (clientOfAction action)))))

/-- Begin the outer product frame of the nested attachment-shift input. -/
def beginAttachmentPrefixStatement :
    Turing.TM2.Stmt StackAlphabet Label State :=
  pushClientBit .attachmentShift
    (fun _ => true)
    (.goto fun _ =>
      .inl .buildAttachmentBoundary)

/-- Prefix the retained boundary word as the final part of the packed offset
pair. -/
def buildAttachmentBoundaryStatement :
    Turing.TM2.Stmt StackAlphabet Label State :=
  .pop (.inl (.firstScalar .boundaryCount))
      storeOuter
    (.branch (fun state => state.1.buffer.isSome)
      (.push (.inl .retainScratch)
        (fun state => state.1.buffer.getD false)
        (pushClientBit .attachmentShift
          (fun state => state.1.buffer.getD false)
          (pushClientBit .attachmentShift
            (fun _ => false)
            (.goto fun _ =>
              .inl .buildAttachmentBoundary))))
      (.goto fun _ =>
        .inl .restoreAttachmentBoundary))

/-- Restore the retained boundary word, then prefix the inner product
delimiter as one outer payload bit. -/
def restoreAttachmentBoundaryStatement :
    Turing.TM2.Stmt StackAlphabet Label State :=
  .pop (.inl .retainScratch) storeOuter
    (.branch (fun state => state.1.buffer.isSome)
      (.push (.inl (.firstScalar .boundaryCount))
        (fun state => state.1.buffer.getD false)
        (.goto fun _ =>
          .inl .restoreAttachmentBoundary))
      (pushClientBit .attachmentShift
        (fun _ => true)
        (pushClientBit .attachmentShift
          (fun _ => false)
          (.goto fun _ =>
            .inl .buildAttachmentVertex))))

/-- Prefix the retained vertex word through both nested product frames. -/
def buildAttachmentVertexStatement :
    Turing.TM2.Stmt StackAlphabet Label State :=
  .pop (.inl (.firstScalar .vertexCount))
      storeOuter
    (.branch (fun state => state.1.buffer.isSome)
      (.push (.inl .retainScratch)
        (fun state => state.1.buffer.getD false)
        (pushClientBit .attachmentShift
          (fun state => state.1.buffer.getD false)
          (pushClientBit .attachmentShift
            (fun _ => false)
            (pushClientBit .attachmentShift
              (fun _ => false)
              (pushClientBit .attachmentShift
                (fun _ => false)
                (.goto fun _ =>
                  .inl .buildAttachmentVertex))))))
      (.goto fun _ =>
        .inl .restoreAttachmentVertex))

/-- Restore the retained vertex word and enter the attachment-shift leaf. -/
def restoreAttachmentVertexStatement :
    Turing.TM2.Stmt StackAlphabet Label State :=
  .pop (.inl .retainScratch) storeOuter
    (.branch (fun state => state.1.buffer.isSome)
      (.push (.inl (.firstScalar .vertexCount))
        (fun state => state.1.buffer.getD false)
        (.goto fun _ =>
          .inl .restoreAttachmentVertex))
      (.load
        (fun state =>
          ({ state.1 with buffer := none },
            inner.initialState))
        (.goto fun _ =>
          .inr attachmentShiftMainLabel)))

/-! ## Client-output collection -/

def storeScalarOutput
    (state : State)
    (value :
      Option
        (scalarAux.tm.Γ scalarAux.tm.k₁)) : State :=
  ({ state.1 with
      buffer := value.map scalarAux.outputAlphabet },
    state.2)

def storeAttachmentShiftOutput
    (state : State)
    (value :
      Option
        (attachmentShiftAux.tm.Γ
          attachmentShiftAux.tm.k₁)) : State :=
  ({ state.1 with
      buffer :=
        value.map attachmentShiftAux.outputAlphabet },
    state.2)

def storeRowOffsetOutput
    (state : State)
    (value :
      Option
        (rowOffsetAux.tm.Γ rowOffsetAux.tm.k₁)) :
    State :=
  ({ state.1 with
      buffer := value.map rowOffsetAux.outputAlphabet },
    state.2)

def storeTableOffsetOutput
    (state : State)
    (value :
      Option
        (tableOffsetAux.tm.Γ
          tableOffsetAux.tm.k₁)) : State :=
  ({ state.1 with
      buffer :=
        value.map tableOffsetAux.outputAlphabet },
    state.2)

def storeRowAppendOutput
    (state : State)
    (value :
      Option
        (rowAppendAux.tm.Γ rowAppendAux.tm.k₁)) :
    State :=
  ({ state.1 with
      buffer := value.map rowAppendAux.outputAlphabet },
    state.2)

def storeTableAppendOutput
    (state : State)
    (value :
      Option
        (tableAppendAux.tm.Γ
          tableAppendAux.tm.k₁)) : State :=
  ({ state.1 with
      buffer :=
        value.map tableAppendAux.outputAlphabet },
    state.2)

/-- Fixed physical suffix after all raw payload bits of a singleton scalar
field. -/
abbrev singletonControlSuffix : List Bool :=
  TM2BinaryShapeRecord.RecordWords.singletonControlSuffix

/-- Collect a selected client output and route to its field-level
continuation. -/
def collectStatement
    (action : Action) :
    Turing.TM2.Stmt StackAlphabet Label State :=
  match action with
  | .sum field =>
      .pop (.inr scalarOutputStack) storeScalarOutput
        (.branch (fun state => state.1.buffer.isSome)
          (pushOutputBits
            [false, false, false]
            (.push (.inl .outputReverse)
              (fun state =>
                state.1.buffer.getD false)
              (.goto fun _ =>
                .inl (.collect (.sum field)))))
          (pushOutputBits singletonControlSuffix
            (.load resetControls
              (.goto fun _ =>
                .inl (afterScalarCollect field)))))
  | .shiftAttachment =>
      .pop (.inr attachmentShiftOutputStack)
          storeAttachmentShiftOutput
        (.branch (fun state => state.1.buffer.isSome)
          (.push (.inl .fieldReverse)
            (fun state => state.1.buffer.getD false)
            (.goto fun _ =>
              .inl (.collect .shiftAttachment)))
          (.load resetControls
            (.goto fun _ =>
              .inl
                (.moveField
                  (.appendRow .attach)))))
  | .offsetRow field =>
      .pop (.inr rowOffsetOutputStack)
          storeRowOffsetOutput
        (.branch (fun state => state.1.buffer.isSome)
          (.push (.inl .fieldReverse)
            (fun state => state.1.buffer.getD false)
            (.goto fun _ =>
              .inl (.collect (.offsetRow field))))
          (.load resetControls
            (.goto fun _ =>
              .inl
                (.moveField
                  (.appendRow
                    (offsetRowTarget field))))))
  | .offsetTable =>
      .pop (.inr tableOffsetOutputStack)
          storeTableOffsetOutput
        (.branch (fun state => state.1.buffer.isSome)
          (.push (.inl .fieldReverse)
            (fun state => state.1.buffer.getD false)
            (.goto fun _ =>
              .inl (.collect .offsetTable)))
          (.load resetControls
            (.goto fun _ =>
              .inl (.moveField .appendTable))))
  | .appendRow field =>
      .pop (.inr rowAppendOutputStack)
          storeRowAppendOutput
        (.branch (fun state => state.1.buffer.isSome)
          (pushOutputBits [false]
            (.push (.inl .outputReverse)
              (fun state =>
                state.1.buffer.getD false)
              (.goto fun _ =>
                .inl (.collect (.appendRow field)))))
          (pushOutputBits [true, false]
            (.load resetControls
              (.goto fun _ =>
                .inl (afterRowAppend field)))))
  | .appendTable =>
      .pop (.inr tableAppendOutputStack)
          storeTableAppendOutput
        (.branch (fun state => state.1.buffer.isSome)
          (.push (.inl .outputReverse)
            (fun state => state.1.buffer.getD false)
            (.goto fun _ =>
              .inl (.collect .appendTable)))
          (.load resetControls
            (.goto fun _ =>
              .inl
                (.clearFirstScalar .flagCount))))

/-! ## Cleanup and output -/

def clearFirstScalarStatement
    (field : ScalarField) :
    Turing.TM2.Stmt StackAlphabet Label State :=
  .pop (.inl (.firstScalar field)) storeOuter
    (.branch (fun state => state.1.buffer.isSome)
      (.goto fun _ =>
        .inl (.clearFirstScalar field))
      (.goto fun _ =>
        .inl (afterScalarClear field)))

def clearFirstListStatement
    (field : FirstListField) :
    Turing.TM2.Stmt StackAlphabet Label State :=
  .pop (.inl (.firstList field)) storeOuter
    (.branch (fun state => state.1.buffer.isSome)
      (.goto fun _ =>
        .inl (.clearFirstList field))
      (.goto fun _ =>
        .inl (afterFirstListClear field)))

def emitOutputStatement :
    Turing.TM2.Stmt StackAlphabet Label State :=
  .pop (.inl .outputReverse) storeOuter
    (.branch (fun state => state.1.buffer.isSome)
      (.push (.inl .output)
        (fun state => state.1.buffer.getD false)
        (.goto fun _ => .inl .emitOutput))
      (.load resetControls .halt))

/-! ## Complete finite program -/

/-- Complete caller program. `returnDispatch` is the single return address
for every embedded leaf. -/
def outerProgram :
    OuterLabel →
      Turing.TM2.Stmt StackAlphabet Label State
  | .splitFirstToken => splitFirstTokenStatement
  | .splitFirstPayload => splitFirstPayloadStatement
  | .restoreFirst => restoreFirstStatement
  | .readFirstScalar field stage =>
      readFirstScalarStatement field stage
  | .readFirstRow field =>
      readFirstRowStatement field
  | .readFirstPort => readFirstPortStatement
  | .readSecondScalar field stage =>
      readSecondScalarStatement field stage
  | .readSecondRow field =>
      readSecondRowStatement field
  | .readSecondPort => readSecondPortStatement
  | .moveField action => moveFieldStatement action
  | .beginSimplePrefix action =>
      beginSimplePrefixStatement action
  | .buildSimplePrefix action =>
      buildSimplePrefixStatement action
  | .restoreSimplePrefix action =>
      restoreSimplePrefixStatement action
  | .beginAttachmentPrefix =>
      beginAttachmentPrefixStatement
  | .buildAttachmentBoundary =>
      buildAttachmentBoundaryStatement
  | .restoreAttachmentBoundary =>
      restoreAttachmentBoundaryStatement
  | .buildAttachmentVertex =>
      buildAttachmentVertexStatement
  | .restoreAttachmentVertex =>
      restoreAttachmentVertexStatement
  | .returnDispatch =>
      .goto fun state =>
        .inl (.collect state.1.action)
  | .collect action => collectStatement action
  | .clearFirstScalar field =>
      clearFirstScalarStatement field
  | .clearFirstList field =>
      clearFirstListStatement field
  | .emitOutput => emitOutputStatement

/-- Complete fixed-record router with all six clients embedded as one
returning alternative subroutine. -/
abbrev machine : Turing.FinTM2 := by
  letI : DecidableEq inner.K :=
    inner.kDecidableEq
  letI : Fintype inner.K :=
    inner.kFin
  letI : Fintype inner.Λ :=
    inner.ΛFin
  letI : Fintype inner.σ :=
    inner.σFin
  exact
    { K := Stack
      k₀ := .inl .input
      k₁ := .inl .output
      Γ := StackAlphabet
      Λ := Label
      main := .inl .splitFirstToken
      σ := State
      initialState :=
        (initialOuterState,
          inner.initialState)
      m :=
        TM2Subroutine.program inner
          outerAlphabet .returnDispatch
          outerProgram }

/-! ## Explicit complete configurations -/

/-- Human-readable contents of every caller-owned stack. -/
structure OuterContents where
  input : List Bool
  firstComponentReverse : List Bool
  firstComponent : List Bool
  firstScalar : ScalarField → List Bool
  firstList : FirstListField → List Bool
  retainScratch : List Bool
  fieldReverse : List Bool
  outputReverse : List Bool
  output : List Bool

/-- Replace one named caller stack while leaving every other caller stack
literal. Indexed fields are updated only at the selected index. -/
def OuterContents.set
    (contents : OuterContents)
    (stack : OuterStack)
    (replacement : List Bool) :
    OuterContents :=
  match stack with
  | .input =>
      { contents with input := replacement }
  | .firstComponentReverse =>
      { contents with
          firstComponentReverse := replacement }
  | .firstComponent =>
      { contents with firstComponent := replacement }
  | .firstScalar field =>
      { contents with
          firstScalar :=
            Function.update contents.firstScalar
              field replacement }
  | .firstList field =>
      { contents with
          firstList :=
            Function.update contents.firstList
              field replacement }
  | .retainScratch =>
      { contents with retainScratch := replacement }
  | .fieldReverse =>
      { contents with fieldReverse := replacement }
  | .outputReverse =>
      { contents with outputReverse := replacement }
  | .output =>
      { contents with output := replacement }

/-- Standard private-stack contents for one public input word. -/
def initialContents (input : List Bool) :
    OuterContents where
  input := input
  firstComponentReverse := []
  firstComponent := []
  firstScalar := fun _ => []
  firstList := fun _ => []
  retainScratch := []
  fieldReverse := []
  outputReverse := []
  output := []

/-- Interpret human-readable caller contents as a dependent stack family. -/
def callerStacks
    (contents : OuterContents) :
    OuterStack → List Bool
  | .input => contents.input
  | .firstComponentReverse =>
      contents.firstComponentReverse
  | .firstComponent => contents.firstComponent
  | .firstScalar field => contents.firstScalar field
  | .firstList field => contents.firstList field
  | .retainScratch => contents.retainScratch
  | .fieldReverse => contents.fieldReverse
  | .outputReverse => contents.outputReverse
  | .output => contents.output

/-- Empty complete six-client stack family. -/
def emptyInnerStacks :
    ∀ stack : inner.K,
      List (inner.Γ stack) :=
  fun _ => []

/-- Complete stack family with caller and alternative stacks explicit. -/
@[simp]
def recordStacks
    (contents : OuterContents)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    ∀ stack : Stack,
      List (StackAlphabet stack)
  | .inl stack => callerStacks contents stack
  | .inr stack => innerStacks stack

/-- The explicit caller-visible invariant is exactly the generic returning
subroutine stack layout. -/
theorem recordStacks_eq_liftStacks
    (contents : OuterContents)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    recordStacks contents innerStacks =
      TM2Subroutine.liftStacks inner outerAlphabet
        (callerStacks contents) innerStacks := by
  funext stack
  cases stack <;> rfl

/-- Caller-visible complete configuration vocabulary. -/
def cfg
    (label : Label)
    (outerState : OuterState)
    (contents : OuterContents)
    (innerState : inner.σ)
    (innerStacks :
      ∀ stack : inner.K,
        List (inner.Γ stack)) :
    machine.Cfg where
  l := some label
  var := (outerState, innerState)
  stk := recordStacks contents innerStacks

end

end Undec.Core.Holant.Complexity.TM2BinaryDisjointRecord
