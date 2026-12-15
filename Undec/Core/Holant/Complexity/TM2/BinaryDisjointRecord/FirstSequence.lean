module

public import Undec.Core.Holant.Complexity.TM2.BinaryDisjointRecord.FirstStorage

/-!
# Complete first-record retention

This module composes the public product parser with all nine first-record
retention phases.  The resulting endpoint is the canonical
`FirstStorage.contents` invariant consumed by the second-record router.

Intermediate stack families are named explicitly.  This makes it easy to
audit that each field is initially empty, written exactly once, and never
altered by a later first-record phase.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2BinaryDisjointRecord

open Turing

noncomputable section

namespace FirstParse

/-! ## Progressive scalar storage -/

def scalar0 : ScalarField → List Bool :=
  fun _ => []

@[simp]
theorem scalar0_eq_empty :
    scalar0 = fun _ => [] :=
  rfl

def scalar1 (record : RecordWords) :
    ScalarField → List Bool :=
  Function.update scalar0 .flagCount
    record.flagCount.reverse

def scalar2 (record : RecordWords) :
    ScalarField → List Bool :=
  Function.update (scalar1 record) .vertexCount
    record.vertexCount.reverse

def scalar3 (record : RecordWords) :
    ScalarField → List Bool :=
  Function.update (scalar2 record) .boundaryCount
    record.boundaryCount.reverse

def scalar4 (record : RecordWords) :
    ScalarField → List Bool :=
  Function.update (scalar3 record) .circles
    record.circles.reverse

@[simp]
theorem scalar0_prepare :
    Function.update scalar0 .flagCount [] =
      scalar0 := by
  rw [show [] = scalar0 .flagCount by rfl,
    Function.update_eq_self]

@[simp]
theorem scalar1_prepare (record : RecordWords) :
    Function.update (scalar1 record)
        .vertexCount [] =
      scalar1 record := by
  rw [show [] = scalar1 record .vertexCount by
    simp [scalar1]]
  rw [Function.update_eq_self]

@[simp]
theorem scalar2_prepare (record : RecordWords) :
    Function.update (scalar2 record)
        .boundaryCount [] =
      scalar2 record := by
  rw [show [] = scalar2 record .boundaryCount by
    simp [scalar2, scalar1]]
  rw [Function.update_eq_self]

@[simp]
theorem scalar3_prepare (record : RecordWords) :
    Function.update (scalar3 record)
        .circles [] =
      scalar3 record := by
  rw [show [] = scalar3 record .circles by
    simp [scalar3, scalar2, scalar1]]
  rw [Function.update_eq_self]

theorem scalar0_store (record : RecordWords) :
    Function.update scalar0 .flagCount
        record.flagCount.reverse =
      scalar1 record :=
  rfl

theorem scalar1_store (record : RecordWords) :
    Function.update (scalar1 record) .vertexCount
        record.vertexCount.reverse =
      scalar2 record :=
  rfl

theorem scalar2_store (record : RecordWords) :
    Function.update (scalar2 record) .boundaryCount
        record.boundaryCount.reverse =
      scalar3 record :=
  rfl

theorem scalar3_store (record : RecordWords) :
    Function.update (scalar3 record) .circles
        record.circles.reverse =
      scalar4 record :=
  rfl

@[simp]
theorem scalar4_eq_storage
    (record : RecordWords) :
    scalar4 record =
      FirstStorage.scalarStacks record := by
  funext field
  cases field <;>
    simp [scalar4, scalar3, scalar2, scalar1,
      FirstStorage.scalarStacks,
      FirstStorage.scalarWord]

/-! ## Progressive row/table storage -/

def list0 : FirstListField → List Bool :=
  fun _ => []

@[simp]
theorem list0_eq_empty :
    list0 = fun _ => [] :=
  rfl

def list1 (record : RecordWords) :
    FirstListField → List Bool :=
  Function.update list0 (.row .attach)
    (RecordWords.rowEncoding.encode
      record.attach).reverse

def list2 (record : RecordWords) :
    FirstListField → List Bool :=
  Function.update (list1 record) (.row .pairing)
    (RecordWords.rowEncoding.encode
      record.pairing).reverse

def list3 (record : RecordWords) :
    FirstListField → List Bool :=
  Function.update (list2 record) (.row .arity)
    (RecordWords.rowEncoding.encode
      record.arity).reverse

def list4 (record : RecordWords) :
    FirstListField → List Bool :=
  Function.update (list3 record)
    (.row .boundaryFlag)
    (RecordWords.rowEncoding.encode
      record.boundaryFlag).reverse

def list5 (record : RecordWords) :
    FirstListField → List Bool :=
  Function.update (list4 record) .portFlag
    (RecordWords.tailEncoding record).reverse

@[simp]
theorem list0_prepare :
    Function.update list0 (.row .attach) [] =
      list0 := by
  rw [show [] = list0 (.row .attach) by rfl,
    Function.update_eq_self]

@[simp]
theorem list1_prepare (record : RecordWords) :
    Function.update (list1 record)
        (.row .pairing) [] =
      list1 record := by
  rw [show [] = list1 record (.row .pairing) by
    simp [list1]]
  rw [Function.update_eq_self]

@[simp]
theorem list2_prepare (record : RecordWords) :
    Function.update (list2 record)
        (.row .arity) [] =
      list2 record := by
  rw [show [] = list2 record (.row .arity) by
    simp [list2, list1]]
  rw [Function.update_eq_self]

@[simp]
theorem list3_prepare (record : RecordWords) :
    Function.update (list3 record)
        (.row .boundaryFlag) [] =
      list3 record := by
  rw [show [] =
      list3 record (.row .boundaryFlag) by
    simp [list3, list2, list1]]
  rw [Function.update_eq_self]

@[simp]
theorem list4_prepare (record : RecordWords) :
    Function.update (list4 record) .portFlag [] =
      list4 record := by
  rw [show [] = list4 record .portFlag by
    simp [list4, list3, list2, list1]]
  rw [Function.update_eq_self]

theorem list0_store (record : RecordWords) :
    Function.update list0 (.row .attach)
        (RecordWords.rowEncoding.encode
          record.attach).reverse =
      list1 record :=
  rfl

theorem list1_store (record : RecordWords) :
    Function.update (list1 record) (.row .pairing)
        (RecordWords.rowEncoding.encode
          record.pairing).reverse =
      list2 record :=
  rfl

theorem list2_store (record : RecordWords) :
    Function.update (list2 record) (.row .arity)
        (RecordWords.rowEncoding.encode
          record.arity).reverse =
      list3 record :=
  rfl

theorem list3_store (record : RecordWords) :
    Function.update (list3 record)
        (.row .boundaryFlag)
        (RecordWords.rowEncoding.encode
          record.boundaryFlag).reverse =
      list4 record :=
  rfl

theorem list4_store (record : RecordWords) :
    Function.update (list4 record) .portFlag
        (RecordWords.tailEncoding record).reverse =
      list5 record :=
  rfl

@[simp]
theorem list5_eq_storage
    (record : RecordWords) :
    list5 record =
      FirstStorage.listStacks record := by
  funext field
  cases field with
  | row field =>
      cases field <;>
        simp [list5, list4, list3, list2,
          list1, FirstStorage.listStacks,
          FirstStorage.listWord, FirstStorage.row]
  | portFlag =>
      simp [list5, list4, list3, list2,
        list1, FirstStorage.listStacks,
        FirstStorage.listWord]

/-! ## Stable parser contents -/

/-- Caller contents during first-record parsing. -/
def contents
    (base : OuterContents)
    (publicInput firstInput : List Bool)
    (scalars : ScalarField → List Bool)
    (lists : FirstListField → List Bool) :
    OuterContents :=
  { base with
    input := publicInput
    firstComponentReverse := []
    firstComponent := firstInput
    firstScalar := scalars
    firstList := lists
    retainScratch := []
    fieldReverse := [] }

end FirstParse

/-! ## Four scalar retention passes -/

/-- Exact first-record scalar-retention budget. -/
def firstScalarSequenceTime
    (record : RecordWords) : ℕ :=
  (2 * record.flagCount.length + 5) +
    (2 * record.vertexCount.length + 5) +
    (2 * record.boundaryCount.length + 5) +
    (2 * record.circles.length + 5)

/-- Retain all four first-record scalar words. -/
def firstScalarSequence_evalsInTime
    (base : OuterContents)
    (outerState : OuterState)
    (first : RecordWords)
    (publicInput : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg
        (.inl
          (.readFirstScalar
            .flagCount .token))
        outerState
        (FirstParse.contents base publicInput
          (FirstStorage.scalarPrefix first ++
            FirstStorage.rowTableSuffix first)
          FirstParse.scalar0 FirstParse.list0)
        inner.initialState emptyInnerStacks)
      (some
        (cfg (.inl (.readFirstRow .attach))
          { outerState with buffer := some false }
          (FirstParse.contents base publicInput
            (FirstStorage.rowTableSuffix first)
            (FirstParse.scalar4 first)
            FirstParse.list0)
          inner.initialState emptyInnerStacks))
      (firstScalarSequenceTime first) := by
  have flag :=
    firstScalarField_evalsInTime
      (FirstParse.contents base publicInput []
        FirstParse.scalar0 FirstParse.list0)
      outerState .flagCount first.flagCount
      (RecordWords.fieldFrame [first.vertexCount] ++
        RecordWords.fieldFrame [first.boundaryCount] ++
        RecordWords.fieldFrame [first.circles] ++
        FirstStorage.rowTableSuffix first)
      [] inner.initialState emptyInnerStacks
  have vertex :=
    firstScalarField_evalsInTime
      (FirstParse.contents base publicInput []
        (FirstParse.scalar1 first) FirstParse.list0)
      { outerState with buffer := some false }
      .vertexCount first.vertexCount
      (RecordWords.fieldFrame [first.boundaryCount] ++
        RecordWords.fieldFrame [first.circles] ++
        FirstStorage.rowTableSuffix first)
      [] inner.initialState emptyInnerStacks
  have boundary :=
    firstScalarField_evalsInTime
      (FirstParse.contents base publicInput []
        (FirstParse.scalar2 first) FirstParse.list0)
      { outerState with buffer := some false }
      .boundaryCount first.boundaryCount
      (RecordWords.fieldFrame [first.circles] ++
        FirstStorage.rowTableSuffix first)
      [] inner.initialState emptyInnerStacks
  have circles :=
    firstScalarField_evalsInTime
      (FirstParse.contents base publicInput []
        (FirstParse.scalar3 first) FirstParse.list0)
      { outerState with buffer := some false }
      .circles first.circles
      (FirstStorage.rowTableSuffix first)
      [] inner.initialState emptyInnerStacks
  simp only [FirstParse.contents,
    FirstParse.scalar0_prepare,
    List.append_nil,
    FirstParse.scalar0_store] at flag
  simp only [FirstParse.contents,
    FirstParse.scalar1_prepare,
    List.append_nil,
    FirstParse.scalar1_store] at vertex
  simp only [FirstParse.contents,
    FirstParse.scalar2_prepare,
    List.append_nil,
    FirstParse.scalar2_store] at boundary
  simp only [FirstParse.contents,
    FirstParse.scalar3_prepare,
    List.append_nil,
    FirstParse.scalar3_store] at circles
  simp only [afterFirstScalar, List.append_assoc] at flag vertex boundary circles
  have firstTwo :=
    StateTransition.EvalsToInTime.trans machine.step _ _ _ _ _
      flag
      vertex
  have firstThree :=
    StateTransition.EvalsToInTime.trans machine.step _ _ _ _ _
      firstTwo
      boundary
  have complete :=
    StateTransition.EvalsToInTime.trans machine.step _ _ _ _ _
      firstThree
      circles
  simpa [firstScalarSequenceTime,
    FirstParse.contents,
    FirstStorage.scalarPrefix,
    Nat.add_comm, Nat.add_left_comm,
    Nat.add_assoc] using complete

/-! ## Four fixed-row retention passes -/

/-- Exact first-record fixed-row retention budget. -/
def firstRowSequenceTime
    (record : RecordWords) : ℕ :=
  (RecordWords.rowEncoding.size record.attach + 1) +
    (RecordWords.rowEncoding.size record.pairing + 1) +
    (RecordWords.rowEncoding.size record.arity + 1) +
    (RecordWords.rowEncoding.size
      record.boundaryFlag + 1)

/-- Retain all four complete first-record fixed-row encodings. -/
def firstRowSequence_evalsInTime
    (base : OuterContents)
    (outerState : OuterState)
    (first : RecordWords)
    (publicInput : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg (.inl (.readFirstRow .attach))
        outerState
        (FirstParse.contents base publicInput
          (FirstStorage.rowTableSuffix first)
          (FirstParse.scalar4 first)
          FirstParse.list0)
        inner.initialState emptyInnerStacks)
      (some
        (cfg (.inl .readFirstPort)
          { outerState with buffer := some false }
          (FirstParse.contents base publicInput
            (RecordWords.tailEncoding first)
            (FirstParse.scalar4 first)
            (FirstParse.list4 first))
          inner.initialState emptyInnerStacks))
      (firstRowSequenceTime first) := by
  have attach :=
    firstCanonicalRow_evalsInTime
      (FirstParse.contents base publicInput []
        (FirstParse.scalar4 first)
        FirstParse.list0)
      outerState .attach first.attach
      (RecordWords.fieldFrame first.pairing ++
        RecordWords.fieldFrame first.arity ++
        RecordWords.fieldFrame first.boundaryFlag ++
        RecordWords.tailEncoding first)
      [] inner.initialState emptyInnerStacks
  have pairing :=
    firstCanonicalRow_evalsInTime
      (FirstParse.contents base publicInput []
        (FirstParse.scalar4 first)
        (FirstParse.list1 first))
      { outerState with buffer := some false }
      .pairing first.pairing
      (RecordWords.fieldFrame first.arity ++
        RecordWords.fieldFrame first.boundaryFlag ++
        RecordWords.tailEncoding first)
      [] inner.initialState emptyInnerStacks
  have arity :=
    firstCanonicalRow_evalsInTime
      (FirstParse.contents base publicInput []
        (FirstParse.scalar4 first)
        (FirstParse.list2 first))
      { outerState with buffer := some false }
      .arity first.arity
      (RecordWords.fieldFrame first.boundaryFlag ++
        RecordWords.tailEncoding first)
      [] inner.initialState emptyInnerStacks
  have boundary :=
    firstCanonicalRow_evalsInTime
      (FirstParse.contents base publicInput []
        (FirstParse.scalar4 first)
        (FirstParse.list3 first))
      { outerState with buffer := some false }
      .boundaryFlag first.boundaryFlag
      (RecordWords.tailEncoding first)
      [] inner.initialState emptyInnerStacks
  simp only [FirstParse.contents,
    FirstParse.list0_prepare, List.append_nil,
    FirstParse.list0_store] at attach
  simp only [FirstParse.contents,
    FirstParse.list1_prepare, List.append_nil,
    FirstParse.list1_store] at pairing
  simp only [FirstParse.contents,
    FirstParse.list2_prepare, List.append_nil,
    FirstParse.list2_store] at arity
  simp only [FirstParse.contents,
    FirstParse.list3_prepare, List.append_nil,
    FirstParse.list3_store] at boundary
  simp only [afterFirstRow, List.append_assoc] at attach pairing arity boundary
  have firstTwo :=
    StateTransition.EvalsToInTime.trans machine.step _ _ _ _ _
      attach
      pairing
  have firstThree :=
    StateTransition.EvalsToInTime.trans machine.step _ _ _ _ _
      firstTwo
      arity
  have complete :=
    StateTransition.EvalsToInTime.trans machine.step _ _ _ _ _
      firstThree
      boundary
  simpa [firstRowSequenceTime,
    FirstParse.contents,
    FirstStorage.rowTableSuffix,
    Nat.add_comm, Nat.add_left_comm,
    Nat.add_assoc] using complete

/-! ## Variable port tail and complete first component -/

/-- Retain the complete first-record port-table encoding. -/
def firstPortTable_evalsInTime
    (base : OuterContents)
    (outerState : OuterState)
    (first : RecordWords)
    (publicInput : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg (.inl .readFirstPort)
        outerState
        (FirstParse.contents base publicInput
          (RecordWords.tailEncoding first)
          (FirstParse.scalar4 first)
          (FirstParse.list4 first))
        inner.initialState emptyInnerStacks)
      (some
        (cfg
          (.inl
            (.readSecondScalar
              .flagCount .token))
          { outerState with buffer := none }
          (FirstStorage.contents base first
            publicInput [] base.outputReverse)
          inner.initialState emptyInnerStacks))
      ((RecordWords.tailEncoding first).length + 1) := by
  have port :=
    firstPort_evalsInTime
      (FirstParse.contents base publicInput []
        (FirstParse.scalar4 first)
        (FirstParse.list4 first))
      outerState (RecordWords.tailEncoding first) []
      inner.initialState emptyInnerStacks
  simp only [FirstParse.contents,
    FirstParse.list4_prepare, List.append_nil,
    FirstParse.list4_store] at port
  simpa [FirstParse.contents,
    FirstStorage.contents] using port

/-- Exact first-component retention budget after product splitting. -/
def firstRetentionTime
    (record : RecordWords) : ℕ :=
  firstScalarSequenceTime record +
    firstRowSequenceTime record +
    ((RecordWords.tailEncoding record).length + 1)

/-- Retain every first-record field and arrive at the canonical stable
second-record boundary. -/
def firstRetention_evalsInTime
    (base : OuterContents)
    (outerState : OuterState)
    (first : RecordWords)
    (publicInput : List Bool) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg
        (.inl
          (.readFirstScalar
            .flagCount .token))
        outerState
        (FirstParse.contents base publicInput
          (RecordWords.componentWord first)
          FirstParse.scalar0 FirstParse.list0)
        inner.initialState emptyInnerStacks)
      (some
        (cfg
          (.inl
            (.readSecondScalar
              .flagCount .token))
          { outerState with buffer := none }
          (FirstStorage.contents base first
            publicInput [] base.outputReverse)
          inner.initialState emptyInnerStacks))
      (firstRetentionTime first) := by
  have scalars :=
    firstScalarSequence_evalsInTime
      base outerState first publicInput
  have rows :=
    firstRowSequence_evalsInTime
      base { outerState with buffer := some false }
      first publicInput
  have port :=
    firstPortTable_evalsInTime
      base { outerState with buffer := some false }
      first publicInput
  have firstTwo :=
    StateTransition.EvalsToInTime.trans machine.step _ _ _ _ _
      scalars
      rows
  have complete :=
    StateTransition.EvalsToInTime.trans machine.step _ _ _ _ _
      firstTwo
      port
  simpa [firstRetentionTime,
    FirstStorage.componentWord_eq_scalarPrefix_append,
    Nat.add_comm, Nat.add_left_comm,
    Nat.add_assoc] using complete

/-! ## Public product through canonical storage -/

/-- Exact budget from the public product boundary through complete
first-record retention. -/
def publicFirstTime
    (record : RecordWords) : ℕ :=
  (3 * (RecordWords.componentWord record).length + 2) +
    firstRetentionTime record

/-- Parse the public pair product and retain the complete first component,
leaving the second component byte-for-byte on the public input stack. -/
def publicFirst_evalsInTime
    (base : OuterContents)
    (outerState : OuterState)
    (first second : RecordWords) :
    StateTransition.EvalsToInTime
      machine.step
      (cfg (.inl .splitFirstToken)
        outerState
        (FirstParse.contents base
          (productFirstFrame
              (RecordWords.componentWord first) ++
            RecordWords.componentWord second)
          [] FirstParse.scalar0 FirstParse.list0)
        inner.initialState emptyInnerStacks)
      (some
        (cfg
          (.inl
            (.readSecondScalar
              .flagCount .token))
          { outerState with buffer := none }
          (FirstStorage.contents base first
            (RecordWords.componentWord second)
            [] base.outputReverse)
          inner.initialState emptyInnerStacks))
      (publicFirstTime first) := by
  have product :=
    splitProduct_evalsInTime
      (FirstParse.contents base [] []
        FirstParse.scalar0 FirstParse.list0)
      outerState
      (RecordWords.componentWord first)
      (RecordWords.componentWord second)
      inner.initialState emptyInnerStacks
  have retain :=
    firstRetention_evalsInTime
      base { outerState with buffer := none }
      first (RecordWords.componentWord second)
  have complete :=
    StateTransition.EvalsToInTime.trans machine.step _ _ _ _ _
      product
      retain
  simpa [publicFirstTime,
    FirstParse.contents,
    Nat.add_comm, Nat.add_left_comm,
    Nat.add_assoc] using complete

/-- Standard public input specialised to two canonical raw-word records. -/
def standardPublicFirst_evalsInTime
    (first second : RecordWords) :
    StateTransition.EvalsToInTime
      machine.step
      (Turing.initList machine
        (inputEncoding.encode (first, second)))
      (some
        (cfg
          (.inl
            (.readSecondScalar
              .flagCount .token))
          initialOuterState
          (FirstStorage.contents
            (initialContents [])
            first
            (RecordWords.componentWord second)
            [] [])
          inner.initialState emptyInnerStacks))
      (publicFirstTime first) := by
  rw [initList_eq_cfg]
  simpa [inputEncoding,
    RecordWords.inputEncoding_encode,
    FirstParse.contents, FirstParse.scalar0,
    FirstParse.list0, initialContents,
    initialOuterState] using
    publicFirst_evalsInTime
      (initialContents [])
      initialOuterState first second

end

end Undec.Core.Holant.Complexity.TM2BinaryDisjointRecord
