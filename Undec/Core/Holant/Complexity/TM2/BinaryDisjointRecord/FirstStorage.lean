module

public import Undec.Core.Holant.Complexity.TM2.BinaryDisjointRecord.FirstRecord

/-!
# Canonical retained-first-record storage

This module names the caller invariant used after the first component has
been parsed.  It is deliberately representation-level:

* every scalar stack contains the corresponding raw word in reverse;
* every fixed-row stack contains its complete row encoding in reverse;
* the port stack contains the complete encoded port tail in reverse; and
* the parser and per-call scratch stacks are empty.

The definitions provide a single audit point for all later field and
whole-record theorems.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2BinaryDisjointRecord

namespace FirstStorage

/-- Select one raw scalar word by the router's scalar-field index. -/
def scalarWord
    (record : RecordWords) : ScalarField → List Bool
  | .flagCount => record.flagCount
  | .vertexCount => record.vertexCount
  | .boundaryCount => record.boundaryCount
  | .circles => record.circles

/-- Select one fixed row by the router's row-field index. -/
def row
    (record : RecordWords) :
    RowField → List (List Bool)
  | .attach => record.attach
  | .pairing => record.pairing
  | .arity => record.arity
  | .boundaryFlag => record.boundaryFlag

/-- Complete external word retained for one indexed first-record list
stack. -/
def listWord
    (record : RecordWords) :
    FirstListField → List Bool
  | .row field =>
      RecordWords.rowEncoding.encode
        (row record field)
  | .portFlag =>
      RecordWords.tailEncoding record

/-- Canonical family of retained scalar stacks. -/
def scalarStacks
    (record : RecordWords) :
    ScalarField → List Bool :=
  fun field => (scalarWord record field).reverse

/-- Canonical family of retained row/table stacks. -/
def listStacks
    (record : RecordWords) :
    FirstListField → List Bool :=
  fun field => (listWord record field).reverse

@[simp]
theorem scalarStacks_update
    (record : RecordWords)
    (field : ScalarField) :
    Function.update
        (scalarStacks record) field
        (scalarWord record field).reverse =
      scalarStacks record := by
  funext target
  by_cases h : target = field
  · subst target
    simp [scalarStacks]
  · rw [Function.update_of_ne h]

@[simp]
theorem listStacks_update
    (record : RecordWords)
    (field : FirstListField) :
    Function.update
        (listStacks record) field
        (listWord record field).reverse =
      listStacks record := by
  funext target
  by_cases h : target = field
  · subst target
    simp [listStacks]
  · rw [Function.update_of_ne h]

/-- Complete caller contents at any stable second-record field boundary. -/
def contents
    (base : OuterContents)
    (first : RecordWords)
    (input fieldReverse outputReverse : List Bool) :
    OuterContents :=
  { base with
    input := input
    firstComponentReverse := []
    firstComponent := []
    firstScalar := scalarStacks first
    firstList := listStacks first
    retainScratch := []
    fieldReverse := fieldReverse
    outputReverse := outputReverse }

/-! ## Second-component physical split -/

/-- First four singleton fields of one encoded component. -/
def scalarPrefix
    (record : RecordWords) : List Bool :=
  RecordWords.fieldFrame [record.flagCount] ++
    RecordWords.fieldFrame [record.vertexCount] ++
    RecordWords.fieldFrame [record.boundaryCount] ++
    RecordWords.fieldFrame [record.circles]

/-- Four fixed rows and the complete variable port tail which remain after
the scalar prefix. -/
def rowTableSuffix
    (record : RecordWords) : List Bool :=
  RecordWords.fieldFrame record.attach ++
    RecordWords.fieldFrame record.pairing ++
    RecordWords.fieldFrame record.arity ++
    RecordWords.fieldFrame record.boundaryFlag ++
    RecordWords.tailEncoding record

/-- The complete component word is exactly its four-scalar prefix followed
by the row/table suffix. -/
theorem componentWord_eq_scalarPrefix_append
    (record : RecordWords) :
    RecordWords.componentWord record =
      scalarPrefix record ++ rowTableSuffix record := by
  rw [RecordWords.componentWord_eq]
  simp [scalarPrefix, rowTableSuffix,
    RecordWords.fixedPrefix,
    TM2BinaryShapeRecord.RecordWords.fixedPrefix,
    List.append_assoc]

end FirstStorage

end Undec.Core.Holant.Complexity.TM2BinaryDisjointRecord
