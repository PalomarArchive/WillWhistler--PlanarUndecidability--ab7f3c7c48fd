module

public import Undec.Core.Holant.Complexity.Structured.Constant
public import Undec.Core.Holant.Complexity.Structured.FramedListAppend
public import Undec.Core.Holant.Complexity.Structured.ProductRouting
public import Undec.Core.Holant.Complexity.Structured.ThreadedListFold

/-!
# Structured framed-list flattening

A nested framed list is flattened by threading ordinary framed-list append
through its blocks. The intermediate accumulator is bounded directly by the
complete public nested-list word: flattening removes inner terminators and
therefore cannot create hidden representation growth.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.Structured

open Undec.Core.Holant.Complexity.TM2ThreadedListFold

noncomputable section

/-- One semantic accumulator step for framed-list flattening. -/
def flattenStep
    {α : Type}
    (input : List α × List α) :
    List α :=
  input.1 ++ input.2

/-- Exact accumulator after a displayed prefix of blocks. -/
theorem flatten_stateAfter
    {α : Type}
    (initial : List α)
    (blocks : List (List α)) :
    stateAfter
        (flattenStep : List α × List α → List α)
        initial blocks =
      initial ++ blocks.flatten := by
  induction blocks generalizing initial with
  | nil =>
      simp [stateAfter]
  | cons block blocks induction =>
      simp only [stateAfter, List.foldl_cons,
        flattenStep, List.flatten_cons]
      change
        stateAfter
            (flattenStep :
              List α × List α → List α)
            (initial ++ block) blocks =
          initial ++ (block ++ blocks.flatten)
      rw [induction]
      simp [List.append_assoc]

/-- Flattening a nested framed list does not exceed the complete nested
framed representation. -/
theorem flattenFramedList_size_le
    {α : Type}
    (encoding : BitEncoding α)
    (blocks : List (List α)) :
    (listBitEncoding encoding).size blocks.flatten ≤
      (listBitEncoding
        (listBitEncoding encoding)).size blocks := by
  induction blocks with
  | nil =>
      simp [listBitEncoding_size,
        listEncodingTokenCount]
  | cons block blocks induction =>
      have happend :=
        listBitEncoding_size_append
          encoding block blocks.flatten
      simp only [List.flatten_cons]
      rw [listBitEncoding_size
        (listBitEncoding encoding)]
      simp only [listEncodingTokenCount]
      have houter :=
        listBitEncoding_size
          (listBitEncoding encoding) blocks
      omega

/-- Every prefix accumulator is linearly bounded by the original public
initial-state/nested-list input. -/
theorem flatten_intermediateStateSizeBound
    {α : Type}
    (encoding : BitEncoding α) :
    IntermediateStateSizeBound
      (listBitEncoding encoding)
      (listBitEncoding encoding)
      (flattenStep : List α × List α → List α)
      (Complexity.monomialMajorant 1 1) := by
  intro initial entries consumed remaining hsplit
  let initialSize :=
    (listBitEncoding encoding).size initial
  let entriesSize :=
    (listBitEncoding
      (listBitEncoding encoding)).size entries
  have hconsumed :
      (listBitEncoding
        (listBitEncoding encoding)).size consumed ≤
        entriesSize := by
    have happend :=
      listBitEncoding_size_append
        (listBitEncoding encoding)
        consumed remaining
    rw [← hsplit] at happend
    have hremaining :
        2 ≤
          (listBitEncoding
            (listBitEncoding encoding)).size remaining := by
      cases remaining
      · simp [listBitEncoding_size,
          listEncodingTokenCount]
      · simp [listBitEncoding_size,
          listEncodingTokenCount]
        omega
    dsimp [entriesSize]
    omega
  have hflatten :
      (listBitEncoding encoding).size
          consumed.flatten ≤
        entriesSize :=
    (flattenFramedList_size_le
      encoding consumed).trans hconsumed
  have hstate :
      (listBitEncoding encoding).size
          (initial ++ consumed.flatten) ≤
        initialSize + entriesSize := by
    have happend :=
      listBitEncoding_size_append
        encoding initial consumed.flatten
    dsimp [initialSize]
    omega
  rw [flatten_stateAfter]
  rw [Complexity.monomialMajorant_eval]
  simp only [inputEncoding,
    prodBitEncoding_size, pow_one]
  dsimp [initialSize, entriesSize] at hstate
  omega

/-- Proof-carrying fold from an arbitrary initial flat list. -/
noncomputable def flattenFramedListFrom :
    {α : Type} →
    (encoding : BitEncoding α) →
    Program
      (List α × List (List α))
      (List α)
      (prodBitEncoding
        (listBitEncoding encoding)
        (listBitEncoding (listBitEncoding encoding)))
      (listBitEncoding encoding) :=
  fun encoding =>
    threadedListFold
      (listBitEncoding encoding)
      (listBitEncoding encoding)
      (appendFramedList encoding)
      1 1
      (flatten_intermediateStateSizeBound encoding)

@[simp]
theorem flattenFramedListFrom_run
    {α : Type}
    (encoding : BitEncoding α)
    (initial : List α)
    (blocks : List (List α)) :
    (flattenFramedListFrom encoding).run
        (initial, blocks) =
      initial ++ blocks.flatten := by
  change
    stateAfter
        (flattenStep : List α × List α → List α)
        initial blocks =
      _
  exact flatten_stateAfter initial blocks

/-- Proof-carrying standard-bit program for ordinary `List.flatten`. -/
noncomputable def flattenFramedList
    {α : Type}
    (encoding : BitEncoding α) :
    Program
      (List (List α))
      (List α)
      (listBitEncoding (listBitEncoding encoding))
      (listBitEncoding encoding) := by
  let inputEncoding :=
    listBitEncoding (listBitEncoding encoding)
  let initialise :
      Program
        (List (List α))
        (List α × List (List α))
        inputEncoding
        (prodBitEncoding
          (listBitEncoding encoding)
          inputEncoding) :=
    (constant inputEncoding
      (listBitEncoding encoding) []).fanout
        (Program.identity inputEncoding)
  exact
    ((flattenFramedListFrom encoding).comp
      initialise).transport
        List.flatten
        (fun blocks => by
          simp [initialise])

@[simp]
theorem flattenFramedList_run
    {α : Type}
    (encoding : BitEncoding α)
    (blocks : List (List α)) :
    (flattenFramedList encoding).run blocks =
      blocks.flatten :=
  rfl

end

end Undec.Core.Holant.Complexity.Structured
