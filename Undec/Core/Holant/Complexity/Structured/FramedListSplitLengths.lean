module

public import Undec.Core.Holant.Complexity.Structured.FramedListSplitAt
public import Undec.Core.Holant.Complexity.Structured.FramedListSplitLengthsSize
public import Undec.Core.Holant.Complexity.Structured.FramedListAppend
public import Undec.Core.Holant.Complexity.Structured.ThreadedListFold
public import Mathlib.Tactic

/-!
# Polynomial-time splitting by a framed list of lengths

The fold retains the unanswered suffix and the blocks already emitted.
Each physical length frame triggers one variable-length split. The complete
nested transcript has a quadratic bit bound in the original input, so the
generic threaded host receives an explicit bound for every prefix state.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.Structured

open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.TM2ThreadedListFold

noncomputable section

local notation "splitLengthsState" => (fun α : Type => List α × List (List α))

local notation "splitLengthsStateEncoding" =>
  (fun {α : Type} (encoding : BitEncoding α) =>
    prodBitEncoding (listBitEncoding encoding) (listBitEncoding (listBitEncoding encoding)))

private theorem splitLengthsStateEncoding_size {α : Type}
    (encoding : BitEncoding α) (state : splitLengthsState α) :
    (splitLengthsStateEncoding encoding).size state =
      2 * (listBitEncoding encoding).size state.1 + 1 +
        (listBitEncoding (listBitEncoding encoding)).size state.2 :=
  prodBitEncoding_size _ _ _

/-- Process one requested block length. -/
def splitLengthsStep {α : Type}
    (input : splitLengthsState α × ℕ) :
    splitLengthsState α :=
  (input.1.1.drop input.2,
    input.1.2 ++ [input.1.1.take input.2])

/-- After a prefix, the retained list is the corresponding suffix and the
accumulated blocks are the requested `splitLengths` blocks in order. -/
theorem splitLengthsStep_stateAfter {α : Type}
    (remaining : List α) (blocks : List (List α))
    (lengths : List ℕ) :
    stateAfter splitLengthsStep (remaining, blocks) lengths =
      (remaining.drop lengths.sum,
        blocks ++ lengths.splitLengths remaining) := by
  induction lengths generalizing remaining blocks with
  | nil => simp [stateAfter]
  | cons count lengths ih =>
      change stateAfter splitLengthsStep
        (remaining.drop count, blocks ++ [remaining.take count])
        lengths = _
      rw [ih]
      simp [List.splitLengths_cons, List.drop_drop,
        List.append_assoc]

/-- The generic host's global prefix-state bound for answer splitting. -/
theorem splitLengthsStep_prefixBound {α : Type}
    (encoding : BitEncoding α) :
    IntermediateStateSizeBound
      (splitLengthsStateEncoding encoding) natBitEncoding
      (splitLengthsStep : splitLengthsState α × ℕ →
        splitLengthsState α)
      (monomialMajorant 8 2) := by
  intro initial entries consumed remaining hsplit
  rcases initial with ⟨initialAnswers, initialBlocks⟩
  let A := listBitEncoding encoding
  let B := listBitEncoding A
  let S := splitLengthsStateEncoding encoding
  let inputSize := (inputEncoding S natBitEncoding).size
    ((initialAnswers, initialBlocks), entries)
  have hconsumedLen : consumed.length ≤ inputSize := by
    have hprefix : consumed.length ≤ entries.length := by
      rw [hsplit]
      simp
    have hentries :=
      length_le_listBitEncodingSize natBitEncoding entries
    have hentrySize :
        (listBitEncoding natBitEncoding).size entries ≤
          inputSize := by
      change (listBitEncoding natBitEncoding).size entries ≤
        (prodBitEncoding S
          (listBitEncoding natBitEncoding)).size
            ((initialAnswers, initialBlocks), entries)
      rw [prodBitEncoding_size]
      change (listBitEncoding natBitEncoding).size entries ≤
        2 * S.size (initialAnswers, initialBlocks) + 1 +
          (listBitEncoding natBitEncoding).size entries
      omega
    omega
  have hanswerSize : A.size initialAnswers ≤ inputSize := by
    change A.size initialAnswers ≤
      (prodBitEncoding S
        (listBitEncoding natBitEncoding)).size
          ((initialAnswers, initialBlocks), entries)
    rw [prodBitEncoding_size]
    rw [splitLengthsStateEncoding_size]
    change A.size initialAnswers ≤
      2 * (2 * A.size initialAnswers + 1 +
        B.size initialBlocks) + 1 +
          (listBitEncoding natBitEncoding).size entries
    omega
  have hblocksSize : B.size initialBlocks ≤ inputSize := by
    change B.size initialBlocks ≤
      (prodBitEncoding S
        (listBitEncoding natBitEncoding)).size
          ((initialAnswers, initialBlocks), entries)
    rw [prodBitEncoding_size]
    rw [splitLengthsStateEncoding_size]
    change B.size initialBlocks ≤
      2 * (2 * A.size initialAnswers + 1 +
        B.size initialBlocks) + 1 +
          (listBitEncoding natBitEncoding).size entries
    omega
  have hsuffix : A.size (initialAnswers.drop consumed.sum) ≤
      A.size initialAnswers :=
    listBitEncoding_size_drop_le encoding initialAnswers consumed.sum
  have hnewBlocks :
      B.size (consumed.splitLengths initialAnswers) ≤
        2 * (consumed.length * (A.size initialAnswers + 1) + 1) :=
    splitLengths_nested_size_le encoding consumed initialAnswers
  have hblockAppend :
      B.size (initialBlocks ++
        consumed.splitLengths initialAnswers) + 2 =
      B.size initialBlocks +
        B.size (consumed.splitLengths initialAnswers) :=
    listBitEncoding_size_append A initialBlocks
      (consumed.splitLengths initialAnswers)
  have hblockBound :
      B.size (initialBlocks ++
        consumed.splitLengths initialAnswers) ≤
      B.size initialBlocks +
        2 * (consumed.length * (A.size initialAnswers + 1) + 1) := by
    omega
  have hmul :
      consumed.length * (A.size initialAnswers + 1) ≤
        inputSize * (inputSize + 1) :=
    Nat.mul_le_mul hconsumedLen
      (Nat.add_le_add_right hanswerSize 1)
  rw [splitLengthsStep_stateAfter]
  rw [monomialMajorant_eval]
  rw [splitLengthsStateEncoding_size]
  change
    2 * A.size (initialAnswers.drop consumed.sum) + 1 +
      B.size (initialBlocks ++
        consumed.splitLengths initialAnswers) ≤
        8 * (inputSize + 1) ^ 2
  nlinarith

/-- One length step is a variable-length split followed by a framed
singleton and append. -/
noncomputable def splitLengthsStepProgram {α : Type}
    (encoding : BitEncoding α) :
    Program (splitLengthsState α × ℕ) (splitLengthsState α)
      (prodBitEncoding (splitLengthsStateEncoding encoding)
        natBitEncoding)
      (splitLengthsStateEncoding encoding) := by
  let A := listBitEncoding encoding
  let B := listBitEncoding A
  let S := splitLengthsStateEncoding encoding
  let I := prodBitEncoding S natBitEncoding
  let state : Program (splitLengthsState α × ℕ)
      (splitLengthsState α) I S := projectFirst S natBitEncoding
  let count : Program (splitLengthsState α × ℕ) ℕ
      I natBitEncoding := projectSecond S natBitEncoding
  let answers : Program (splitLengthsState α × ℕ)
      (List α) I A :=
    (projectFirst A B).comp state
  let blocks : Program (splitLengthsState α × ℕ)
      (List (List α)) I B :=
    (projectSecond A B).comp state
  let parts : Program (splitLengthsState α × ℕ)
      (List α × List α) I (prodBitEncoding A A) :=
    (splitAtFramedList encoding).comp (count.fanout answers)
  let prefixBlock : Program (splitLengthsState α × ℕ)
      (List α) I A := (projectFirst A A).comp parts
  let suffix : Program (splitLengthsState α × ℕ)
      (List α) I A := (projectSecond A A).comp parts
  let updatedBlocks : Program (splitLengthsState α × ℕ)
      (List (List α)) I B :=
    (appendFramedList A).comp
      (blocks.fanout ((singletonFramedList A).comp prefixBlock))
  exact (suffix.fanout updatedBlocks).transport
    splitLengthsStep (fun _ => rfl)

@[simp] theorem splitLengthsStepProgram_run {α : Type}
    (encoding : BitEncoding α)
    (input : splitLengthsState α × ℕ) :
    (splitLengthsStepProgram encoding).run input =
      splitLengthsStep input := rfl

/-- Complete standard TM2 fold from any initial suffix/block state. -/
noncomputable def splitLengthsFoldProgram {α : Type}
    (encoding : BitEncoding α) :
    Program (splitLengthsState α × List ℕ)
      (splitLengthsState α)
      (inputEncoding (splitLengthsStateEncoding encoding)
        natBitEncoding)
      (splitLengthsStateEncoding encoding) :=
  threadedListFold
    (splitLengthsStateEncoding encoding) natBitEncoding
    (splitLengthsStepProgram encoding)
    8 2 (splitLengthsStep_prefixBound encoding)

/-- Split an answer row into blocks given a framed row of requested
lengths. Counts larger than the remaining row yield shorter or empty blocks
with the same semantics as `List.splitLengths`. -/
noncomputable def splitLengthsFramedList {α : Type}
    (encoding : BitEncoding α) :
    Program (List ℕ × List α) (List (List α))
      (prodBitEncoding (listBitEncoding natBitEncoding)
        (listBitEncoding encoding))
      (listBitEncoding (listBitEncoding encoding)) := by
  let A := listBitEncoding encoding
  let B := listBitEncoding A
  let N := listBitEncoding natBitEncoding
  let I := prodBitEncoding N A
  let S := splitLengthsStateEncoding encoding
  let answers : Program (List ℕ × List α) (List α)
      I A := projectSecond N A
  let lengths : Program (List ℕ × List α) (List ℕ)
      I N := projectFirst N A
  let state : Program (List ℕ × List α)
      (splitLengthsState α) I S :=
    answers.fanout (constant I B [])
  let initial : Program (List ℕ × List α)
      (splitLengthsState α × List ℕ)
      I (inputEncoding S natBitEncoding) :=
    state.fanout lengths
  exact ((projectSecond A B).comp
    ((splitLengthsFoldProgram encoding).comp initial)).transport
      (fun input => input.1.splitLengths input.2)
      (fun input => by
        rcases input with ⟨lengths, answers⟩
        change
          (stateAfter splitLengthsStep (answers, []) lengths).2 =
            lengths.splitLengths answers
        rw [splitLengthsStep_stateAfter]
        simp)

@[simp] theorem splitLengthsFramedList_run {α : Type}
    (encoding : BitEncoding α)
    (lengths : List ℕ) (answers : List α) :
    (splitLengthsFramedList encoding).run (lengths, answers) =
      lengths.splitLengths answers := rfl

end

end Undec.Core.Holant.Complexity.Structured
