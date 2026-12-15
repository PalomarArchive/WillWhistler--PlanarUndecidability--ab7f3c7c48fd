module

public import Undec.Core.Holant.Reduction.FiniteQueryComposition
public import Undec.Core.Holant.Complexity.Structured.FramedListSplitLengths
public import Undec.Core.Holant.Complexity.Structured.FramedListZipDefault
public import Undec.Core.Holant.Complexity.Structured.FramedListMap
public import Undec.Core.Holant.Complexity.Structured.FramedListLength
public import Undec.Core.Holant.Complexity.Structured.ProductRouting

/-!
# Structured recovery for composed finite-query reductions

Given structured programs for both query generators and both recoveries,
this module constructs the complete recovery program for their semantic
composition. The physical machines map second-stage query lengths, split
the final answer transcript, pair blocks with first-stage queries, run the
second recovery on each pair, then run the first recovery.
-/

@[expose] public section

namespace Undec.Core.Holant.Reduction.Exact

open Undec.Core.Holant.Complexity.Structured

noncomputable section

variable {Source Middle Last SourceValue MiddleValue LastValue : Type}
variable {source : Source → SourceValue}
variable {middle : Middle → MiddleValue}
variable {last : Last → LastValue}

/-- Recovery of a semantic finite-query composition, provided each stage
has a standard polynomial-time structured program in compatible Boolean
framed encodings. -/
noncomputable def structuredComposedRecoveryProgram
    (sourceEncoding : BitEncoding Source)
    (middleEncoding : BitEncoding Middle)
    (lastEncoding : BitEncoding Last)
    (sourceValueEncoding : BitEncoding SourceValue)
    (middleValueEncoding : BitEncoding MiddleValue)
    (lastValueEncoding : BitEncoding LastValue)
    (initial : FiniteQuery source middle)
    (second : FiniteQuery middle last)
    (initialQueries : Program Source (List Middle)
      sourceEncoding (listBitEncoding middleEncoding))
    (secondQueries : Program Middle (List Last)
      middleEncoding (listBitEncoding lastEncoding))
    (initialRecovery : Program (Source × List MiddleValue)
      SourceValue
      (prodBitEncoding sourceEncoding
        (listBitEncoding middleValueEncoding))
      sourceValueEncoding)
    (secondRecovery : Program (Middle × List LastValue)
      MiddleValue
      (prodBitEncoding middleEncoding
        (listBitEncoding lastValueEncoding))
      middleValueEncoding)
    (hinitialQueries : ∀ input,
      initialQueries.run input = initial.queries input)
    (hsecondQueries : ∀ input,
      secondQueries.run input = second.queries input)
    (hinitialRecovery : ∀ input,
      initialRecovery.run input = initial.recover input.1 input.2)
    (hsecondRecovery : ∀ input,
      secondRecovery.run input = second.recover input.1 input.2) :
    Program (Source × List LastValue) SourceValue
      (prodBitEncoding sourceEncoding
        (listBitEncoding lastValueEncoding))
      sourceValueEncoding := by
  let firstQ := initialQueries.transport
    initial.queries hinitialQueries
  let secondQ := secondQueries.transport
    second.queries hsecondQueries
  let firstR := initialRecovery.transport
    (fun input => initial.recover input.1 input.2)
    hinitialRecovery
  let secondR := secondRecovery.transport
    (fun input => second.recover input.1 input.2)
    hsecondRecovery
  let V := listBitEncoding lastValueEncoding
  let M := listBitEncoding middleEncoding
  let I := prodBitEncoding sourceEncoding V
  let sourceProgram : Program (Source × List LastValue) Source
      I sourceEncoding := projectFirst sourceEncoding V
  let answers : Program (Source × List LastValue)
      (List LastValue) I V := projectSecond sourceEncoding V
  let queries : Program (Source × List LastValue)
      (List Middle) I M := firstQ.comp sourceProgram
  let queryLength : Program Middle ℕ middleEncoding natBitEncoding :=
    (lengthFramedList lastEncoding).comp secondQ
  let lengths : Program (Source × List LastValue)
      (List ℕ) I (listBitEncoding natBitEncoding) :=
    (mapFramedList queryLength).comp queries
  let blocks : Program (Source × List LastValue)
      (List (List LastValue)) I (listBitEncoding V) :=
    (splitLengthsFramedList lastValueEncoding).comp
      (lengths.fanout answers)
  let paired : Program (Source × List LastValue)
      (List (Middle × List LastValue)) I
      (listBitEncoding (prodBitEncoding middleEncoding V)) :=
    (zipFramedListsWithDefault middleEncoding V []).comp
      (queries.fanout blocks)
  let recovered : Program (Source × List LastValue)
      (List MiddleValue) I (listBitEncoding middleValueEncoding) :=
    (mapFramedList secondR).comp paired
  exact (firstR.comp (sourceProgram.fanout recovered)).transport
    (fun input =>
      (second.comp initial).recover input.1 input.2)
    (fun input => by
      rcases input with ⟨x, finalAnswers⟩
      have hqueries : queries.run (x, finalAnswers) =
          initial.queries x := by
        simp [queries, firstQ, sourceProgram]
      have hlengths : lengths.run (x, finalAnswers) =
          (initial.queries x).map
            (fun query => (second.queries query).length) := by
        simp only [lengths, Program.comp_run, mapFramedList_run]
        rw [hqueries]
        simp [queryLength, secondQ]
      have hblocks : blocks.run (x, finalAnswers) =
          ((initial.queries x).map
            (fun query => (second.queries query).length)).splitLengths
              finalAnswers := by
        simp [blocks, hlengths, answers]
      have hblockLength :
          (initial.queries x).length =
            (((initial.queries x).map
              (fun query => (second.queries query).length)).splitLengths
                finalAnswers).length := by simp
      have hzip :=
        zipFramedListsWithDefault_eq_zip_of_length_eq
          middleEncoding V ([] : List LastValue)
          (initial.queries x)
          (((initial.queries x).map
            (fun query => (second.queries query).length)).splitLengths
              finalAnswers)
          hblockLength
      have hpaired : paired.run (x, finalAnswers) =
          (initial.queries x).zip
            (((initial.queries x).map
              (fun query => (second.queries query).length)).splitLengths
                finalAnswers) := by
        simp only [paired, Program.comp_run, Program.fanout_run]
        rw [hqueries, hblocks]
        exact hzip
      have hrecovered : recovered.run (x, finalAnswers) =
          (((initial.queries x).zip
            (((initial.queries x).map
              (fun query => (second.queries query).length)).splitLengths
                finalAnswers)).map
                  (fun item => second.recover item.1 item.2)) := by
        simp only [recovered, Program.comp_run, mapFramedList_run]
        rw [hpaired]
        rfl
      change firstR.run
        (sourceProgram.run (x, finalAnswers),
          recovered.run (x, finalAnswers)) = _
      rw [hrecovered]
      change initial.recover x _ =
        (second.comp initial).recover x finalAnswers
      rfl)

end

end Undec.Core.Holant.Reduction.Exact
