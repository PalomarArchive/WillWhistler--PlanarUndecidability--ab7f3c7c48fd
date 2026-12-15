module

public import Undec.Core.Holant.Bridge.ChallengeListDeserializer.Local
public import Undec.Core.Holant.Complexity.TM2.Composition
public import Mathlib.Tactic

/-!
# Exact runs of the framed-list deserializer

The scanner copies payload bits into a reversed scratch word. A first
payload bit inserts the preceding comma, and the finish token inserts the
closing bracket. The emit phase reverses scratch onto the output stack.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge.ListDeserializer

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Complexity.TM2Run
open Turing

@[simp] theorem encodeAlphabetWord_nil : encodeAlphabetWord [] = [] := rfl

@[simp] theorem encodeAlphabetWord_cons
    (symbol : Alphabet) (word : List Alphabet) :
    encodeAlphabetWord (symbol :: word) =
      encodeAlphabetSymbol symbol ++ encodeAlphabetWord word := rfl

@[simp] theorem encodeAlphabetWord_append
    (first second : List Alphabet) :
    encodeAlphabetWord (first ++ second) =
      encodeAlphabetWord first ++ encodeAlphabetWord second := by
  simp [encodeAlphabetWord, List.flatMap_append]

/-- Opaque payload bits after the first bit copy to scratch in one step per
two-bit token. -/
def payload_evalsInTime
    (bits : List Bool) (buffer : Option Bool)
    (remaining scratch output : List Bool) :
    Σ ending : Option Bool,
      StateTransition.EvalsToInTime machine.step
        (cfg .scan (buffer, false)
          (framedListPayload bits ++ remaining) scratch output)
        (some (cfg .scan (ending, false) remaining
          (bits.reverse ++ scratch) output))
        bits.length := by
  induction bits generalizing buffer scratch with
  | nil =>
      refine ⟨buffer, ?_⟩
      simpa using StateTransition.EvalsToInTime.refl
        machine.step (cfg .scan (buffer, false) remaining scratch output)
  | cons bit bits ih =>
      have firstStep :
          StateTransition.EvalsToInTime machine.step
            (cfg .scan (buffer, false)
              (false :: bit ::
                (framedListPayload bits ++ remaining)) scratch output)
            (some (cfg .scan (some bit, false)
              (framedListPayload bits ++ remaining)
              (bit :: scratch) output)) 1 :=
        evalsToInTime_one machine.step
          (step_payload_rest buffer bit
            (framedListPayload bits ++ remaining) scratch output)
      obtain ⟨ending, restRun⟩ :=
        ih (some bit) (bit :: scratch)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 bits.length
          (cfg .scan (buffer, false)
            (false :: bit ::
              (framedListPayload bits ++ remaining)) scratch output)
          (cfg .scan (some bit, false)
            (framedListPayload bits ++ remaining)
            (bit :: scratch) output)
          (some (cfg .scan (ending, false) remaining
            (bits.reverse ++ bit :: scratch) output))
          firstStep restRun
      refine ⟨ending, ?_⟩
      convert complete using 1 <;>
        simp [List.reverse_cons, List.append_assoc]

/-- Transfer the reversed complete word from scratch to output. -/
def emit_evalsInTime
    (state : State) (scratch output : List Bool) :
    StateTransition.EvalsToInTime machine.step
      (cfg .emit state [] scratch output)
      (some (Turing.haltList machine
        (scratch.reverse ++ output)))
      (scratch.length + 1) := by
  induction scratch generalizing state output with
  | nil =>
      simpa using evalsToInTime_one machine.step
        (step_emit_nil state output)
  | cons bit scratch ih =>
      have firstStep :
          StateTransition.EvalsToInTime machine.step
            (cfg .emit state [] (bit :: scratch) output)
            (some (cfg .emit (some bit, false) [] scratch
              (bit :: output))) 1 :=
        evalsToInTime_one machine.step
          (step_emit_cons state bit scratch output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (scratch.length + 1)
          (cfg .emit state [] (bit :: scratch) output)
          (cfg .emit (some bit, false) [] scratch
            (bit :: output))
          (some (Turing.haltList machine
            (scratch.reverse ++ bit :: output)))
          firstStep (ih (some bit, false) (bit :: output))
      convert complete using 1 <;>
        simp [List.reverse_cons, List.append_assoc]

/-- Every wrapped statement word has a nonempty three-bit code. -/
theorem wrappedCode_nonempty (word : WrappedWord) :
    ∃ bit bits,
      (wrappedWordBitEncoding).encode word = bit :: bits := by
  obtain ⟨interior, _, hword⟩ := word.property
  refine ⟨false, false :: false ::
    encodeAlphabetWord (interior ++ [.ket]), ?_⟩
  simp [wrappedWordBitEncoding, hword,
    encodeAlphabetWord, encodeAlphabetSymbol]

/-- One framed element becomes one comma followed by its statement word.
The separator resets the flag for the next element. -/
theorem entry_evalsInTime
    (word : WrappedWord) (remaining scratch output : List Bool) :
    Nonempty
      (StateTransition.EvalsToInTime machine.step
        (cfg .scan reset
          (framedListElement wrappedWordBitEncoding word ++ remaining)
          scratch output)
        (some (cfg .scan reset remaining
          ((encodeAlphabetWord (.comma :: word.val)).reverse ++ scratch)
          output))
        (((wrappedWordBitEncoding).encode word).length + 1)) := by
  obtain ⟨bit, bits, hcode⟩ := wrappedCode_nonempty word
  let afterFirst :=
    bit :: (encodeAlphabetSymbol .comma).reverse ++ scratch
  have firstStep :
      StateTransition.EvalsToInTime machine.step
        (cfg .scan reset
          (false :: bit ::
            (framedListPayload bits ++ [true, false] ++ remaining))
          scratch output)
        (some (cfg .scan inside
          (framedListPayload bits ++ [true, false] ++ remaining)
          afterFirst output)) 1 :=
    evalsToInTime_one machine.step
      (by simpa only [reset, afterFirst] using
        (step_payload_first none bit
          (framedListPayload bits ++ [true, false] ++ remaining)
          scratch output))
  obtain ⟨ending, restRun⟩ :=
    payload_evalsInTime bits none
      ([true, false] ++ remaining) afterFirst output
  have separatorStep :
      StateTransition.EvalsToInTime machine.step
        (cfg .scan (ending, false) ([true, false] ++ remaining)
          (bits.reverse ++ afterFirst) output)
        (some (cfg .scan reset remaining
          (bits.reverse ++ afterFirst) output)) 1 :=
    evalsToInTime_one machine.step
      (step_separator ending remaining
        (bits.reverse ++ afterFirst) output)
  have firstTwo :=
    StateTransition.EvalsToInTime.trans
      machine.step 1 bits.length
      (cfg .scan reset
        (false :: bit ::
          (framedListPayload bits ++ [true, false] ++ remaining))
        scratch output)
      (cfg .scan inside
        (framedListPayload bits ++ [true, false] ++ remaining)
        afterFirst output)
      (some (cfg .scan (ending, false) ([true, false] ++ remaining)
        (bits.reverse ++ afterFirst) output))
      firstStep (by simpa [inside, List.append_assoc] using restRun)
  have complete :=
    StateTransition.EvalsToInTime.trans
      machine.step (bits.length + 1) 1
      (cfg .scan reset
        (false :: bit ::
          (framedListPayload bits ++ [true, false] ++ remaining))
        scratch output)
      (cfg .scan (ending, false) ([true, false] ++ remaining)
        (bits.reverse ++ afterFirst) output)
      (some (cfg .scan reset remaining
        (bits.reverse ++ afterFirst) output))
      firstTwo (by simpa only [List.cons_append] using separatorStep)
  have hcode' : encodeAlphabetWord word.val = bit :: bits := by
    simpa [wrappedWordBitEncoding] using hcode
  refine ⟨?_⟩
  convert complete using 1 <;>
    simp [framedListElement, hcode, hcode', afterFirst,
      encodeAlphabetWord_cons, List.reverse_cons,
      List.append_assoc];
    omega

/-- Every framed element is read once. The deliberately loose time bound
counts both bits of each two-bit token. -/
noncomputable def body_evalsInTime
    (words : List WrappedWord)
    (remaining scratch output : List Bool) :
    StateTransition.EvalsToInTime machine.step
      (cfg .scan reset
        (framedListBody wrappedWordBitEncoding words ++ remaining)
        scratch output)
      (some (cfg .scan reset remaining
        ((encodeAlphabetWord (wrappedListBody words)).reverse ++ scratch)
        output))
      (framedListBody wrappedWordBitEncoding words).length := by
  induction words generalizing remaining scratch with
  | nil =>
      simpa [wrappedListBody, encodeAlphabetWord] using
        StateTransition.EvalsToInTime.refl machine.step
          (cfg .scan reset remaining scratch output)
  | cons word words ih =>
      let rest := framedListBody wrappedWordBitEncoding words
      let entry := framedListElement wrappedWordBitEncoding word
      let entryCode := encodeAlphabetWord (.comma :: word.val)
      obtain entryRun := Classical.choice
        (entry_evalsInTime word (rest ++ remaining) scratch output)
      have restRun :=
        ih remaining (entryCode.reverse ++ scratch)
      have complete :=
        StateTransition.EvalsToInTime.trans machine.step
          (((wrappedWordBitEncoding).encode word).length + 1)
          rest.length
          (cfg .scan reset ((entry ++ rest) ++ remaining)
            scratch output)
          (cfg .scan reset (rest ++ remaining)
            (entryCode.reverse ++ scratch) output)
          (some (cfg .scan reset remaining
            ((encodeAlphabetWord (wrappedListBody words)).reverse ++
              (entryCode.reverse ++ scratch)) output))
          (by simpa only [List.append_assoc, entry, rest, entryCode]
            using entryRun)
          restRun
      have hbound :
          rest.length +
            (((wrappedWordBitEncoding).encode word).length + 1) ≤
          (framedListBody wrappedWordBitEncoding (word :: words)).length := by
        simp [rest, framedListBody, framedListElement,
          framedListPayload_length]
        omega
      convert EvalsToInTime.mono complete hbound using 1 <;>
        simp [rest, entry, entryCode, wrappedListBody,
          List.reverse_append, List.reverse_cons,
          List.append_assoc]

/-- The complete machine produces the three-bit encoding of the exact
statement bracketed list. -/
noncomputable def framedList_evalsInTime
    (words : List WrappedWord) :
    StateTransition.EvalsToInTime machine.step
      (Turing.initList machine
        ((listBitEncoding wrappedWordBitEncoding).encode words))
      (some (Turing.haltList machine
        (encodeAlphabetWord (encodeList Subtype.val words))))
      (4 * ((listBitEncoding wrappedWordBitEncoding).encode words).length + 2) := by
  let input := (listBitEncoding wrappedWordBitEncoding).encode words
  let body := framedListBody wrappedWordBitEncoding words
  let bodyCode := encodeAlphabetWord (wrappedListBody words)
  let braCode := encodeAlphabetSymbol .bra
  let ketCode := encodeAlphabetSymbol .ket
  let outputWord := encodeAlphabetWord (encodeList Subtype.val words)
  let scratchBody := bodyCode.reverse ++ braCode.reverse
  let scratchFinal := ketCode.reverse ++ scratchBody
  have inputShape : input = body ++ [true, true] :=
    listBitEncoding_encode_eq_body wrappedWordBitEncoding words
  have outputShape : outputWord = braCode ++ bodyCode ++ ketCode := by
    simp [outputWord, braCode, bodyCode, ketCode,
      encodeList_wrappedWords]
  have scratchFinal_reverse : scratchFinal.reverse = outputWord := by
    simp [scratchFinal, scratchBody, outputShape,
      List.reverse_append, List.append_assoc]
  have initStep :
      StateTransition.EvalsToInTime machine.step
        (cfg .initialise reset input [] [])
        (some (cfg .scan reset input braCode.reverse [])) 1 :=
    evalsToInTime_one machine.step
      (step_initialise reset input [] [])
  have bodyRun :
      StateTransition.EvalsToInTime machine.step
        (cfg .scan reset input braCode.reverse [])
        (some (cfg .scan reset [true, true] scratchBody []))
        body.length := by
    simpa only [inputShape, scratchBody, bodyCode] using
      (body_evalsInTime words [true, true] braCode.reverse [])
  have finishStep :
      StateTransition.EvalsToInTime machine.step
        (cfg .scan reset [true, true] scratchBody [])
        (some (cfg .emit (some true, true) [] scratchFinal [])) 1 :=
    evalsToInTime_one machine.step
      (by simpa [scratchFinal, ketCode, reset] using
        (step_finish reset scratchBody []))
  have emitRun :
      StateTransition.EvalsToInTime machine.step
        (cfg .emit (some true, true) [] scratchFinal [])
        (some (Turing.haltList machine outputWord))
        (scratchFinal.length + 1) := by
    simpa only [scratchFinal_reverse, List.append_nil] using
      (emit_evalsInTime (some true, true) scratchFinal [])
  have firstTwo :=
    StateTransition.EvalsToInTime.trans machine.step
      1 body.length
      (cfg .initialise reset input [] [])
      (cfg .scan reset input braCode.reverse [])
      (some (cfg .scan reset [true, true] scratchBody []))
      initStep bodyRun
  have firstThree :=
    StateTransition.EvalsToInTime.trans machine.step
      (body.length + 1) 1
      (cfg .initialise reset input [] [])
      (cfg .scan reset [true, true] scratchBody [])
      (some (cfg .emit (some true, true) [] scratchFinal []))
      firstTwo finishStep
  have complete :=
    StateTransition.EvalsToInTime.trans machine.step
      (1 + (body.length + 1)) (scratchFinal.length + 1)
      (cfg .initialise reset input [] [])
      (cfg .emit (some true, true) [] scratchFinal [])
      (some (Turing.haltList machine outputWord))
      firstThree emitRun
  have statementLength :
      (encodeList Subtype.val words).length ≤ input.length := by
    simpa [input, wrappedWordBitEncoding, BitEncoding.size] using
      (encodeList_length_le_bitizedList_size
        Subtype.val Subtype.val_injective words)
  have outputLength : outputWord.length =
      3 * (encodeList Subtype.val words).length := by
    exact encodeAlphabetWord_length _
  have scratchLength : scratchFinal.length = outputWord.length := by
    have h := congrArg List.length scratchFinal_reverse
    simpa only [List.length_reverse] using h
  have hbound :
      (scratchFinal.length + 1) + (1 + (body.length + 1)) ≤
        4 * input.length + 2 := by
    have hin := congrArg List.length inputShape
    simp only [List.length_append, List.length_cons,
      List.length_nil] at hin
    omega
  convert EvalsToInTime.mono complete hbound using 1;
    simp [initList_eq_cfg, input]

/-- The framed-list scanner has a concrete linear-time TM2 witness. -/
noncomputable def framedToBitizedWitness :
    Turing.TM2ComputableInPolyTime
      (listBitEncoding wrappedWordBitEncoding).encode
      (fun words : List WrappedWord =>
        encodeAlphabetWord (encodeList Subtype.val words))
      (id : List WrappedWord → List WrappedWord) where
  tm := machine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.C 2 + Polynomial.C 4 * Polynomial.X
  outputsFun words := by
    unfold Turing.TM2OutputsInTime
    simpa [Nat.add_comm] using framedList_evalsInTime words

/-- Apply the previously proved three-bit decoder to the exact bracketed
word produced by the scanner. -/
noncomputable def bitizedToStatementWitness :
    Turing.TM2ComputableInPolyTime
      (fun words : List WrappedWord =>
        encodeAlphabetWord (encodeList Subtype.val words))
      (encodeList Subtype.val)
      (id : List WrappedWord → List WrappedWord) where
  tm := AlphabetDecodeMachine.machine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Alphabet
  time := AlphabetDecodeMachine.decodeWordPolytimeWitness.time
  outputsFun words := by
    simpa [AlphabetDecodeMachine.decodeWordPolytimeWitness]
      using AlphabetDecodeMachine.decodeWordPolytimeWitness.outputsFun
        (encodeList Subtype.val words)

/-- The two physical machines give the inverse list-level representation
bridge required after framed-list evaluation. -/
theorem framedToStatementWitness :
    Nonempty
      (Turing.TM2ComputableInPolyTime
        (listBitEncoding wrappedWordBitEncoding).encode
        (encodeList Subtype.val)
        (id : List WrappedWord → List WrappedWord)) := by
  have hbound (words : List WrappedWord) :
      (encodeAlphabetWord (encodeList Subtype.val words)).length ≤
        (Polynomial.C 3 * Polynomial.X).eval
          ((listBitEncoding wrappedWordBitEncoding).encode words).length := by
    have h := encodeList_length_le_bitizedList_size
      Subtype.val Subtype.val_injective words
    simp only [encodeAlphabetWord_length,
      Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    simpa [wrappedWordBitEncoding, BitEncoding.size] using
      Nat.mul_le_mul_left 3 h
  simpa [Function.comp_def, id] using
    (Undec.Core.Holant.Complexity.tm2Polytime_comp_of_output_length
      ⟨framedToBitizedWitness⟩
      ⟨bitizedToStatementWitness⟩
      (Polynomial.C 3 * Polynomial.X) hbound)

/-- Reuse the inverse list representation bridge for exact value lists. -/
theorem valueListWitness {d : ℕ} (P : Presentation d) :
    Nonempty
      (Turing.TM2ComputableInPolyTime
        (listBitEncoding (valueBitEncoding P)).encode
        (encodeList (encodeValue P))
        (id : List P.K → List P.K)) := by
  obtain ⟨witness⟩ := framedToStatementWitness
  exact ⟨{
    tm := witness.tm
    inputAlphabet := witness.inputAlphabet
    outputAlphabet := witness.outputAlphabet
    time := witness.time
    outputsFun := fun values => by
      simpa [framed_value_map, encodeList_value_map]
        using witness.outputsFun
          (values.map (valueWrappedWord P))
  }⟩

end Undec.Core.Holant.Bridge.ListDeserializer
