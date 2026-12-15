module

public import Undec.Core.Holant.Bridge.ChallengeListDeserializer.Run
public import Undec.Core.Holant.Statement.EncodingSize

/-!
# Framed-list serialization with empty element words

The finite list deserializer now emits a comma even for an empty framed
element. This module proves the exact run for every element encoding whose
bits are the three-bit encoding of a statement word, including the empty
word used by the canonical natural number zero. The existing wrapped-word
endpoint is a special case.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge.ListDeserializer

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Complexity.TM2Run
open Turing

/-- The statement list body, without the surrounding brackets. -/
def statementListBody {α : Type}
    (word : α → List Alphabet) : List α → List Alphabet
  | [] => []
  | value :: values =>
      .comma :: word value ++ statementListBody word values

theorem encodeList_eq_statementListBody {α : Type}
    (word : α → List Alphabet) (values : List α) :
    encodeList word values =
      .bra :: statementListBody word values ++ [.ket] := by
  have hbody :
      values.flatMap (fun value => .comma :: word value) =
        statementListBody word values := by
    induction values with
    | nil => rfl
    | cons value values ih =>
        simp [statementListBody, ih]
  simp [encodeList, hbody]

/-- One nonempty framed entry becomes a comma and its bitized statement
word, using one step per payload bit plus one separator step. -/
theorem entry_nonempty_evalsInTime
    (bit : Bool) (bits : List Bool)
    (word : List Alphabet)
    (hword : encodeAlphabetWord word = bit :: bits)
    (remaining scratch output : List Bool) :
    Nonempty
      (StateTransition.EvalsToInTime machine.step
        (cfg .scan reset
          (framedListPayload (bit :: bits) ++
            [true, false] ++ remaining)
          scratch output)
        (some (cfg .scan reset remaining
          ((encodeAlphabetWord (.comma :: word)).reverse ++
            scratch) output))
        ((bit :: bits).length + 1)) := by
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
      (some (cfg .scan (ending, false)
        ([true, false] ++ remaining)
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
  refine ⟨?_⟩
  convert complete using 1 <;>
    simp [framedListPayload, hword, afterFirst,
      encodeAlphabetWord_cons, List.reverse_cons,
      List.append_assoc];
    omega

/-- An empty element has only its separator token; that token still emits
the statement comma. -/
theorem entry_empty_evalsInTime
    (word : List Alphabet)
    (hword : encodeAlphabetWord word = [])
    (remaining scratch output : List Bool) :
    Nonempty (StateTransition.EvalsToInTime machine.step
      (cfg .scan reset ([true, false] ++ remaining)
        scratch output)
      (some (cfg .scan reset remaining
        ((encodeAlphabetWord (.comma :: word)).reverse ++
          scratch) output)) 1) := by
  have hnil : word = [] :=
    encodeAlphabetWord_injective
      (by simpa using hword)
  subst word
  exact ⟨by
    simpa [encodeAlphabetWord, List.reverse_append]
      using evalsToInTime_one machine.step
        (step_separator_empty remaining scratch output)⟩

/-- Every framed element, including an element with no payload bits,
becomes one comma followed by its exact bitized statement word. -/
theorem entry_any_evalsInTime
    {α : Type} (encoding : BitEncoding α)
    (word : α → List Alphabet)
    (hencode : ∀ value,
      encoding.encode value = encodeAlphabetWord (word value))
    (value : α)
    (remaining scratch output : List Bool) :
    Nonempty
      (StateTransition.EvalsToInTime machine.step
        (cfg .scan reset
          (framedListElement encoding value ++ remaining)
          scratch output)
        (some (cfg .scan reset remaining
          ((encodeAlphabetWord (.comma :: word value)).reverse ++
            scratch) output))
        ((encoding.encode value).length + 1)) := by
  cases hbits : encoding.encode value with
  | nil =>
      have hword : encodeAlphabetWord (word value) = [] := by
        simpa [hbits] using (hencode value).symm
      simpa [framedListElement, hbits]
        using entry_empty_evalsInTime (word value) hword
          remaining scratch output
  | cons bit bits =>
      have hword :
          encodeAlphabetWord (word value) = bit :: bits := by
        simpa [hbits] using (hencode value).symm
      simpa [framedListElement, hbits] using
        entry_nonempty_evalsInTime bit bits
          (word value) hword remaining scratch output

end Undec.Core.Holant.Bridge.ListDeserializer

namespace Undec.Core.Holant.Bridge.ListDeserializer

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Complexity.TM2Run
open Turing

/-- Process every physical frame once, including zero-length payloads. -/
noncomputable def body_any_evalsInTime
    {α : Type} (encoding : BitEncoding α)
    (word : α → List Alphabet)
    (hencode : ∀ value,
      encoding.encode value = encodeAlphabetWord (word value))
    (values : List α)
    (remaining scratch output : List Bool) :
    StateTransition.EvalsToInTime machine.step
      (cfg .scan reset
        (framedListBody encoding values ++ remaining)
        scratch output)
      (some (cfg .scan reset remaining
        ((encodeAlphabetWord
          (statementListBody word values)).reverse ++ scratch)
          output))
      (framedListBody encoding values).length := by
  induction values generalizing remaining scratch with
  | nil =>
      simpa [statementListBody, encodeAlphabetWord] using
        StateTransition.EvalsToInTime.refl machine.step
          (cfg .scan reset remaining scratch output)
  | cons value values ih =>
      let rest := framedListBody encoding values
      let entry := framedListElement encoding value
      let entryCode :=
        encodeAlphabetWord (.comma :: word value)
      obtain entryRun := Classical.choice
        (entry_any_evalsInTime encoding word hencode
          value (rest ++ remaining) scratch output)
      have restRun :=
        ih remaining (entryCode.reverse ++ scratch)
      have complete :=
        StateTransition.EvalsToInTime.trans machine.step
          ((encoding.encode value).length + 1)
          rest.length
          (cfg .scan reset ((entry ++ rest) ++ remaining)
            scratch output)
          (cfg .scan reset (rest ++ remaining)
            (entryCode.reverse ++ scratch) output)
          (some (cfg .scan reset remaining
            ((encodeAlphabetWord
              (statementListBody word values)).reverse ++
              (entryCode.reverse ++ scratch)) output))
          (by simpa only [List.append_assoc, entry, rest, entryCode]
            using entryRun)
          restRun
      have hbound :
          rest.length +
            ((encoding.encode value).length + 1) ≤
          (framedListBody encoding (value :: values)).length := by
        simp [rest, framedListBody, framedListElement,
          framedListPayload_length]
        omega
      convert EvalsToInTime.mono complete hbound using 1 <;>
        simp [rest, entry, entryCode, statementListBody,
          List.reverse_append, List.reverse_cons,
          List.append_assoc]

/-- Bracketed-list length is bounded by the physical framed input length,
including arbitrary numbers of empty elements. -/
theorem statementList_length_le_framed
    {α : Type} (encoding : BitEncoding α)
    (word : α → List Alphabet)
    (hencode : ∀ value,
      encoding.encode value = encodeAlphabetWord (word value))
    (values : List α) :
    (encodeList word values).length ≤
      (listBitEncoding encoding).size values := by
  induction values with
  | nil =>
      simp [encodeList_length, listBitEncoding_size,
        listEncodingTokenCount]
  | cons value values ih =>
      have hsize :
          encoding.size value =
            3 * (word value).length := by
        simp [BitEncoding.size, hencode,
          encodeAlphabetWord_length]
      rw [encodeList_length_cons]
      simp only [listBitEncoding_size,
        listEncodingTokenCount] at ih ⊢
      omega

/-- The finite scanner produces the bitized statement list in time linear
in the complete framed input, with no nonempty-element assumption. -/
noncomputable def framedList_any_evalsInTime
    {α : Type} (encoding : BitEncoding α)
    (word : α → List Alphabet)
    (hencode : ∀ value,
      encoding.encode value = encodeAlphabetWord (word value))
    (values : List α) :
    StateTransition.EvalsToInTime machine.step
      (Turing.initList machine
        ((listBitEncoding encoding).encode values))
      (some (Turing.haltList machine
        (encodeAlphabetWord (encodeList word values))))
      (4 * ((listBitEncoding encoding).encode values).length + 2) := by
  let input := (listBitEncoding encoding).encode values
  let body := framedListBody encoding values
  let bodyCode :=
    encodeAlphabetWord (statementListBody word values)
  let braCode := encodeAlphabetSymbol .bra
  let ketCode := encodeAlphabetSymbol .ket
  let outputWord := encodeAlphabetWord (encodeList word values)
  let scratchBody := bodyCode.reverse ++ braCode.reverse
  let scratchFinal := ketCode.reverse ++ scratchBody
  have inputShape : input = body ++ [true, true] :=
    listBitEncoding_encode_eq_body encoding values
  have outputShape : outputWord =
      braCode ++ bodyCode ++ ketCode := by
    simp [outputWord, braCode, bodyCode, ketCode,
      encodeList_eq_statementListBody,
      encodeAlphabetWord_append, encodeAlphabetWord_cons]
  have scratchFinal_reverse :
      scratchFinal.reverse = outputWord := by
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
      (body_any_evalsInTime encoding word hencode
        values [true, true] braCode.reverse [])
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
      (encodeList word values).length ≤ input.length := by
    simpa [input, BitEncoding.size] using
      statementList_length_le_framed encoding word hencode values
  have outputLength :
      outputWord.length =
        3 * (encodeList word values).length :=
    encodeAlphabetWord_length _
  have scratchLength :
      scratchFinal.length = outputWord.length := by
    have h := congrArg List.length scratchFinal_reverse
    simpa only [List.length_reverse] using h
  have hbound :
      (scratchFinal.length + 1) +
        (1 + (body.length + 1)) ≤
      4 * input.length + 2 := by
    have hin := congrArg List.length inputShape
    simp only [List.length_append, List.length_cons,
      List.length_nil] at hin
    omega
  convert EvalsToInTime.mono complete hbound using 1;
    simp [initList_eq_cfg, input]

/-- Complete standard TM2 endpoint for a framed list of possibly empty
bitized statement words. -/
noncomputable def framedToBitizedAnyWitness
    {α : Type} (encoding : BitEncoding α)
    (word : α → List Alphabet)
    (hencode : ∀ value,
      encoding.encode value = encodeAlphabetWord (word value)) :
    Turing.TM2ComputableInPolyTime
      (listBitEncoding encoding).encode
      (fun values : List α =>
        encodeAlphabetWord (encodeList word values))
      (id : List α → List α) where
  tm := machine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.C 2 + Polynomial.C 4 * Polynomial.X
  outputsFun values := by
    unfold Turing.TM2OutputsInTime
    simpa [Nat.add_comm] using
      framedList_any_evalsInTime encoding word hencode values

end Undec.Core.Holant.Bridge.ListDeserializer
