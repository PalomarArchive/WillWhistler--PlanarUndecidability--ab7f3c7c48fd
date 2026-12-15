module

public import Undec.Core.Holant.Bridge.ChallengeListReserializer.Local
public import Mathlib.Tactic

/-!
# Exact runs of the bracketed-list reserializer

Balanced interiors preserve the nonempty depth stack during reverse
traversal. The list-level proof then processes entries from last to first,
prepending each Boolean frame so that the final output has source order.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge.ListReserializer

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Complexity.TM2Run
open Turing

/-- The Boolean payload corresponding to a word of statement symbols. -/
def payloadWord (word : List Alphabet) : List Bool :=
  framedListPayload (encodeAlphabetWord word)

@[simp] theorem payloadWord_nil : payloadWord [] = [] := rfl

@[simp] theorem payloadWord_append
    (first second : List Alphabet) :
    payloadWord (first ++ second) =
      payloadWord first ++ payloadWord second := by
  simp [payloadWord, encodeAlphabetWord,
    List.flatMap_append]

@[simp] theorem payloadWord_singleton (symbol : Alphabet) :
    payloadWord [symbol] = symbolPayload symbol := by
  simp [payloadWord, symbolPayload, encodeAlphabetWord]

@[simp] theorem payloadWord_cons
    (symbol : Alphabet) (word : List Alphabet) :
    payloadWord (symbol :: word) =
      symbolPayload symbol ++ payloadWord word := by
  simpa only [List.singleton_append] using
    (by simpa [payloadWord_singleton] using
      payloadWord_append [symbol] word)

/-- Reading symbols from the input stack into scratch reverses their order
without changing the output or depth stacks. -/
def reverse_evalsInTime (state : State)
    (input scratch : List Alphabet) (depth : List Unit)
    (output : List Bool) :
    StateTransition.EvalsToInTime machine.step
      (cfg .reverse state input scratch depth output)
      (some (cfg .start reset []
        (input.reverse ++ scratch) depth output))
      (input.length + 1) := by
  induction input generalizing state scratch with
  | nil =>
      simpa using
        (evalsToInTime_one machine.step
          (step_reverse_nil state scratch depth output))
  | cons symbol remaining ih =>
      have firstStep :
          StateTransition.EvalsToInTime machine.step
            (cfg .reverse state (symbol :: remaining)
              scratch depth output)
            (some (cfg .reverse (some symbol, false)
              remaining (symbol :: scratch) depth output)) 1 :=
        evalsToInTime_one machine.step
          (step_reverse_cons state symbol remaining scratch depth output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 (remaining.length + 1)
          (cfg .reverse state (symbol :: remaining)
            scratch depth output)
          (cfg .reverse (some symbol, false)
            remaining (symbol :: scratch) depth output)
          (some (cfg .start reset []
            (remaining.reverse ++ symbol :: scratch) depth output))
          firstStep (ih (some symbol, false) (symbol :: scratch))
      convert complete using 1 <;>
        simp [List.reverse_cons, List.append_assoc]

/-- A balanced word read backwards restores any nonempty bracket stack.
The chosen ending control state is irrelevant to subsequent scanning. -/
theorem balanced_evalsInTime {word : List Alphabet}
    (hword : BracketWord word)
    (state : State) (remaining : List Alphabet)
    (depthTail : List Unit) (output : List Bool) :
    Nonempty (Σ ending : State,
      StateTransition.EvalsToInTime machine.step
        (cfg .entry state [] (word.reverse ++ remaining)
          (() :: depthTail) output)
        (some (cfg .entry ending [] remaining
          (() :: depthTail) (payloadWord word ++ output)))
        word.length) := by
  induction hword generalizing state remaining depthTail output with
  | empty =>
      refine ⟨⟨state, ?_⟩⟩
      simpa using StateTransition.EvalsToInTime.refl
        machine.step
        (cfg .entry state [] remaining (() :: depthTail) output)
  | atom symbol hbra hket =>
      refine ⟨⟨(some symbol, false), ?_⟩⟩
      simpa using evalsToInTime_one machine.step
        (step_entry_atom state symbol hbra hket
          remaining (() :: depthTail) output)
  | @append first second hfirst hsecond ihfirst ihsecond =>
      obtain ⟨⟨middleState, secondRun⟩⟩ :=
        ihsecond state (first.reverse ++ remaining)
          depthTail output
      obtain ⟨⟨ending, firstRun⟩⟩ :=
        ihfirst middleState remaining depthTail
          (payloadWord second ++ output)
      refine ⟨⟨ending, ?_⟩⟩
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step second.length first.length
          (cfg .entry state []
            ((first ++ second).reverse ++ remaining)
            (() :: depthTail) output)
          (cfg .entry middleState []
            (first.reverse ++ remaining)
            (() :: depthTail)
            (payloadWord second ++ output))
          (some (cfg .entry ending [] remaining
            (() :: depthTail)
            (payloadWord first ++
              (payloadWord second ++ output))))
          (by simpa [List.reverse_append, List.append_assoc]
            using secondRun)
          firstRun
      convert complete using 1 <;>
        simp [List.length_append, List.append_assoc]
  | @wrap interior hinterior ih =>
      let afterKet := symbolPayload .ket ++ output
      have ketStep :
          StateTransition.EvalsToInTime machine.step
            (cfg .entry state []
              (.ket :: (interior.reverse ++ .bra :: remaining))
              (() :: depthTail) output)
            (some (cfg .entry (some .ket, false) []
              (interior.reverse ++ .bra :: remaining)
              (() :: () :: depthTail) afterKet)) 1 :=
        evalsToInTime_one machine.step
          (by simpa only [afterKet] using
            (step_entry_ket state
              (interior.reverse ++ .bra :: remaining)
              (() :: depthTail) output))
      obtain ⟨⟨middleState, interiorRun⟩⟩ :=
        ih (some .ket, false) (.bra :: remaining)
          (() :: depthTail) afterKet
      have braStep :
          StateTransition.EvalsToInTime machine.step
            (cfg .entry middleState [] (.bra :: remaining)
              (() :: () :: depthTail)
              (payloadWord interior ++ afterKet))
            (some (cfg .entry (some .bra, true) [] remaining
              (() :: depthTail)
              (symbolPayload .bra ++
                (payloadWord interior ++ afterKet)))) 1 :=
        evalsToInTime_one machine.step
          (step_entry_bra_nested middleState remaining depthTail
            (payloadWord interior ++ afterKet))
      have firstTwo :=
        StateTransition.EvalsToInTime.trans
          machine.step 1 interior.length
          (cfg .entry state []
            (.ket :: (interior.reverse ++ .bra :: remaining))
            (() :: depthTail) output)
          (cfg .entry (some .ket, false) []
            (interior.reverse ++ .bra :: remaining)
            (() :: () :: depthTail) afterKet)
          (some (cfg .entry middleState [] (.bra :: remaining)
            (() :: () :: depthTail)
            (payloadWord interior ++ afterKet)))
          ketStep interiorRun
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step (interior.length + 1) 1
          (cfg .entry state []
            (.ket :: (interior.reverse ++ .bra :: remaining))
            (() :: depthTail) output)
          (cfg .entry middleState [] (.bra :: remaining)
            (() :: () :: depthTail)
            (payloadWord interior ++ afterKet))
          (some (cfg .entry (some .bra, true) [] remaining
            (() :: depthTail)
            (symbolPayload .bra ++
              (payloadWord interior ++ afterKet))))
          firstTwo braStep
      refine ⟨⟨(some .bra, true), ?_⟩⟩
      convert complete using 1 <;>
        simp [afterKet, List.reverse_cons,
          List.reverse_append, List.append_assoc,
          payloadWord_cons, payloadWord_append];
        omega

@[simp] theorem framedListElement_wrappedWord (word : WrappedWord) :
    framedListElement wrappedWordBitEncoding word =
      payloadWord word.val ++ [true, false] := by
  rfl

/-- A wrapped entry consumes its closing bracket, balanced interior,
opening bracket, and preceding outer-list comma. -/
theorem entry_evalsInTime
    (word : WrappedWord) (state : State)
    (remaining : List Alphabet) (output : List Bool) :
    Nonempty (Σ ending : State,
      StateTransition.EvalsToInTime machine.step
        (cfg .between state []
          (word.val.reverse ++ .comma :: remaining) [] output)
        (some (cfg .between ending [] remaining []
          (framedListElement wrappedWordBitEncoding word ++ output)))
        (word.val.length + 1)) := by
  obtain ⟨interior, hinterior, hword⟩ := word.property
  let afterKet := symbolPayload .ket ++ [true, false] ++ output
  have ketStep :
      StateTransition.EvalsToInTime machine.step
        (cfg .between state []
          (.ket :: (interior.reverse ++ .bra :: .comma :: remaining))
          [] output)
        (some (cfg .entry (some .ket, false) []
          (interior.reverse ++ .bra :: .comma :: remaining)
          [()] afterKet)) 1 :=
    evalsToInTime_one machine.step
      (by simpa only [afterKet, List.append_assoc] using
        (step_between_ket state
          (interior.reverse ++ .bra :: .comma :: remaining) output))
  obtain ⟨⟨middleState, interiorRun⟩⟩ :=
    balanced_evalsInTime hinterior (some .ket, false)
      (.bra :: .comma :: remaining) [] afterKet
  have braStep :
      StateTransition.EvalsToInTime machine.step
        (cfg .entry middleState [] (.bra :: .comma :: remaining)
          [()] (payloadWord interior ++ afterKet))
        (some (cfg .afterEntry (some .bra, false) []
          (.comma :: remaining) []
          (symbolPayload .bra ++
            (payloadWord interior ++ afterKet)))) 1 :=
    evalsToInTime_one machine.step
      (step_entry_bra_final middleState (.comma :: remaining)
        (payloadWord interior ++ afterKet))
  have commaStep :
      StateTransition.EvalsToInTime machine.step
        (cfg .afterEntry (some .bra, false) []
          (.comma :: remaining) []
          (symbolPayload .bra ++
            (payloadWord interior ++ afterKet)))
        (some (cfg .between (some .comma, false) [] remaining []
          (symbolPayload .bra ++
            (payloadWord interior ++ afterKet)))) 1 :=
    evalsToInTime_one machine.step
      (step_afterEntry_comma (some .bra, false) remaining
        (symbolPayload .bra ++
          (payloadWord interior ++ afterKet)))
  have firstTwo :=
    StateTransition.EvalsToInTime.trans
      machine.step 1 interior.length
      (cfg .between state []
        (.ket :: (interior.reverse ++ .bra :: .comma :: remaining))
        [] output)
      (cfg .entry (some .ket, false) []
        (interior.reverse ++ .bra :: .comma :: remaining)
        [()] afterKet)
      (some (cfg .entry middleState []
        (.bra :: .comma :: remaining) [()]
        (payloadWord interior ++ afterKet)))
      ketStep interiorRun
  have firstThree :=
    StateTransition.EvalsToInTime.trans
      machine.step (interior.length + 1) 1
      (cfg .between state []
        (.ket :: (interior.reverse ++ .bra :: .comma :: remaining))
        [] output)
      (cfg .entry middleState []
        (.bra :: .comma :: remaining) [()]
        (payloadWord interior ++ afterKet))
      (some (cfg .afterEntry (some .bra, false) []
        (.comma :: remaining) []
        (symbolPayload .bra ++
          (payloadWord interior ++ afterKet))))
      firstTwo braStep
  have complete :=
    StateTransition.EvalsToInTime.trans
      machine.step (1 + (interior.length + 1)) 1
      (cfg .between state []
        (.ket :: (interior.reverse ++ .bra :: .comma :: remaining))
        [] output)
      (cfg .afterEntry (some .bra, false) []
        (.comma :: remaining) []
        (symbolPayload .bra ++
          (payloadWord interior ++ afterKet)))
      (some (cfg .between (some .comma, false) [] remaining []
        (symbolPayload .bra ++
          (payloadWord interior ++ afterKet))))
      firstThree commaStep
  refine ⟨⟨(some .comma, false), ?_⟩⟩
  convert complete using 1 <;>
    simp [hword, afterKet, List.reverse_append,
      List.reverse_cons, payloadWord_cons,
      payloadWord_append, List.append_assoc];
    omega

/-- The scanner consumes every outer-list entry from right to left and
prepends each resulting frame, recovering source order. -/
theorem body_evalsInTime
    (words : List WrappedWord) (state : State)
    (remaining : List Alphabet) (output : List Bool) :
    Nonempty (Σ ending : State,
      StateTransition.EvalsToInTime machine.step
        (cfg .between state []
          ((wrappedListBody words).reverse ++ remaining) [] output)
        (some (cfg .between ending [] remaining []
          (framedListBody wrappedWordBitEncoding words ++ output)))
        (wrappedListBody words).length) := by
  induction words generalizing state remaining output with
  | nil =>
      refine ⟨⟨state, ?_⟩⟩
      simpa [wrappedListBody] using
        StateTransition.EvalsToInTime.refl machine.step
          (cfg .between state [] remaining [] output)
  | cons word words ih =>
      obtain ⟨⟨middleState, restRun⟩⟩ :=
        ih state (word.val.reverse ++ .comma :: remaining) output
      obtain ⟨⟨ending, entryRun⟩⟩ :=
        entry_evalsInTime word middleState remaining
          (framedListBody wrappedWordBitEncoding words ++ output)
      have complete :=
        StateTransition.EvalsToInTime.trans
          machine.step (wrappedListBody words).length
          (word.val.length + 1)
          (cfg .between state []
            ((wrappedListBody words).reverse ++
              (word.val.reverse ++ .comma :: remaining)) [] output)
          (cfg .between middleState []
            (word.val.reverse ++ .comma :: remaining) []
            (framedListBody wrappedWordBitEncoding words ++ output))
          (some (cfg .between ending [] remaining []
            (framedListElement wrappedWordBitEncoding word ++
              (framedListBody wrappedWordBitEncoding words ++ output))))
          restRun entryRun
      refine ⟨⟨ending, ?_⟩⟩
      convert complete using 1 <;>
        simp [wrappedListBody, List.reverse_append,
          List.reverse_cons, List.append_assoc];
        omega

/-- The complete machine reserializes the canonical bracketed list in
at most twice its input length plus two steps. -/
noncomputable def encodeList_evalsInTime
    (words : List WrappedWord) :
    StateTransition.EvalsToInTime machine.step
      (Turing.initList machine (encodeList Subtype.val words))
      (some (Turing.haltList machine
        ((listBitEncoding wrappedWordBitEncoding).encode words)))
      (2 * (encodeList Subtype.val words).length + 2) := by
  let input := encodeList Subtype.val words
  let body := wrappedListBody words
  have shape : input = .bra :: body ++ [.ket] :=
    encodeList_wrappedWords words
  have reversedInput :
      input.reverse = .ket :: (body.reverse ++ [.bra]) := by
    simp [shape, List.reverse_append, List.reverse_cons]
  have initStep :
      StateTransition.EvalsToInTime machine.step
        (cfg .initialise reset input [] [] [])
        (some (cfg .reverse reset input [] [] [true, true])) 1 :=
    evalsToInTime_one machine.step
      (step_initialise reset input [] [] [])
  have reverseRun :
      StateTransition.EvalsToInTime machine.step
        (cfg .reverse reset input [] [] [true, true])
        (some (cfg .start reset []
          (.ket :: (body.reverse ++ [.bra])) [] [true, true]))
        (input.length + 1) := by
    simpa only [List.append_nil, reversedInput] using
      (reverse_evalsInTime reset input [] [] [true, true])
  have startStep :
      StateTransition.EvalsToInTime machine.step
        (cfg .start reset []
          (.ket :: (body.reverse ++ [.bra])) [] [true, true])
        (some (cfg .between (some .ket, false) []
          (body.reverse ++ [.bra]) [] [true, true])) 1 :=
    evalsToInTime_one machine.step
      (step_start_ket reset (body.reverse ++ [.bra]) [] [true, true])
  obtain ⟨ending, bodyRun⟩ := Classical.choice
    (body_evalsInTime words (some .ket, false) [.bra] [true, true])
  have finishStep :
      StateTransition.EvalsToInTime machine.step
        (cfg .between ending [] [.bra] []
          (framedListBody wrappedWordBitEncoding words ++ [true, true]))
        (some (Turing.haltList machine
          (framedListBody wrappedWordBitEncoding words ++ [true, true])))
        1 :=
    evalsToInTime_one machine.step
      (step_between_bra ending
        (framedListBody wrappedWordBitEncoding words ++ [true, true]))
  have firstTwo :=
    StateTransition.EvalsToInTime.trans machine.step
      1 (input.length + 1)
      (cfg .initialise reset input [] [] [])
      (cfg .reverse reset input [] [] [true, true])
      (some (cfg .start reset []
        (.ket :: (body.reverse ++ [.bra])) [] [true, true]))
      initStep reverseRun
  have firstThree :=
    StateTransition.EvalsToInTime.trans machine.step
      (input.length + 1 + 1) 1
      (cfg .initialise reset input [] [] [])
      (cfg .start reset []
        (.ket :: (body.reverse ++ [.bra])) [] [true, true])
      (some (cfg .between (some .ket, false) []
        (body.reverse ++ [.bra]) [] [true, true]))
      firstTwo startStep
  have firstFour :=
    StateTransition.EvalsToInTime.trans machine.step
      (1 + (input.length + 1 + 1)) body.length
      (cfg .initialise reset input [] [] [])
      (cfg .between (some .ket, false) []
        (body.reverse ++ [.bra]) [] [true, true])
      (some (cfg .between ending [] [.bra] []
        (framedListBody wrappedWordBitEncoding words ++ [true, true])))
      firstThree bodyRun
  have complete :=
    StateTransition.EvalsToInTime.trans machine.step
      (body.length + (1 + (input.length + 1 + 1))) 1
      (cfg .initialise reset input [] [] [])
      (cfg .between ending [] [.bra] []
        (framedListBody wrappedWordBitEncoding words ++ [true, true]))
      (some (Turing.haltList machine
        (framedListBody wrappedWordBitEncoding words ++ [true, true])))
      firstFour finishStep
  convert complete using 1 <;>
    simp [initList_eq_cfg, listBitEncoding_encode_eq_body,
      input, body, shape] at *;
    omega

/-- A linear-time physical bridge from bracketed lists of wrapped words
to the library's Boolean framed-list format. -/
noncomputable def wrappedListWitness :
    Turing.TM2ComputableInPolyTime
      (encodeList Subtype.val)
      (listBitEncoding wrappedWordBitEncoding).encode
      (id : List WrappedWord → List WrappedWord) where
  tm := machine
  inputAlphabet := Equiv.refl Alphabet
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.C 2 + Polynomial.C 2 * Polynomial.X
  outputsFun words := by
    unfold Turing.TM2OutputsInTime
    simpa [Nat.add_comm] using encodeList_evalsInTime words

/-- Reuse the same bracket scanner for any injectively encoded element
whose public word has one balanced outer bracket pair. This is the list
adapter needed when a reduction's intermediate query type differs from
the challenge's planar-input type. -/
noncomputable def encodedWrappedListWitness
    {α : Type} (encode : α → List Alphabet)
    (hinj : Function.Injective encode)
    (hwrapped : ∀ value, WrappedBracketWord (encode value)) :
    Turing.TM2ComputableInPolyTime
      (encodeList encode)
      (listBitEncoding (bitizedEncoding encode hinj)).encode
      (id : List α → List α) where
  tm := machine
  inputAlphabet := Equiv.refl Alphabet
  outputAlphabet := Equiv.refl Bool
  time := wrappedListWitness.time
  outputsFun values := by
    let wrap (value : α) : WrappedWord :=
      ⟨encode value, hwrapped value⟩
    have hraw :
        encodeList Subtype.val (values.map wrap) =
          encodeList encode values := by
      simp [encodeList, wrap, List.flatMap_map]
    have hframed :
        (listBitEncoding wrappedWordBitEncoding).encode
            (values.map wrap) =
          (listBitEncoding (bitizedEncoding encode hinj)).encode
            values := by
      apply listBitEncoding_encode_map_of_encode_eq
      intro value
      rfl
    simpa [wrappedListWitness, hraw, hframed] using
      wrappedListWitness.outputsFun (values.map wrap)

/-- The same machine bridges statement-encoded planar query lists to
framed query lists without decoding their individual entries. -/
noncomputable def queryListWitness {d : ℕ}
    (P : Presentation d) :
    Turing.TM2ComputableInPolyTime
      (encodeList (encodePlaneInput P))
      (listBitEncoding (planeInputBitEncoding P)).encode
      (id : List (PlaneInput P) → List (PlaneInput P)) where
  tm := machine
  inputAlphabet := Equiv.refl Alphabet
  outputAlphabet := Equiv.refl Bool
  time := wrappedListWitness.time
  outputsFun queries := by
    simpa [wrappedListWitness, encodeList_planeInput_map,
      framed_planeInput_map]
      using wrappedListWitness.outputsFun
        (queries.map (planeInputWrappedWord P))

/-- The entry grammar also covers exact values, so the same direction of
reserialization is available for answer lists. -/
noncomputable def valueListWitness {d : ℕ}
    (P : Presentation d) :
    Turing.TM2ComputableInPolyTime
      (encodeList (encodeValue P))
      (listBitEncoding (valueBitEncoding P)).encode
      (id : List P.K → List P.K) where
  tm := machine
  inputAlphabet := Equiv.refl Alphabet
  outputAlphabet := Equiv.refl Bool
  time := wrappedListWitness.time
  outputsFun values := by
    simpa [wrappedListWitness, encodeList_value_map,
      framed_value_map]
      using wrappedListWitness.outputsFun
        (values.map (valueWrappedWord P))

end Undec.Core.Holant.Bridge.ListReserializer
