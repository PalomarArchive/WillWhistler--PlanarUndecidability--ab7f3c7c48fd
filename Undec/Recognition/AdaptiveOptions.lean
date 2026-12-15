module

public import Undec.Statement.Defs
public import Undec.Core.Holant.Bridge.ChallengeFramedEncoding
public import Undec.Core.Holant.Complexity.Structured.Conditional
public import Undec.Core.Holant.Complexity.Structured.Constant
public import Undec.Core.Holant.Complexity.Structured.FramedListSingleton
public import Undec.Core.Holant.Complexity.Structured.ProductRouting

/-! Turn a public optional query into a framed list containing at most one query. -/

@[expose] public section

namespace Undec

/-- The presence symbol and the injective payload encoding determine an option. -/
theorem encodeOption_injective {α : Type} {encode : α → List Alphabet} (inj : Function.Injective encode) :
    Function.Injective (encodeOption encode) := by
  intro a b h
  cases a <;> cases b
  · rfl
  · simp [encodeOption] at h
  · simp [encodeOption] at h
  · simpa [encodeOption, inj.eq_iff] using h

namespace Recognition

open Undec.Core.Holant
open Undec.Core.Holant.Bridge (bitizedEncoding encodeAlphabetWord encodeAlphabetSymbol)
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Complexity.TM2Run

private abbrev optionHeaderMachine : Turing.FinTM2 where
  K := Unit
  k₀ := ()
  k₁ := ()
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Bool
  initialState := false
  m _ := .pop () (fun _ tag => tag.getD false)
    (.pop () (fun tag _ => tag)
      (.pop () (fun tag _ => tag)
        (.push () (fun _ => true) (.push () id (.push () (fun _ => false) (.load (fun _ => false) .halt))))))

private theorem optionHeader_step (tag second third : Bool) (payload : List Bool) :
    optionHeaderMachine.step (Turing.initList optionHeaderMachine (tag :: second :: third :: payload)) =
      some (Turing.haltList optionHeaderMachine (false :: tag :: true :: payload)) :=
  rfl

private abbrev headerEncoding := prodBitEncoding boolBitEncoding bitstringEncoding

private def optionParts {α : Type} (encode : α → List Alphabet) : Option α → Bool × List Bool
  | none => (false, [])
  | some value => (true, encodeAlphabetWord (encode value))

private noncomputable def optionHeaderProgram {α : Type} (encode : α → List Alphabet)
    (inj : Function.Injective encode) :
    Program (Option α) (Bool × List Bool) (bitizedEncoding (encodeOption encode) (encodeOption_injective inj))
      headerEncoding where
  run := optionParts encode
  outputSize := by
    refine ⟨1, 1, fun value => ?_⟩
    have sameSize : headerEncoding.size (optionParts encode value) =
        (bitizedEncoding (encodeOption encode) (encodeOption_injective inj)).size value := by
      cases value <;> rfl
    change headerEncoding.size (optionParts encode value) ≤
      1 * ((bitizedEncoding (encodeOption encode) (encodeOption_injective inj)).size value + 1) ^ 1
    rw [sameSize, pow_one, one_mul]
    exact Nat.le_succ _
  polytime := ⟨{
    tm := optionHeaderMachine
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := 1
    outputsFun := by
      intro value
      unfold Turing.TM2OutputsInTime
      cases value with
      | none =>
        simpa [encodeAlphabetWord, encodeOption, encodeAlphabetSymbol, optionParts, prodBitEncoding, productFirstFrame]
          using evalsToInTime_one optionHeaderMachine.step (optionHeader_step false true true [])
      | some value =>
        simpa [encodeAlphabetWord, encodeOption, encodeAlphabetSymbol, optionParts, prodBitEncoding, productFirstFrame]
          using evalsToInTime_one optionHeaderMachine.step
            (optionHeader_step true false false (encodeAlphabetWord (encode value))) }⟩

private noncomputable def selectFramedSingleton :
    Program (Bool × List Bool) (List (List Bool)) headerEncoding (listBitEncoding bitstringEncoding) :=
  let listEncoding := listBitEncoding bitstringEncoding
  let tag := projectFirst boolBitEncoding bitstringEncoding
  let present := (singletonFramedList bitstringEncoding).comp (projectSecond boolBitEncoding bitstringEncoding)
  let absent := constant headerEncoding listEncoding []
  (selectByBool listEncoding).comp (tag.fanout (present.fanout absent))

private theorem selectFramedSingleton_run (value : Bool × List Bool) :
    selectFramedSingleton.run value = if value.1 then [value.2] else [] := by
  simp [selectFramedSingleton]

/-- The optional query conversion has polynomial encoded size and a bit-machine implementation. -/
theorem optionStatementList_certificate {α : Type} (encode : α → List Alphabet)
    (inj : Function.Injective encode) :
    let input := bitizedEncoding (encodeOption encode) (encodeOption_injective inj)
    let output := listBitEncoding (bitizedEncoding encode inj)
    PolynomialOutputSize input output Option.toList ∧ PolytimeComputable input output Option.toList := by
  let raw := selectFramedSingleton.comp (optionHeaderProgram encode inj)
  have output (value : Option α) : (listBitEncoding bitstringEncoding).encode (raw.run value) =
      (listBitEncoding (bitizedEncoding encode inj)).encode (value.toList) := by
    change (listBitEncoding bitstringEncoding).encode (selectFramedSingleton.run (optionParts encode value)) = _
    rw [selectFramedSingleton_run]
    cases value <;> simp [optionParts, Option.toList, listBitEncoding_encode_eq_body, framedListBody, framedListElement]
  exact ⟨PolynomialOutputSize.transport_encoding id Option.toList (fun _ => rfl) output raw.outputSize,
    PolytimeComputable.transport_encoding id Option.toList (fun _ => rfl) output raw.polytime⟩

/-- Decode a public optional query to its framed list. A present empty payload
still occupies one list entry. -/
noncomputable def optionStatementListProgram {α : Type} (encode : α → List Alphabet)
    (inj : Function.Injective encode) :
    Program (Option α) (List α) (bitizedEncoding (encodeOption encode) (encodeOption_injective inj))
      (listBitEncoding (bitizedEncoding encode inj)) where
  run := Option.toList
  outputSize := (optionStatementList_certificate encode inj).1
  polytime := (optionStatementList_certificate encode inj).2

@[simp]
theorem optionStatementListProgram_run {α : Type} (encode : α → List Alphabet)
    (inj : Function.Injective encode) (value : Option α) :
    (optionStatementListProgram encode inj).run value = value.toList :=
  rfl

end Recognition
end Undec
