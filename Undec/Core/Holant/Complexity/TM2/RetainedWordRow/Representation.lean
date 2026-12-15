module

public import Undec.Core.Holant.Complexity.TM2.RetainedWordRow.Definition

/-!
# Generic retained-row stack representation

These lemmas expose only the stack equations required to audit the generic
row host.  In particular, client input and output stacks are described by
the standard `initList` and `haltList` configurations of the supplied
witness, so the host never assumes anything about the client's private work
stacks.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2RetainedWordRow

open Turing

noncomputable section

variable {Retained Entry Result : Type}
variable {retainedEncoding : BitEncoding Retained}
variable {entryEncoding : BitEncoding Entry}
variable {resultEncoding : BitEncoding Result}
variable {transform :
  Retained × Entry → Result}

variable (witness :
  EntryWitness retainedEncoding entryEncoding
    resultEncoding transform)

/-! ## External/client alphabet round trips -/

@[simp]
theorem inputSymbols_nil :
    inputSymbols witness [] = [] :=
  rfl

@[simp]
theorem inputSymbols_cons
    (bit : Bool) (bits : List Bool) :
    inputSymbols witness (bit :: bits) =
      witness.inputAlphabet.invFun bit ::
        inputSymbols witness bits :=
  rfl

@[simp]
theorem outputSymbols_nil :
    outputSymbols witness [] = [] :=
  rfl

@[simp]
theorem outputSymbols_cons
    (bit : Bool) (bits : List Bool) :
    outputSymbols witness (bit :: bits) =
      witness.outputAlphabet.invFun bit ::
        outputSymbols witness bits :=
  rfl

@[simp]
theorem outputAlphabet_outputSymbols
    (bits : List Bool) :
    (outputSymbols witness bits).map
        witness.outputAlphabet =
      bits := by
  simp [outputSymbols]

/-! ## Standard client stack families -/

@[simp]
theorem initInnerStacks_input
    (bits : List Bool) :
    initInnerStacks witness bits
        (inner witness).k₀ =
      inputSymbols witness bits := by
  simp [initInnerStacks, Turing.initList]

@[simp]
theorem haltInnerStacks_output
    (bits : List Bool) :
    haltInnerStacks witness bits
        (inner witness).k₁ =
      outputSymbols witness bits := by
  simp [haltInnerStacks, Turing.haltList]

theorem initInnerStacks_eq_initList_stacks
    (bits : List Bool) :
    initInnerStacks witness bits =
      (Turing.initList
        (inner witness)
        (inputSymbols witness bits)).stk :=
  rfl

theorem haltInnerStacks_eq_haltList_stacks
    (bits : List Bool) :
    haltInnerStacks witness bits =
      (Turing.haltList
        (inner witness)
        (outputSymbols witness bits)).stk :=
  rfl

@[simp]
theorem initInnerStacks_nil :
    initInnerStacks witness [] =
      emptyInnerStacks witness := by
  funext stack
  by_cases hstack :
      stack = (inner witness).k₀
  · subst stack
    simp [initInnerStacks, emptyInnerStacks,
      Turing.initList]
  · simp [initInnerStacks, emptyInnerStacks,
      Turing.initList, hstack]

@[simp]
theorem haltInnerStacks_nil :
    haltInnerStacks witness [] =
      emptyInnerStacks witness := by
  funext stack
  by_cases hstack :
      stack = (inner witness).k₁
  · subst stack
    simp [haltInnerStacks, emptyInnerStacks,
      Turing.haltList]
  · simp [haltInnerStacks, emptyInnerStacks,
      Turing.haltList, hstack]

@[simp]
theorem initInnerStacks_push
    (bit : Bool) (bits : List Bool) :
    Function.update
        (initInnerStacks witness bits)
        (inner witness).k₀
        (witness.inputAlphabet.invFun bit ::
          inputSymbols witness bits) =
      initInnerStacks witness (bit :: bits) := by
  funext stack
  by_cases hstack :
      stack = (inner witness).k₀
  · subst stack
    simp
  · simp [initInnerStacks, Turing.initList,
      hstack]

/-- Replacing the complete client input stack by the symbols for a new
external word yields that word's standard initial stack family. -/
@[simp]
theorem initInnerStacks_update
    (source target : List Bool) :
    Function.update
        (initInnerStacks witness source)
        (inner witness).k₀
        (inputSymbols witness target) =
      initInnerStacks witness target := by
  funext stack
  by_cases hstack :
      stack = (inner witness).k₀
  · subst stack
    simp
  · simp [initInnerStacks, Turing.initList,
      hstack]

@[simp]
theorem initInnerStacks_push_two
    (first second : Bool)
    (bits : List Bool) :
    Function.update
        (initInnerStacks witness bits)
        (inner witness).k₀
        (witness.inputAlphabet.invFun first ::
          witness.inputAlphabet.invFun second ::
          inputSymbols witness bits) =
      initInnerStacks witness
        (first :: second :: bits) := by
  simpa using
    initInnerStacks_update witness bits
      (first :: second :: bits)

@[simp]
theorem haltInnerStacks_pop
    (bit : Bool) (bits : List Bool) :
    Function.update
        (haltInnerStacks witness (bit :: bits))
        (inner witness).k₁
        (outputSymbols witness bits) =
      haltInnerStacks witness bits := by
  funext stack
  by_cases hstack :
      stack = (inner witness).k₁
  · subst stack
    simp
  · simp [haltInnerStacks, Turing.haltList,
      hstack]

@[simp]
theorem emptyInnerStacks_update_nil
    (stack : (inner witness).K) :
    Function.update
        (emptyInnerStacks witness)
        stack [] =
      emptyInnerStacks witness := by
  funext target
  by_cases htarget : target = stack
  · subst target
    simp [emptyInnerStacks]
  · simp [emptyInnerStacks, htarget]

/-! ## Caller stack updates -/

@[simp]
theorem rowStacks_update_input
    (input replacement retainedReverse retainedScratch
      entryReverse resultReverse output : List Bool)
    (innerStacks :
      ∀ stack : (inner witness).K,
        List ((inner witness).Γ stack)) :
    Function.update
        (rowStacks witness input retainedReverse
          retainedScratch entryReverse resultReverse
          output innerStacks)
        (.inl .input) replacement =
      rowStacks witness replacement retainedReverse
        retainedScratch entryReverse resultReverse
        output innerStacks := by
  funext stack
  cases stack with
  | inl stack =>
      cases stack <;> simp [rowStacks]
  | inr stack =>
      simp [rowStacks]

@[simp]
theorem rowStacks_update_retainedReverse
    (input retainedReverse replacement retainedScratch
      entryReverse resultReverse output : List Bool)
    (innerStacks :
      ∀ stack : (inner witness).K,
        List ((inner witness).Γ stack)) :
    Function.update
        (rowStacks witness input retainedReverse
          retainedScratch entryReverse resultReverse
          output innerStacks)
        (.inl .retainedReverse) replacement =
      rowStacks witness input replacement
        retainedScratch entryReverse resultReverse
        output innerStacks := by
  funext stack
  cases stack with
  | inl stack =>
      cases stack <;> simp [rowStacks]
  | inr stack =>
      simp [rowStacks]

@[simp]
theorem rowStacks_update_retainedScratch
    (input retainedReverse retainedScratch replacement
      entryReverse resultReverse output : List Bool)
    (innerStacks :
      ∀ stack : (inner witness).K,
        List ((inner witness).Γ stack)) :
    Function.update
        (rowStacks witness input retainedReverse
          retainedScratch entryReverse resultReverse
          output innerStacks)
        (.inl .retainedScratch) replacement =
      rowStacks witness input retainedReverse
        replacement entryReverse resultReverse
        output innerStacks := by
  funext stack
  cases stack with
  | inl stack =>
      cases stack <;> simp [rowStacks]
  | inr stack =>
      simp [rowStacks]

@[simp]
theorem rowStacks_update_entryReverse
    (input retainedReverse retainedScratch entryReverse
      replacement resultReverse output : List Bool)
    (innerStacks :
      ∀ stack : (inner witness).K,
        List ((inner witness).Γ stack)) :
    Function.update
        (rowStacks witness input retainedReverse
          retainedScratch entryReverse resultReverse
          output innerStacks)
        (.inl .entryReverse) replacement =
      rowStacks witness input retainedReverse
        retainedScratch replacement resultReverse
        output innerStacks := by
  funext stack
  cases stack with
  | inl stack =>
      cases stack <;> simp [rowStacks]
  | inr stack =>
      simp [rowStacks]

@[simp]
theorem rowStacks_update_resultReverse
    (input retainedReverse retainedScratch entryReverse
      resultReverse replacement output : List Bool)
    (innerStacks :
      ∀ stack : (inner witness).K,
        List ((inner witness).Γ stack)) :
    Function.update
        (rowStacks witness input retainedReverse
          retainedScratch entryReverse resultReverse
          output innerStacks)
        (.inl .resultReverse) replacement =
      rowStacks witness input retainedReverse
        retainedScratch entryReverse replacement
        output innerStacks := by
  funext stack
  cases stack with
  | inl stack =>
      cases stack <;> simp [rowStacks]
  | inr stack =>
      simp [rowStacks]

@[simp]
theorem rowStacks_update_output
    (input retainedReverse retainedScratch entryReverse
      resultReverse output replacement : List Bool)
    (innerStacks :
      ∀ stack : (inner witness).K,
        List ((inner witness).Γ stack)) :
    Function.update
        (rowStacks witness input retainedReverse
          retainedScratch entryReverse resultReverse
          output innerStacks)
        (.inl .output) replacement =
      rowStacks witness input retainedReverse
        retainedScratch entryReverse resultReverse
        replacement innerStacks := by
  funext stack
  cases stack with
  | inl stack =>
      cases stack <;> simp [rowStacks]
  | inr stack =>
      simp [rowStacks]

@[simp]
theorem rowStacks_update_inner
    (input retainedReverse retainedScratch
      entryReverse resultReverse output : List Bool)
    (innerStacks :
      ∀ stack : (inner witness).K,
        List ((inner witness).Γ stack))
    (stack : (inner witness).K)
    (replacement :
      List ((inner witness).Γ stack)) :
    Function.update
        (rowStacks witness input retainedReverse
          retainedScratch entryReverse resultReverse
          output innerStacks)
        (.inr stack) replacement =
      rowStacks witness input retainedReverse
        retainedScratch entryReverse resultReverse
        output
        (Function.update innerStacks
          stack replacement) := by
  funext target
  cases target with
  | inl target =>
      cases target <;> simp [rowStacks]
  | inr target =>
      by_cases htarget : target = stack
      · subst target
        simp [rowStacks]
      · simp [rowStacks, htarget]

end

end Undec.Core.Holant.Complexity.TM2RetainedWordRow
