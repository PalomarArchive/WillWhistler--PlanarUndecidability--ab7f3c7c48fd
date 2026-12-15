module

public import Undec.Core.Holant.Statement.EncodingProperties
public import Undec.Core.Holant.Encoding.List
public import Undec.Core.Holant.Complexity.TM2.Run
public import Mathlib.Tactic

/-!
# Reading the public comma-delimited natural list

The Potts source word contains a bracketed list of *unwrapped* binary
naturals. The generic wrapped-list parser does not apply to that syntax.
This finite TM2 reverses the public word and inserts the two-bit framed
list controls while copying each natural's bits. A leading separator is
removed at the end, so zero and empty lists are handled uniformly.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.Potts.NaturalListParser

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Complexity.TM2Run
open Turing

inductive Stack
  | input
  | scratch
  | output
  deriving DecidableEq

instance : Fintype Stack where
  elems := {.input, .scratch, .output}
  complete stack := by cases stack <;> simp

abbrev stackAlphabet : Stack → Type
  | .input => Alphabet
  | .scratch => Alphabet
  | .output => Bool

inductive Label
  | initialise
  | reverse
  | scan
  | trim
  deriving DecidableEq

instance : Fintype Label where
  elems := {.initialise, .reverse, .scan, .trim}
  complete label := by cases label <;> simp

def isBit : Option Alphabet → Bool
  | some (.bit _) => true
  | _ => false

def bitValue : Option Alphabet → Bool
  | some (.bit bit) => bit
  | _ => false

/-- Four pushes create a spare separator followed by the end token. -/
def pushInitial :
    Turing.TM2.Stmt stackAlphabet Label (Option Alphabet) :=
  .push .output (fun _ => true)
    (.push .output (fun _ => true)
      (.push .output (fun _ => false)
        (.push .output (fun _ => true)
          (.goto fun _ => .reverse))))

/-- Prepend the framed payload token for the buffered source bit. -/
def pushPayload
    (next : Turing.TM2.Stmt stackAlphabet Label (Option Alphabet)) :
    Turing.TM2.Stmt stackAlphabet Label (Option Alphabet) :=
  .push .output bitValue
    (.push .output (fun _ => false) next)

/-- Prepend one framed-list element separator. -/
def pushSeparator
    (next : Turing.TM2.Stmt stackAlphabet Label (Option Alphabet)) :
    Turing.TM2.Stmt stackAlphabet Label (Option Alphabet) :=
  .push .output (fun _ => false)
    (.push .output (fun _ => true) next)

/-- Finite standard TM2 from public natural-list syntax to the canonical
Boolean framed-list encoding. -/
abbrev machine : Turing.FinTM2 where
  K := Stack
  k₀ := .input
  k₁ := .output
  Γ := stackAlphabet
  Γk₀Fin := inferInstanceAs (Fintype Alphabet)
  Λ := Label
  main := .initialise
  σ := Option Alphabet
  initialState := none
  m
    | .initialise => pushInitial
    | .reverse =>
        .pop .input (fun _ symbol => symbol)
          (.branch Option.isSome
            (.push .scratch
              (fun state => state.getD .blank)
              (.goto fun _ => .reverse))
            (.goto fun _ => .scan))
    | .scan =>
        .pop .scratch (fun _ symbol => symbol)
          (.branch (fun state => decide (state = some .bra))
            (.goto fun _ => .trim)
            (.branch (fun state => decide (state = some .comma))
              (pushSeparator (.goto fun _ => .scan))
              (.branch isBit
                (pushPayload (.goto fun _ => .scan))
                (.goto fun _ => .scan))))
    | .trim =>
        .pop .output (fun _ _ => none)
          (.pop .output (fun _ _ => none) .halt)

def wordStacks
    (input scratch : List Alphabet) (output : List Bool) :
    ∀ stack : Stack, List (stackAlphabet stack)
  | .input => input
  | .scratch => scratch
  | .output => output

def cfg (label : Label) (state : Option Alphabet)
    (input scratch : List Alphabet) (output : List Bool) :
    machine.Cfg :=
  ⟨some label, state, wordStacks input scratch output⟩

@[simp] theorem wordStacks_input
    (input scratch : List Alphabet) (output : List Bool) :
    wordStacks input scratch output .input = input := rfl

@[simp] theorem wordStacks_scratch
    (input scratch : List Alphabet) (output : List Bool) :
    wordStacks input scratch output .scratch = scratch := rfl

@[simp] theorem wordStacks_output
    (input scratch : List Alphabet) (output : List Bool) :
    wordStacks input scratch output .output = output := rfl

@[simp] theorem wordStacks_update_input
    (input replacement scratch : List Alphabet)
    (output : List Bool) :
    Function.update (wordStacks input scratch output)
      .input replacement =
        wordStacks replacement scratch output := by
  funext stack
  cases stack <;> simp [wordStacks, Function.update]

@[simp] theorem wordStacks_update_scratch
    (input scratch replacement : List Alphabet)
    (output : List Bool) :
    Function.update (wordStacks input scratch output)
      .scratch replacement =
        wordStacks input replacement output := by
  funext stack
  cases stack <;> simp [wordStacks, Function.update]

@[simp] theorem wordStacks_update_output
    (input scratch : List Alphabet)
    (output replacement : List Bool) :
    Function.update (wordStacks input scratch output)
      .output replacement =
        wordStacks input scratch replacement := by
  funext stack
  cases stack <;> simp [wordStacks, Function.update]

theorem initList_eq_cfg (word : List Alphabet) :
    Turing.initList machine word =
      cfg .initialise none word [] [] := by
  unfold Turing.initList cfg wordStacks machine
  congr 1
  funext stack
  cases stack <;> rfl

theorem step_initialise (state : Option Alphabet)
    (input scratch : List Alphabet) (output : List Bool) :
    machine.step
        (cfg .initialise state input scratch output) =
      some (cfg .reverse state input scratch
        ([true, false, true, true] ++ output)) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg, pushInitial]
  rfl

theorem step_reverse_cons (state : Option Alphabet)
    (symbol : Alphabet) (remaining scratch : List Alphabet)
    (output : List Bool) :
    machine.step
        (cfg .reverse state (symbol :: remaining)
          scratch output) =
      some (cfg .reverse (some symbol) remaining
        (symbol :: scratch) output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg]
  rfl

theorem step_reverse_nil (state : Option Alphabet)
    (scratch : List Alphabet) (output : List Bool) :
    machine.step (cfg .reverse state [] scratch output) =
      some (cfg .scan none [] scratch output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg]
  rfl

theorem step_scan_bit (state : Option Alphabet)
    (bit : Bool) (remaining : List Alphabet)
    (output : List Bool) :
    machine.step
        (cfg .scan state [] (.bit bit :: remaining) output) =
      some (cfg .scan (some (.bit bit)) [] remaining
        (false :: bit :: output)) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg, pushPayload,
    isBit, bitValue]
  rfl

theorem step_scan_comma (state : Option Alphabet)
    (remaining : List Alphabet) (output : List Bool) :
    machine.step
        (cfg .scan state [] (.comma :: remaining) output) =
      some (cfg .scan (some .comma) [] remaining
        ([true, false] ++ output)) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg, pushSeparator,
    isBit]
  rfl

theorem step_scan_ket (state : Option Alphabet)
    (remaining : List Alphabet) (output : List Bool) :
    machine.step
        (cfg .scan state [] (.ket :: remaining) output) =
      some (cfg .scan (some .ket) [] remaining output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg, isBit]
  rfl

theorem step_scan_bra (state : Option Alphabet)
    (remaining : List Alphabet) (output : List Bool) :
    machine.step
        (cfg .scan state [] (.bra :: remaining) output) =
      some (cfg .trim (some .bra) [] remaining output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, cfg]
  rfl

theorem step_trim (state : Option Alphabet)
    (output : List Bool) :
    machine.step
        (cfg .trim state [] []
          ([true, false] ++ output)) =
      some (Turing.haltList machine output) := by
  simp [Turing.FinTM2.step, Turing.TM2.step,
    Turing.TM2.stepAux, Turing.haltList, cfg]
  congr 2
  funext stack
  cases stack <;> rfl

/-- The public body has one comma before each binary natural. -/
def statementBody : List ℕ → List Alphabet
  | [] => []
  | value :: values => .comma :: encodeNat value ++
      statementBody values

@[simp] theorem statementBody_length
    (values : List ℕ) :
    (statementBody values).length =
      (values.map fun value =>
        1 + (encodeNat value).length).sum := by
  induction values with
  | nil => rfl
  | cons value values ih =>
      simp [statementBody, ih]
      omega

theorem encodeList_eq_statementBody
    (values : List ℕ) :
    encodeList encodeNat values =
      .bra :: statementBody values ++ [.ket] := by
  simp [encodeList]
  induction values with
  | nil => rfl
  | cons value values ih =>
      simp [statementBody, ih]

/-- Each reversed source comma creates a separator before the entry whose
bits have just been copied. The spare leading separator is trimmed. -/
def bodyOutput : List ℕ → List Bool
  | [] => []
  | value :: values =>
      [true, false] ++
        framedListPayload (natBitEncoding.encode value) ++
        bodyOutput values

theorem bodyOutput_append_initial
    (values : List ℕ) :
    bodyOutput values ++ [true, false, true, true] =
      [true, false] ++
        (listBitEncoding natBitEncoding).encode values := by
  induction values with
  | nil =>
      simp [bodyOutput, listBitEncoding_encode_nil]
  | cons value values ih =>
      rw [bodyOutput, List.append_assoc]
      rw [ih, listBitEncoding_encode_cons]
      simp [framedListElement, List.append_assoc]

/-- Reverse the public word into scratch in one step per symbol. -/
def reverse_evalsInTime
    (state : Option Alphabet)
    (input scratch : List Alphabet)
    (output : List Bool) :
    StateTransition.EvalsToInTime machine.step
      (cfg .reverse state input scratch output)
      (some (cfg .scan none []
        (input.reverse ++ scratch) output))
      (input.length + 1) := by
  induction input generalizing state scratch with
  | nil =>
      simpa using evalsToInTime_one machine.step
        (step_reverse_nil state scratch output)
  | cons symbol remaining ih =>
      have first := evalsToInTime_one machine.step
        (step_reverse_cons state symbol remaining scratch output)
      have rest := ih (some symbol) (symbol :: scratch)
      have complete := StateTransition.EvalsToInTime.trans
        machine.step 1 (remaining.length + 1)
        (cfg .reverse state (symbol :: remaining) scratch output)
        (cfg .reverse (some symbol) remaining
          (symbol :: scratch) output)
        (some (cfg .scan none []
          (remaining.reverse ++ symbol :: scratch) output))
        first rest
      convert complete using 1 <;>
        simp [List.reverse_cons, List.append_assoc]

/-- State after scanning a sequence of source bit symbols. -/
def bitEndState :
    Option Alphabet → List Bool → Option Alphabet
  | state, [] => state
  | _, bit :: bits => bitEndState (some (.bit bit)) bits

/-- The scan prepends framed bits while reading the source bits backwards. -/
def bits_evalsInTime
    (state : Option Alphabet) (read : List Bool)
    (remaining : List Alphabet) (output : List Bool) :
    StateTransition.EvalsToInTime machine.step
      (cfg .scan state []
        (encodeBits read ++ remaining) output)
      (some (cfg .scan (bitEndState state read) [] remaining
        (framedListPayload read.reverse ++ output)))
      read.length := by
  induction read generalizing state output with
  | nil =>
      change StateTransition.EvalsToInTime machine.step
        (cfg .scan state [] remaining output)
        (some (cfg .scan state [] remaining output)) 0
      exact StateTransition.EvalsToInTime.refl machine.step _
  | cons bit bits ih =>
      have first := evalsToInTime_one machine.step
        (step_scan_bit state bit
          (encodeBits bits ++ remaining) output)
      have rest := ih (some (.bit bit))
        (false :: bit :: output)
      have complete := StateTransition.EvalsToInTime.trans
        machine.step 1 bits.length
        (cfg .scan state []
          (encodeBits (bit :: bits) ++ remaining) output)
        (cfg .scan (some (.bit bit)) []
          (encodeBits bits ++ remaining)
          (false :: bit :: output))
        (some (cfg .scan
          (bitEndState (some (.bit bit)) bits) [] remaining
          (framedListPayload bits.reverse ++
            false :: bit :: output)))
        (by simpa [encodeBits] using first) rest
      convert complete using 1 <;>
        simp [bitEndState, List.reverse_cons,
          framedListPayload_append, List.append_assoc]

/-- Scan exactly one canonical natural atom in reverse order. -/
theorem naturalBits_evalsInTime
    (state : Option Alphabet) (value : ℕ)
    (remaining : List Alphabet) (output : List Bool) :
    Nonempty (Σ ending : Option Alphabet,
      StateTransition.EvalsToInTime machine.step
        (cfg .scan state []
          ((encodeNat value).reverse ++ remaining) output)
        (some (cfg .scan ending [] remaining
          (framedListPayload (natBitEncoding.encode value) ++
            output)))
        (encodeNat value).length) := by
  let read := (natBitEncoding.encode value).reverse
  refine ⟨bitEndState state read, ?_⟩
  simpa [read, encodeNat, encodeBits,
    natBitEncoding_encode, List.map_reverse] using
    bits_evalsInTime state read remaining output

/-- Scan the comma-prefixed body from right to left. -/
theorem body_evalsInTime
    (state : Option Alphabet) (values : List ℕ)
    (remaining : List Alphabet) (output : List Bool) :
    Nonempty (Σ ending : Option Alphabet,
      StateTransition.EvalsToInTime machine.step
        (cfg .scan state []
          ((statementBody values).reverse ++ remaining)
          output)
        (some (cfg .scan ending [] remaining
          (bodyOutput values ++ output)))
        (statementBody values).length) := by
  induction values generalizing state remaining output with
  | nil =>
      refine ⟨state, ?_⟩
      change StateTransition.EvalsToInTime machine.step
        (cfg .scan state [] remaining output)
        (some (cfg .scan state [] remaining output)) 0
      exact StateTransition.EvalsToInTime.refl machine.step _
  | cons value values ih =>
      let afterTail :=
        (encodeNat value).reverse ++ .comma :: remaining
      obtain ⟨tailState, tailRun⟩ :=
        ih state afterTail output
      obtain ⟨bitState, bitRun⟩ :=
        naturalBits_evalsInTime tailState value
          (.comma :: remaining)
          (bodyOutput values ++ output)
      have commaRun := evalsToInTime_one machine.step
        (step_scan_comma bitState remaining
          (framedListPayload (natBitEncoding.encode value) ++
            bodyOutput values ++ output))
      have firstTwo := StateTransition.EvalsToInTime.trans
        machine.step (statementBody values).length
          (encodeNat value).length
        (cfg .scan state []
          ((statementBody values).reverse ++ afterTail)
          output)
        (cfg .scan tailState [] afterTail
          (bodyOutput values ++ output))
        (some (cfg .scan bitState [] (.comma :: remaining)
          (framedListPayload (natBitEncoding.encode value) ++
            bodyOutput values ++ output)))
        tailRun (by simpa [afterTail,
          List.append_assoc] using bitRun)
      have complete := StateTransition.EvalsToInTime.trans
        machine.step
          ((statementBody values).length +
            (encodeNat value).length) 1
        (cfg .scan state []
          ((statementBody values).reverse ++ afterTail)
          output)
        (cfg .scan bitState [] (.comma :: remaining)
          (framedListPayload (natBitEncoding.encode value) ++
            bodyOutput values ++ output))
        (some (cfg .scan (some .comma) [] remaining
          ([true, false] ++
            framedListPayload (natBitEncoding.encode value) ++
            bodyOutput values ++ output)))
        (by simpa [Nat.add_comm] using firstTwo) commaRun
      refine ⟨some .comma, ?_⟩
      convert complete using 1 <;>
        simp [statementBody, bodyOutput,
          afterTail, List.reverse_append,
          List.append_assoc];
        omega

/-- Exact public-list run, including the empty list and empty natural
payloads. The linear bound counts the reversal and the scan. -/
theorem naturalList_evalsInTime
    (values : List ℕ) :
    Nonempty (StateTransition.EvalsToInTime machine.step
      (Turing.initList machine (encodeList encodeNat values))
      (some (Turing.haltList machine
        ((listBitEncoding natBitEncoding).encode values)))
      (2 * (encodeList encodeNat values).length + 3)) := by
  let word := encodeList encodeNat values
  let initial : List Bool := [true, false, true, true]
  let output := (listBitEncoding natBitEncoding).encode values
  have hword :
      word.reverse =
        .ket :: (statementBody values).reverse ++ [.bra] := by
    simp [word, encodeList_eq_statementBody,
      List.reverse_append, List.reverse_cons]
  have houtput :
      bodyOutput values ++ initial =
        [true, false] ++ output := by
    exact bodyOutput_append_initial values
  have hinit : StateTransition.EvalsToInTime machine.step
      (Turing.initList machine word)
      (some (cfg .reverse none word [] initial)) 1 := by
    simpa [initList_eq_cfg, initial] using
      (evalsToInTime_one machine.step
        (step_initialise none word [] []))
  have hreverse :=
    reverse_evalsInTime none word [] initial
  have hket : StateTransition.EvalsToInTime machine.step
      (cfg .scan none [] word.reverse initial)
      (some (cfg .scan (some .ket) []
        ((statementBody values).reverse ++ [.bra])
        initial)) 1 := by
    simpa [hword] using
      (evalsToInTime_one machine.step
        (step_scan_ket none
          ((statementBody values).reverse ++ [.bra])
          initial))
  obtain ⟨ending, hbody⟩ :=
    body_evalsInTime (some .ket) values [.bra] initial
  have hbra := evalsToInTime_one machine.step
    (step_scan_bra ending []
      (bodyOutput values ++ initial))
  have htrim : StateTransition.EvalsToInTime machine.step
      (cfg .trim (some .bra) [] []
        (bodyOutput values ++ initial))
      (some (Turing.haltList machine output)) 1 := by
    rw [houtput]
    exact evalsToInTime_one machine.step
      (step_trim (some .bra) output)
  have h12 := StateTransition.EvalsToInTime.trans
    machine.step 1 (word.length + 1)
    (Turing.initList machine word)
    (cfg .reverse none word [] initial)
    (some (cfg .scan none [] word.reverse initial))
    hinit (by simpa using hreverse)
  have h123 := StateTransition.EvalsToInTime.trans
    machine.step (word.length + 2) 1
    (Turing.initList machine word)
    (cfg .scan none [] word.reverse initial)
    (some (cfg .scan (some .ket) []
      ((statementBody values).reverse ++ [.bra]) initial))
    (by convert h12 using 1) hket
  have h1234 := StateTransition.EvalsToInTime.trans
    machine.step (word.length + 3)
      (statementBody values).length
    (Turing.initList machine word)
    (cfg .scan (some .ket) []
      ((statementBody values).reverse ++ [.bra]) initial)
    (some (cfg .scan ending [] [.bra]
      (bodyOutput values ++ initial)))
    (by convert h123 using 1; omega) hbody
  have h12345 := StateTransition.EvalsToInTime.trans
    machine.step
      (word.length + 3 + (statementBody values).length) 1
    (Turing.initList machine word)
    (cfg .scan ending [] [.bra]
      (bodyOutput values ++ initial))
    (some (cfg .trim (some .bra) [] []
      (bodyOutput values ++ initial)))
    (by convert h1234 using 1; omega) hbra
  have complete := StateTransition.EvalsToInTime.trans
    machine.step
      (word.length + 4 + (statementBody values).length) 1
    (Turing.initList machine word)
    (cfg .trim (some .bra) [] []
      (bodyOutput values ++ initial))
    (some (Turing.haltList machine output))
    (by convert h12345 using 1; omega) htrim
  refine ⟨?_⟩
  convert complete using 1;
    simp [word, encodeList_eq_statementBody];
    omega

/-- A concrete linear-time standard TM2 for the public unwrapped natural
list, producing the exact self-delimiting framed Boolean list. -/
noncomputable def naturalListPolytimeWitness :
    Turing.TM2ComputableInPolyTime
      (encodeList encodeNat)
      (listBitEncoding natBitEncoding).encode
      (id : List ℕ → List ℕ) where
  tm := machine
  inputAlphabet := Equiv.refl Alphabet
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.C 3 + Polynomial.C 2 * Polynomial.X
  outputsFun values := by
    unfold Turing.TM2OutputsInTime
    let run := Classical.choice
      (naturalList_evalsInTime values)
    simpa [Nat.add_comm, Nat.add_left_comm,
      Nat.add_assoc] using run

end Undec.Core.Holant.Problem.Potts.NaturalListParser
