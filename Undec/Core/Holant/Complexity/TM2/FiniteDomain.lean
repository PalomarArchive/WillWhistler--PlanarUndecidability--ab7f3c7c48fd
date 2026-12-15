module

public import Undec.Core.Holant.Complexity.BitModel
public import Undec.Core.Holant.Complexity.SizeRelation
public import Undec.Core.Holant.Complexity.TM2.Run
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.List.Infix
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Standard machines for fixed finite input domains

Every function on a fixed finite input domain can be compiled into a finite
lookup transducer. The construction gives a binary-encoded Turing machine
for arbitrary input and output encodings.

The machine stores the consumed canonical input prefix in finite control.
After the input is exhausted it decodes that prefix, selects the corresponding
finite output word, and writes the word from a reversed finite suffix table.
On a canonical input `x`, the exact running time is

`|encode x| + |encode (f x)| + 2`.

The finite prefix and output-suffix tables, transition equations, exact scan
and write runs, finite output bound, and polynomial endpoint are all exposed.
This is intended for genuinely fixed domains such as fixed-prime scalar
operations and finite branch tables.  It is not a substitute for an
unbounded list, natural-number, or varying-domain algorithm.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.TM2FiniteDomain

open Turing
open Undec.Core.Holant.Complexity.TM2Run

noncomputable section

variable {Input Output : Type}
variable [Fintype Input]

/-! ## Finite input-prefix and output-suffix tables -/

/-- Every prefix of every canonical input word, with the empty prefix
included even when the input type is empty. -/
def inputPrefixes
    (inputEncoding : BitEncoding Input) :
    Finset (List Bool) :=
  {[]} ∪
    Finset.univ.biUnion
      (fun input =>
        (inputEncoding.encode input).inits.toFinset)

/-- A prefix state of the finite input trie. -/
abbrev InputPrefix
    (inputEncoding : BitEncoding Input) :=
  ↥(inputPrefixes inputEncoding)

/-- The empty input prefix is always a trie state. -/
def emptyInputPrefix
    (inputEncoding : BitEncoding Input) :
    InputPrefix inputEncoding :=
  ⟨[], by simp [inputPrefixes]⟩

/-- Every prefix of a canonical input word occurs in the finite trie. -/
theorem mem_inputPrefixes_of_isPrefix
    (inputEncoding : BitEncoding Input)
    (input : Input)
    (consumed : List Bool)
    (hprefix :
      consumed <+: inputEncoding.encode input) :
    consumed ∈ inputPrefixes inputEncoding := by
  apply Finset.mem_union_right
  apply Finset.mem_biUnion.mpr
  exact
    ⟨input, Finset.mem_univ input,
      by simpa using hprefix⟩

/-- Extend a trie state by one bit, falling back to the empty state only on
a noncanonical prefix. -/
def extendInputPrefix
    (inputEncoding : BitEncoding Input)
    (consumed : InputPrefix inputEncoding)
    (bit : Bool) :
    InputPrefix inputEncoding :=
  if h :
      consumed.val ++ [bit] ∈
        inputPrefixes inputEncoding then
    ⟨consumed.val ++ [bit], h⟩
  else
    emptyInputPrefix inputEncoding

/-- On a known trie edge, extension has the expected underlying word. -/
@[simp]
theorem extendInputPrefix_val
    (inputEncoding : BitEncoding Input)
    (consumed : InputPrefix inputEncoding)
    (bit : Bool)
    (hedge :
      consumed.val ++ [bit] ∈
        inputPrefixes inputEncoding) :
    (extendInputPrefix
      inputEncoding consumed bit).val =
      consumed.val ++ [bit] := by
  simp [extendInputPrefix, hedge]

/-- All suffixes of all reversed canonical output words, with the empty
suffix included even when the input type is empty. -/
def outputSuffixes
    (outputEncoding : BitEncoding Output)
    (function : Input → Output) :
    Finset (List Bool) :=
  {[]} ∪
    Finset.univ.biUnion
      (fun input =>
        ((outputEncoding.encode
          (function input)).reverse.tails.toFinset))

/-- A state in the finite output-suffix writer. -/
abbrev OutputSuffix
    (outputEncoding : BitEncoding Output)
    (function : Input → Output) :=
  ↥(outputSuffixes outputEncoding function)

/-- The empty output suffix is always a writer state. -/
def emptyOutputSuffix
    (outputEncoding : BitEncoding Output)
    (function : Input → Output) :
    OutputSuffix outputEncoding function :=
  ⟨[], by simp [outputSuffixes]⟩

/-- Every suffix of a reversed canonical output word occurs in the finite
writer table. -/
theorem mem_outputSuffixes_of_isSuffix
    (outputEncoding : BitEncoding Output)
    (function : Input → Output)
    (input : Input)
    (suffix : List Bool)
    (hsuffix :
      suffix <:+
        (outputEncoding.encode
          (function input)).reverse) :
    suffix ∈ outputSuffixes outputEncoding function := by
  apply Finset.mem_union_right
  apply Finset.mem_biUnion.mpr
  exact
    ⟨input, Finset.mem_univ input,
      by simpa using hsuffix⟩

/-- The complete reversed output word is a writer state. -/
def initialOutputSuffix
    (outputEncoding : BitEncoding Output)
    (function : Input → Output)
    (input : Input) :
    OutputSuffix outputEncoding function :=
  ⟨(outputEncoding.encode
      (function input)).reverse,
    mem_outputSuffixes_of_isSuffix
      outputEncoding function input _
      List.suffix_rfl⟩

/-- The writer table is closed under deleting its first bit. -/
theorem tail_mem_outputSuffixes
    (outputEncoding : BitEncoding Output)
    (function : Input → Output)
    (suffix : List Bool)
    (hsuffix :
      suffix ∈ outputSuffixes
        outputEncoding function) :
    suffix.tail ∈
      outputSuffixes outputEncoding function := by
  cases suffix with
  | nil =>
      simp [outputSuffixes]
  | cons bit remaining =>
      change
        remaining ∈
          outputSuffixes outputEncoding function
      rw [outputSuffixes, Finset.mem_union] at hsuffix
      rcases hsuffix with hnil | hsuffix
      · simp at hnil
      · rw [Finset.mem_biUnion] at hsuffix
        rcases hsuffix with
          ⟨input, _, hsuffix⟩
        apply Finset.mem_union_right
        apply Finset.mem_biUnion.mpr
        refine
          ⟨input, Finset.mem_univ input, ?_⟩
        simpa only [List.mem_toFinset,
          List.mem_tails] using
          (List.suffix_cons bit remaining).trans
            (by simpa only [List.mem_toFinset,
              List.mem_tails] using hsuffix)

/-- Delete one leading writer bit. -/
def tailOutputSuffix
    (outputEncoding : BitEncoding Output)
    (function : Input → Output)
    (suffix :
      OutputSuffix outputEncoding function) :
    OutputSuffix outputEncoding function :=
  ⟨suffix.val.tail,
    tail_mem_outputSuffixes
      outputEncoding function
      suffix.val suffix.property⟩

/-- Decode a completed prefix and select its finite output word.  A malformed
prefix selects the empty word; canonical runs never use that branch. -/
def outputSuffixOfPrefix
    (inputEncoding : BitEncoding Input)
    (outputEncoding : BitEncoding Output)
    (function : Input → Output)
    (consumed : InputPrefix inputEncoding) :
    OutputSuffix outputEncoding function :=
  match inputEncoding.decode consumed.val with
  | some input =>
      initialOutputSuffix
        outputEncoding function input
  | none =>
      emptyOutputSuffix outputEncoding function

/-- A complete canonical prefix selects exactly its prescribed reversed
output word. -/
@[simp]
theorem outputSuffixOfPrefix_encode
    (inputEncoding : BitEncoding Input)
    (outputEncoding : BitEncoding Output)
    (function : Input → Output)
    (input : Input)
    (hencode :
      inputEncoding.encode input ∈
        inputPrefixes inputEncoding) :
    (outputSuffixOfPrefix
      inputEncoding outputEncoding function
      ⟨inputEncoding.encode input, hencode⟩).val =
        (outputEncoding.encode
          (function input)).reverse := by
  simp [outputSuffixOfPrefix,
    initialOutputSuffix]

/-! ## Finite transducer -/

/-- Input and output stacks of the finite lookup transducer. -/
inductive Stack
  | input
  | output
  deriving DecidableEq

instance : Fintype Stack where
  elems := {.input, .output}
  complete stack := by
    cases stack <;> simp

/-- Input scanning uses the left label; output labels carry a suffix-table
state. -/
abbrev Label
    (outputEncoding : BitEncoding Output)
    (function : Input → Output) :=
  Unit ⊕ OutputSuffix outputEncoding function

/-- The trie prefix and a flag recording the empty-input transition. -/
abbrev State
    (inputEncoding : BitEncoding Input) :=
  InputPrefix inputEncoding × Bool

/-- State update for one input pop. -/
def scanUpdate
    (inputEncoding : BitEncoding Input)
    (state : State inputEncoding)
    (value : Option Bool) :
    State inputEncoding :=
  match value with
  | some bit =>
      (extendInputPrefix
        inputEncoding state.1 bit, false)
  | none =>
      (state.1, true)

/-- Next control label after an input pop. -/
def scanNextLabel
    (inputEncoding : BitEncoding Input)
    (outputEncoding : BitEncoding Output)
    (function : Input → Output)
    (state : State inputEncoding) :
    Label outputEncoding function :=
  if state.2 then
    .inr
      (outputSuffixOfPrefix
        inputEncoding outputEncoding
        function state.1)
  else
    .inl ()

/-- Finite lookup transducer for a function with fixed finite input domain. -/
abbrev machine
    (inputEncoding : BitEncoding Input)
    (outputEncoding : BitEncoding Output)
    (function : Input → Output) :
    Turing.FinTM2 where
  K := Stack
  k₀ := .input
  k₁ := .output
  Γ _ := Bool
  Λ := Label outputEncoding function
  main := .inl ()
  σ := State inputEncoding
  initialState :=
    (emptyInputPrefix inputEncoding, false)
  m
    | .inl () =>
        .pop .input
          (scanUpdate inputEncoding)
          (.goto
            (scanNextLabel inputEncoding
              outputEncoding function))
    | .inr suffix =>
        match suffix.val with
        | [] =>
            .load
              (fun _ =>
                (emptyInputPrefix inputEncoding,
                  false))
              .halt
        | bit :: _ =>
            .push .output (fun _ => bit)
              (.goto fun _ =>
                .inr
                  (tailOutputSuffix
                    outputEncoding function
                    suffix))

/-- Two-stack invariant for the lookup transducer. -/
def wordStacks
    (inputEncoding : BitEncoding Input)
    (outputEncoding : BitEncoding Output)
    (function : Input → Output)
    (input output : List Bool) :
    ∀ stack : Stack,
      List ((machine inputEncoding
        outputEncoding function).Γ stack) :=
  fun stack =>
    match stack with
    | .input => input
    | .output => output

@[simp]
theorem wordStacks_input
    (inputEncoding : BitEncoding Input)
    (outputEncoding : BitEncoding Output)
    (function : Input → Output)
    (input output : List Bool) :
    wordStacks inputEncoding outputEncoding
      function input output .input = input :=
  rfl

@[simp]
theorem wordStacks_output
    (inputEncoding : BitEncoding Input)
    (outputEncoding : BitEncoding Output)
    (function : Input → Output)
    (input output : List Bool) :
    wordStacks inputEncoding outputEncoding
      function input output .output = output :=
  rfl

/-- Updating the input region changes only the input parameter. -/
@[simp]
theorem wordStacks_update_input
    (inputEncoding : BitEncoding Input)
    (outputEncoding : BitEncoding Output)
    (function : Input → Output)
    (input replacement output : List Bool) :
    Function.update
        (wordStacks inputEncoding outputEncoding
          function input output)
        .input replacement =
      wordStacks inputEncoding outputEncoding
        function replacement output := by
  funext stack
  cases stack <;> simp [wordStacks]

/-- Updating the output region changes only the output parameter. -/
@[simp]
theorem wordStacks_update_output
    (inputEncoding : BitEncoding Input)
    (outputEncoding : BitEncoding Output)
    (function : Input → Output)
    (input output replacement : List Bool) :
    Function.update
        (wordStacks inputEncoding outputEncoding
          function input output)
        .output replacement =
      wordStacks inputEncoding outputEncoding
        function input replacement := by
  funext stack
  cases stack <;> simp [wordStacks]

/-- Input-scanning configuration with an accumulated trie state. -/
def scanCfg
    (inputEncoding : BitEncoding Input)
    (outputEncoding : BitEncoding Output)
    (function : Input → Output)
    (consumed : InputPrefix inputEncoding)
    (remaining : List Bool) :
    (machine inputEncoding
      outputEncoding function).Cfg where
  l := some (.inl ())
  var := (consumed, false)
  stk := wordStacks inputEncoding
    outputEncoding function remaining []

/-- Output-writing configuration. -/
def writeCfg
    (inputEncoding : BitEncoding Input)
    (outputEncoding : BitEncoding Output)
    (function : Input → Output)
    (consumed : InputPrefix inputEncoding)
    (remaining :
      OutputSuffix outputEncoding function)
    (written : List Bool) :
    (machine inputEncoding
      outputEncoding function).Cfg where
  l := some (.inr remaining)
  var := (consumed, true)
  stk := wordStacks inputEncoding
    outputEncoding function [] written

/-- Canonical trie state for a complete encoded input. -/
def canonicalInputPrefix
    (inputEncoding : BitEncoding Input)
    (input : Input) :
    InputPrefix inputEncoding :=
  ⟨inputEncoding.encode input,
    mem_inputPrefixes_of_isPrefix
      inputEncoding input _
      List.prefix_rfl⟩

/-- The ordinary initial configuration is the empty-prefix scan
configuration. -/
theorem initList_eq_scanCfg
    (inputEncoding : BitEncoding Input)
    (outputEncoding : BitEncoding Output)
    (function : Input → Output)
    (word : List Bool) :
    Turing.initList
        (machine inputEncoding
          outputEncoding function) word =
      scanCfg inputEncoding outputEncoding
        function
        (emptyInputPrefix inputEncoding) word := by
  unfold Turing.initList scanCfg
    wordStacks machine
  congr 1
  funext stack
  cases stack <;> rfl

/-- A nonempty input scan consumes one bit and follows one trie edge. -/
theorem step_scan_cons
    (inputEncoding : BitEncoding Input)
    (outputEncoding : BitEncoding Output)
    (function : Input → Output)
    (consumed : InputPrefix inputEncoding)
    (bit : Bool)
    (remaining : List Bool) :
    (machine inputEncoding
      outputEncoding function).step
        (scanCfg inputEncoding outputEncoding
          function consumed
          (bit :: remaining)) =
      some
        (scanCfg inputEncoding outputEncoding
          function
          (extendInputPrefix
            inputEncoding consumed bit)
          remaining) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, scanCfg, scanUpdate,
    scanNextLabel]
  rfl

/-- Empty input selects the output suffix associated with the completed
prefix. -/
theorem step_scan_nil
    (inputEncoding : BitEncoding Input)
    (outputEncoding : BitEncoding Output)
    (function : Input → Output)
    (consumed : InputPrefix inputEncoding) :
    (machine inputEncoding
      outputEncoding function).step
        (scanCfg inputEncoding outputEncoding
          function consumed []) =
      some
        (writeCfg inputEncoding outputEncoding
          function consumed
          (outputSuffixOfPrefix
            inputEncoding outputEncoding
            function consumed)
          []) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, scanCfg, writeCfg,
    scanUpdate, scanNextLabel]
  rfl

/-- A nonempty writer state pushes one bit and advances to its tail. -/
theorem step_write_cons
    (inputEncoding : BitEncoding Input)
    (outputEncoding : BitEncoding Output)
    (function : Input → Output)
    (consumed : InputPrefix inputEncoding)
    (bit : Bool)
    (remaining written : List Bool)
    (hsuffix :
      bit :: remaining ∈
        outputSuffixes outputEncoding function) :
    (machine inputEncoding
      outputEncoding function).step
        (writeCfg inputEncoding outputEncoding
          function consumed
          ⟨bit :: remaining, hsuffix⟩
          written) =
      some
        (writeCfg inputEncoding outputEncoding
          function consumed
          (tailOutputSuffix
            outputEncoding function
            ⟨bit :: remaining, hsuffix⟩)
          (bit :: written)) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    machine, writeCfg,
    tailOutputSuffix]
  rfl

/-- The empty writer state halts with the accumulated output word. -/
theorem step_write_nil
    (inputEncoding : BitEncoding Input)
    (outputEncoding : BitEncoding Output)
    (function : Input → Output)
    (consumed : InputPrefix inputEncoding)
    (written : List Bool)
    (hempty :
      [] ∈ outputSuffixes
        outputEncoding function) :
    (machine inputEncoding
      outputEncoding function).step
        (writeCfg inputEncoding outputEncoding
          function consumed ⟨[], hempty⟩
          written) =
      some
        (Turing.haltList
          (machine inputEncoding
            outputEncoding function)
          written) := by
  simp [Turing.FinTM2.step,
    Turing.TM2.step, Turing.TM2.stepAux,
    Turing.haltList, machine, writeCfg,
    emptyInputPrefix]
  congr 2
  funext stack
  cases stack <;> rfl

/-! ## Exact runs -/

/-- Scanning the remaining suffix of one canonical input takes one step per
bit plus the final empty-input transition. -/
def scan_evalsInTime
    (inputEncoding : BitEncoding Input)
    (outputEncoding : BitEncoding Output)
    (function : Input → Output)
    (input : Input)
    (consumed : InputPrefix inputEncoding)
    (remaining : List Bool)
    (hpath :
      consumed.val ++ remaining =
        inputEncoding.encode input) :
    StateTransition.EvalsToInTime
      (machine inputEncoding
        outputEncoding function).step
      (scanCfg inputEncoding outputEncoding
        function consumed remaining)
      (some
        (writeCfg inputEncoding outputEncoding
          function
          (canonicalInputPrefix
            inputEncoding input)
          (initialOutputSuffix
            outputEncoding function input)
          []))
      (remaining.length + 1) := by
  induction remaining generalizing consumed with
  | nil =>
      have hconsumed :
          consumed =
            canonicalInputPrefix
              inputEncoding input := by
        have hval :
            consumed.val =
              inputEncoding.encode input := by
          simpa using hpath
        exact Subtype.ext hval
      subst consumed
      simpa [canonicalInputPrefix,
        outputSuffixOfPrefix,
        initialOutputSuffix] using
        (evalsToInTime_one
          (machine inputEncoding
            outputEncoding function).step
          (step_scan_nil inputEncoding
            outputEncoding function
            (canonicalInputPrefix
              inputEncoding input)))
  | cons bit remaining induction =>
      have hedge :
          consumed.val ++ [bit] ∈
            inputPrefixes inputEncoding := by
        apply mem_inputPrefixes_of_isPrefix
          inputEncoding input
        exact
          ⟨remaining, by
            simpa [List.append_assoc] using
              hpath⟩
      let next :
          InputPrefix inputEncoding :=
        ⟨consumed.val ++ [bit], hedge⟩
      have hextend :
          extendInputPrefix
              inputEncoding consumed bit =
            next := by
        apply Subtype.ext
        simp [next, hedge]
      have hnext :
          next.val ++ remaining =
            inputEncoding.encode input := by
        simpa [next, List.append_assoc] using
          hpath
      have firstStep :
          StateTransition.EvalsToInTime
            (machine inputEncoding
              outputEncoding function).step
            (scanCfg inputEncoding
              outputEncoding function
              consumed (bit :: remaining))
            (some
              (scanCfg inputEncoding
                outputEncoding function
                next remaining))
            1 := by
        rw [← hextend]
        exact
          evalsToInTime_one
            (machine inputEncoding
              outputEncoding function).step
            (step_scan_cons inputEncoding
              outputEncoding function
              consumed bit remaining)
      have complete :=
        StateTransition.EvalsToInTime.trans
          (machine inputEncoding
            outputEncoding function).step
          1
          (remaining.length + 1)
          (scanCfg inputEncoding
            outputEncoding function
            consumed (bit :: remaining))
          (scanCfg inputEncoding
            outputEncoding function
            next remaining)
          (some
            (writeCfg inputEncoding
              outputEncoding function
              (canonicalInputPrefix
                inputEncoding input)
              (initialOutputSuffix
                outputEncoding function input)
              []))
          firstStep
          (induction next hnext)
      simpa using complete

/-- Writing a finite output suffix takes one step per bit plus the final
empty-suffix halt transition. -/
def write_evalsInTime
    (inputEncoding : BitEncoding Input)
    (outputEncoding : BitEncoding Output)
    (function : Input → Output)
    (consumed : InputPrefix inputEncoding)
    (remaining written : List Bool)
    (hsuffix :
      remaining ∈
        outputSuffixes outputEncoding function) :
    StateTransition.EvalsToInTime
      (machine inputEncoding
        outputEncoding function).step
      (writeCfg inputEncoding outputEncoding
        function consumed
        ⟨remaining, hsuffix⟩ written)
      (some
        (Turing.haltList
          (machine inputEncoding
            outputEncoding function)
          (remaining.reverse ++ written)))
      (remaining.length + 1) := by
  induction remaining generalizing written with
  | nil =>
      simpa using
        (evalsToInTime_one
          (machine inputEncoding
            outputEncoding function).step
          (step_write_nil inputEncoding
            outputEncoding function
            consumed written hsuffix))
  | cons bit remaining induction =>
      have htail :
          remaining ∈
            outputSuffixes
              outputEncoding function :=
        tail_mem_outputSuffixes
          outputEncoding function
          (bit :: remaining) hsuffix
      have hnext :
          tailOutputSuffix
              outputEncoding function
              ⟨bit :: remaining, hsuffix⟩ =
            (⟨remaining, htail⟩ :
              OutputSuffix
                outputEncoding function) := by
        apply Subtype.ext
        rfl
      have firstStep :
          StateTransition.EvalsToInTime
            (machine inputEncoding
              outputEncoding function).step
            (writeCfg inputEncoding
              outputEncoding function
              consumed
              ⟨bit :: remaining, hsuffix⟩
              written)
            (some
              (writeCfg inputEncoding
                outputEncoding function
                consumed
                ⟨remaining, htail⟩
                (bit :: written)))
            1 :=
        by
          rw [← hnext]
          exact
            evalsToInTime_one
              (machine inputEncoding
                outputEncoding function).step
              (step_write_cons inputEncoding
                outputEncoding function
                consumed bit remaining written
                hsuffix)
      have complete :=
        StateTransition.EvalsToInTime.trans
          (machine inputEncoding
            outputEncoding function).step
          1
          (remaining.length + 1)
          (writeCfg inputEncoding
            outputEncoding function consumed
            ⟨bit :: remaining, hsuffix⟩
            written)
          (writeCfg inputEncoding
            outputEncoding function consumed
            ⟨remaining, htail⟩
            (bit :: written))
          (some
            (Turing.haltList
              (machine inputEncoding
                outputEncoding function)
              (remaining.reverse ++
                (bit :: written))))
          firstStep
          (induction (bit :: written) htail)
      convert complete using 1 <;>
        simp [List.reverse_cons,
          List.append_assoc]

/-- Complete finite lookup on a canonical input, with exact input-plus-output
linear time. -/
def finite_evalsInTime
    (inputEncoding : BitEncoding Input)
    (outputEncoding : BitEncoding Output)
    (function : Input → Output)
    (input : Input) :
    StateTransition.EvalsToInTime
      (machine inputEncoding
        outputEncoding function).step
      (Turing.initList
        (machine inputEncoding
          outputEncoding function)
        (inputEncoding.encode input))
      (some
        (Turing.haltList
          (machine inputEncoding
            outputEncoding function)
          (outputEncoding.encode
            (function input))))
      (inputEncoding.size input +
        outputEncoding.size (function input) + 2) := by
  rw [initList_eq_scanCfg]
  have scanRun :=
    scan_evalsInTime
      inputEncoding outputEncoding function input
      (emptyInputPrefix inputEncoding)
      (inputEncoding.encode input)
      (by simp [emptyInputPrefix])
  have writeRun :=
    write_evalsInTime
      inputEncoding outputEncoding function
      (canonicalInputPrefix inputEncoding input)
      (outputEncoding.encode
        (function input)).reverse
      []
      (initialOutputSuffix
        outputEncoding function input).property
  have complete :=
    StateTransition.EvalsToInTime.trans
      (machine inputEncoding
        outputEncoding function).step
      (inputEncoding.size input + 1)
      ((outputEncoding.encode
        (function input)).reverse.length + 1)
      (scanCfg inputEncoding outputEncoding
        function
        (emptyInputPrefix inputEncoding)
        (inputEncoding.encode input))
      (writeCfg inputEncoding outputEncoding
        function
        (canonicalInputPrefix
          inputEncoding input)
        (initialOutputSuffix
          outputEncoding function input)
        [])
      (some
        (Turing.haltList
          (machine inputEncoding
            outputEncoding function)
          (outputEncoding.encode
            (function input))))
      (by simpa [BitEncoding.size] using scanRun)
      (by
        simpa [initialOutputSuffix] using
          writeRun)
  convert complete using 1
  all_goals simp [BitEncoding.size]
  omega

/-! ## Uniform finite-domain bounds -/

/-- Sum of all output lengths, used as a simple constant bound for a fixed
finite input domain. -/
def outputLengthBound
    (outputEncoding : BitEncoding Output)
    (function : Input → Output) : ℕ :=
  ∑ input : Input,
    outputEncoding.size (function input)

/-- Every output length is bounded by the finite table's aggregate length. -/
theorem output_size_le_outputLengthBound
    (outputEncoding : BitEncoding Output)
    (function : Input → Output)
    (input : Input) :
    outputEncoding.size (function input) ≤
      outputLengthBound outputEncoding function := by
  unfold outputLengthBound
  exact
    Finset.single_le_sum
      (f := fun current : Input =>
        outputEncoding.size (function current))
      (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ input)

/-- Every function on a fixed finite input domain has polynomial output
size under arbitrary explicit project encodings. -/
theorem finiteDomain_polynomialOutputSize
    (inputEncoding : BitEncoding Input)
    (outputEncoding : BitEncoding Output)
    (function : Input → Output) :
    PolynomialOutputSize
      inputEncoding outputEncoding function := by
  refine
    ⟨outputLengthBound outputEncoding function,
      0, ?_⟩
  intro input
  simpa using
    output_size_le_outputLengthBound
      outputEncoding function input

/-- Explicit finite lookup witness with time polynomial
`X + (outputLengthBound + 2)`. -/
def finiteDomainPolytimeWitness
    (inputEncoding : BitEncoding Input)
    (outputEncoding : BitEncoding Output)
    (function : Input → Output) :
    Turing.TM2ComputableInPolyTime
      inputEncoding.encode
      outputEncoding.encode
      function where
  tm := machine inputEncoding
    outputEncoding function
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time :=
    Polynomial.X +
      Polynomial.C
        (outputLengthBound
          outputEncoding function + 2)
  outputsFun input := by
    unfold Turing.TM2OutputsInTime
    have houtput :=
      output_size_le_outputLengthBound
        outputEncoding function input
    have run :=
      EvalsToInTime.mono
        (secondBound :=
          Polynomial.eval
            (inputEncoding.encode input).length
            (Polynomial.X +
              Polynomial.C
                (outputLengthBound
                  outputEncoding function + 2)))
        (finite_evalsInTime
          inputEncoding outputEncoding
          function input)
        (by
          simp only [Polynomial.eval_add,
            Polynomial.eval_X,
            Polynomial.eval_C]
          change
            inputEncoding.size input +
                outputEncoding.size
                  (function input) + 2 ≤
              inputEncoding.size input +
                (outputLengthBound
                  outputEncoding function + 2)
          omega)
    convert run using 1 <;> simp

/-- Every function on a fixed finite input domain reaches Undec.Core.Holant's standard
polynomial-time endpoint. -/
theorem finiteDomain_polytime
    (inputEncoding : BitEncoding Input)
    (outputEncoding : BitEncoding Output)
    (function : Input → Output) :
    PolytimeComputable
      inputEncoding outputEncoding function :=
  ⟨finiteDomainPolytimeWitness
    inputEncoding outputEncoding function⟩

end

end Undec.Core.Holant.Complexity.TM2FiniteDomain
