module

public import Undec.Core.Holant.Complexity.Structured.FramedListAppend
public import Undec.Core.Holant.Complexity.Structured.NaturalDivision
public import Undec.Core.Holant.Complexity.Structured.NaturalGcdSemantics
public import Undec.Core.Holant.Complexity.Structured.ThreadedListFold
public import Mathlib.Tactic

/-!
# Standard-machine binary natural gcd

The Euclidean client uses the proved quotient-remainder machine. The fold
budget is two copies of the canonical bit list of the input sum plus one
extra entry, matching the bounded Euclidean semantics theorem. All state
components remain bounded by the initial maximum.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.Structured

open Undec.Core.Holant.Complexity.TM2ThreadedListFold

local notation "gcdStateEncoding" =>
  prodBitEncoding natBitEncoding natBitEncoding

local notation "gcdStepInputEncoding" =>
  prodBitEncoding gcdStateEncoding boolBitEncoding

/-- The list entry is a clock tick; the Euclidean state is the semantic
content of one iteration. -/
def threadedGcdStep
    (input : (ℕ × ℕ) × Bool) : ℕ × ℕ :=
  gcdStep input.1

/-- The Euclidean client is built from quotient-remainder, zero comparison,
product routing and opaque Boolean selection. -/
noncomputable def threadedGcdStepProgram :
    Program ((ℕ × ℕ) × Bool) (ℕ × ℕ)
      gcdStepInputEncoding gcdStateEncoding := by
  let state := projectFirst gcdStateEncoding boolBitEncoding
  let first :=
    (projectFirst natBitEncoding natBitEncoding).comp state
  let second :=
    (projectSecond natBitEncoding natBitEncoding).comp state
  let zero :=
    constant gcdStepInputEncoding natBitEncoding 0
  let secondIsZero :=
    equal.comp (second.fanout zero)
  let remainder :=
    (projectSecond natBitEncoding natBitEncoding).comp
      (naturalDivMod.comp state)
  let next := second.fanout remainder
  exact
    ((selectByBool gcdStateEncoding).comp
      (secondIsZero.fanout
        (state.fanout next))).transport
          threadedGcdStep
          (by
            rintro ⟨⟨a, b⟩, tick⟩
            by_cases hzero : b = 0
            · simp [threadedGcdStep,
                gcdStep, hzero,
                state, second, zero,
                secondIsZero, remainder, next]
            · simp [threadedGcdStep,
                gcdStep, hzero,
                state, second, zero,
                secondIsZero, remainder, next])

@[simp] theorem threadedGcdStepProgram_run
    (input : (ℕ × ℕ) × Bool) :
    threadedGcdStepProgram.run input =
      threadedGcdStep input :=
  rfl

/-- One Euclidean step cannot exceed the old maximum in either component. -/
theorem gcdStep_components_le
    (first second : ℕ) :
    (gcdStep (first, second)).1 ≤ max first second ∧
      (gcdStep (first, second)).2 ≤ max first second := by
  by_cases hzero : second = 0
  · subst second
    simp
  · rw [gcdStep_nonzero first second hzero]
    constructor
    · exact le_max_right _ _
    · exact (Nat.mod_le first second).trans
        (le_max_left _ _)

/-- Every prefix state is componentwise bounded by the initial maximum. -/
theorem gcdFold_components_le
    (bits : List Bool) (first second : ℕ) :
    let result :=
      bits.foldl
        (fun state _ => gcdStep state)
        (first, second)
    result.1 ≤ max first second ∧
      result.2 ≤ max first second := by
  induction bits generalizing first second with
  | nil =>
      simp
  | cons bit bits ih =>
      let next := gcdStep (first, second)
      have hstep := gcdStep_components_le first second
      have htail := ih next.1 next.2
      have hmax :
          max next.1 next.2 ≤
            max first second :=
        max_le hstep.1 hstep.2
      simpa only [List.foldl_cons] using
        And.intro
          (htail.1.trans hmax)
          (htail.2.trans hmax)

/-- The threaded gcd fold has a uniform size bound at every prefix. -/
theorem threadedGcdStep_prefixBound :
    IntermediateStateSizeBound
      gcdStateEncoding boolBitEncoding
      threadedGcdStep
      (monomialMajorant 8 1) := by
  intro initial entries consumed remaining hsplit
  rcases initial with ⟨first, second⟩
  have hcomponents :=
    gcdFold_components_le consumed first second
  have hfirst :
      natBitEncoding.size
          (stateAfter threadedGcdStep
            (first, second) consumed).1 ≤
        natBitEncoding.size (max first second) :=
    natBitEncoding_size_mono hcomponents.1
  have hsecond :
      natBitEncoding.size
          (stateAfter threadedGcdStep
            (first, second) consumed).2 ≤
        natBitEncoding.size (max first second) :=
    natBitEncoding_size_mono hcomponents.2
  have hmax :
      natBitEncoding.size (max first second) ≤
        natBitEncoding.size first +
          natBitEncoding.size second := by
    rcases le_total first second with h | h
    · rw [max_eq_right h]
      omega
    · rw [max_eq_left h]
      omega
  simp only [monomialMajorant_eval, pow_one, inputEncoding, prodBitEncoding_size]
  omega

/-- Two copies of the canonical bit word of the input sum, followed by
one final tick, provide the proven Euclidean step budget. -/
noncomputable def gcdBudgetProgram :
    Program (ℕ × ℕ) (List Bool)
      gcdStateEncoding (listBitEncoding boolBitEncoding) := by
  let bits := naturalBitsProgram.comp add
  let twice :=
    (appendFramedList boolBitEncoding).comp
      (bits.fanout bits)
  let finalTick :=
    constant gcdStateEncoding
      (listBitEncoding boolBitEncoding) [false]
  exact
    ((appendFramedList boolBitEncoding).comp
      (twice.fanout finalTick)).transport
        (fun input =>
          let word := natBitEncoding.encode
            (input.1 + input.2)
          word ++ word ++ [false])
        (by rintro ⟨first, second⟩; rfl)

@[simp] theorem gcdBudgetProgram_run
    (first second : ℕ) :
    gcdBudgetProgram.run (first, second) =
      let word := natBitEncoding.encode
        (first + second)
      word ++ word ++ [false] :=
  rfl

/-- The clock list has exactly the number of steps required by the
bounded Euclidean theorem. -/
theorem gcdBudgetProgram_length
    (first second : ℕ) :
    (gcdBudgetProgram.run
      (first, second)).length =
      2 * Nat.size (first + second) + 1 := by
  have hword :
      (natBitEncoding.encode
        (first + second)).length =
          Nat.size (first + second) :=
    natBitEncoding_size_eq_natSize _
  simp only [gcdBudgetProgram_run,
    List.length_append, List.length_cons,
    List.length_nil]
  omega

/-- Supply the original pair and its self-delimiting Euclidean clock. -/
noncomputable def naturalGcdInputProgram :
    Program (ℕ × ℕ)
      ((ℕ × ℕ) × List Bool)
      gcdStateEncoding
      (inputEncoding gcdStateEncoding boolBitEncoding) :=
  (Program.identity gcdStateEncoding).fanout
    gcdBudgetProgram

@[simp] theorem naturalGcdInputProgram_run
    (first second : ℕ) :
    naturalGcdInputProgram.run (first, second) =
      ((first, second),
        gcdBudgetProgram.run (first, second)) :=
  rfl

/-- The standard framed-list machine that applies each Euclidean tick. -/
noncomputable def naturalGcdFoldProgram :
    Program ((ℕ × ℕ) × List Bool) (ℕ × ℕ)
      (inputEncoding gcdStateEncoding boolBitEncoding)
      gcdStateEncoding :=
  threadedListFold
    gcdStateEncoding boolBitEncoding
    threadedGcdStepProgram 8 1
    threadedGcdStep_prefixBound

@[simp] theorem naturalGcdFoldProgram_run
    (input : (ℕ × ℕ) × List Bool) :
    naturalGcdFoldProgram.run input =
      foldWords threadedGcdStep input :=
  rfl

/-- A fixed-list Euclidean fold is the corresponding function iterate. -/
theorem threadedGcdStep_fold_eq_iterate
    (bits : List Bool) (state : ℕ × ℕ) :
    foldWords threadedGcdStep (state, bits) =
      (gcdStep^[bits.length]) state := by
  induction bits generalizing state with
  | nil => rfl
  | cons bit bits ih =>
      simpa [foldWords, threadedGcdStep,
        Function.iterate_succ_apply] using
        ih (gcdStep state)

/-- The complete binary gcd program computes `Nat.gcd` on every input
pair with a polynomial-time standard TM2. -/
noncomputable def naturalGcd :
    Program (ℕ × ℕ) ℕ
      gcdStateEncoding natBitEncoding :=
  ((projectFirst natBitEncoding natBitEncoding).comp
    (naturalGcdFoldProgram.comp
      naturalGcdInputProgram)).transport
        (fun input => Nat.gcd input.1 input.2)
        (by
          rintro ⟨first, second⟩
          simp only [Program.comp_run,
            naturalGcdFoldProgram_run,
            naturalGcdInputProgram_run,
            projectFirst_run]
          rw [threadedGcdStep_fold_eq_iterate,
            gcdBudgetProgram_length,
            gcdStep_bounded_correct])

@[simp] theorem naturalGcd_run
    (first second : ℕ) :
    naturalGcd.run (first, second) =
      Nat.gcd first second :=
  rfl

end Undec.Core.Holant.Complexity.Structured
