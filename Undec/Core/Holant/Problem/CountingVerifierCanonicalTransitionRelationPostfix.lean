module

public import Undec.Core.Holant.Problem.CountingVerifierCanonicalNextRowShift
public import Undec.Core.Holant.Problem.CountingBooleanPostfixConditionalEquality
public import Undec.Core.Holant.Complexity.Structured.FramedListZipDefault

/-!
# Direct physical canonical local transition relation printer

The complete predicted-next-bit streams and the second-row input
streams have the same explicit source-paid bit order. A physical zip
pairs them, the equality constructor prints each comparison, and the
physical big-conjunction assembler closes the local relation. The
result is exactly the typed canonical transition formula, whose
arbitrary-raw-row semantics already matches the older verifier.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.VerifierCanonicalTransitionRelationPostfix

open scoped Classical
open Undec.Core.Holant.Statement
open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Problem.TM2CanonicalBitIndex
open Undec.Core.Holant.Problem.BooleanExpression
open Undec.Core.Holant.Problem.VerifierCanonicalInitialBitStreams
open Undec.Core.Holant.Problem.VerifierCanonicalTransitionSemantics

local notation "N" => natBitEncoding
local notation "T" => prodBitEncoding N N
local notation "L" => listBitEncoding T
local notation "R" => listBitEncoding L
local notation "B" => bitstringEncoding

/-- Both physical stream lists have exactly one entry per canonical
row bit; the zip default is therefore never observed. -/
theorem streamLengths
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (source : List Bool) :
    ((VerifierCanonicalStepBitStreams.program
      problem palette).run source).length =
      ((VerifierCanonicalNextRowShift.program
        problem palette).run source).length := by
  rw [VerifierCanonicalStepBitStreams.program_stepBitFormulas,
    VerifierCanonicalNextRowShift.program_bitList]
  simp

/-- Actual source-to-postfix machine for one local canonical tableau
transition. -/
noncomputable def program
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm) :
    Program (List Bool) (List (ℕ × ℕ)) B L := by
  let predicted : Program _ _ B R :=
    VerifierCanonicalStepBitStreams.program problem palette
  let actual : Program _ _ B R :=
    VerifierCanonicalNextRowShift.program problem palette
  let paired : Program _ _ B (listBitEncoding
      (prodBitEncoding L L)) :=
    (zipFramedListsWithDefault L L []).comp
      (predicted.fanout actual)
  let terms : Program _ _ B R :=
    (mapFramedList PostfixConditionalEquality.equality).comp
      paired
  exact PostfixConjunction.program.comp terms

/-- Exact typed postfix output of the canonical local transition
formula on the public source word. -/
theorem program_formula
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (source : List Bool) :
    (program problem palette).run source =
      (formula problem.verifierMachine.tm palette
        (problem.verifierStackPolynomial.eval source.length)).postfixTokens := by
  have hlength := streamLengths problem palette source
  have hzip := zipFramedListsWithDefault_eq_zip_of_length_eq
    L L ([] : List (ℕ × ℕ))
    ((VerifierCanonicalStepBitStreams.program
      problem palette).run source)
    ((VerifierCanonicalNextRowShift.program
      problem palette).run source) hlength
  change PostfixConjunction.program.run
      ((mapFramedList PostfixConditionalEquality.equality).run
        ((zipFramedListsWithDefault L L []).run
          ((VerifierCanonicalStepBitStreams.program
            problem palette).run source,
           (VerifierCanonicalNextRowShift.program
            problem palette).run source))) = _
  rw [hzip,
    VerifierCanonicalStepBitStreams.program_stepBitFormulas,
    VerifierCanonicalNextRowShift.program_bitList]
  simp only [mapFramedList_run]
  have zipMapSelf
      {α β γ : Type} (values : List α)
      (first : α → β) (second : α → γ) :
      (values.map first).zip (values.map second) =
        values.map (fun value =>
          (first value, second value)) := by
    induction values with
    | nil => rfl
    | cons value values ih => simp [ih]
  rw [zipMapSelf]
  rw [PostfixConjunction.program_run]
  unfold formula
  rw [PostfixConjunction.postfixTokens_bigAnd]
  congr 1
  rw [List.map_map, List.map_map]
  apply List.map_congr_left
  intro bit _
  simp only [Function.comp_apply]
  have hinput :
      [(2, palette.dimension
          (problem.verifierStackPolynomial.eval source.length) +
        (palette.wire
          (problem.verifierStackPolynomial.eval source.length)
          bit).val)] =
      (BooleanExpression.input
        (Fin.natAdd
          (palette.dimension
            (problem.verifierStackPolynomial.eval source.length))
          (palette.wire
            (problem.verifierStackPolynomial.eval source.length)
            bit)) : BooleanExpression
          (palette.dimension
            (problem.verifierStackPolynomial.eval source.length) +
           palette.dimension
            (problem.verifierStackPolynomial.eval source.length))).postfixTokens := rfl
  rw [hinput]
  rw [← VerifierCanonicalInitialRelationPostfix.postfixTokens_castAdd
    (rowBits := palette.dimension
      (problem.verifierStackPolynomial.eval source.length))
    (stepBit problem.verifierMachine.tm palette
      (problem.verifierStackPolynomial.eval source.length)
      bit)]
  rw [PostfixConditionalEquality.equality_tokens]
  unfold transitionBit
  rfl

/-- The source-and-time interface consumed by the physical whole
tableau packet host. The local relation itself is independent of
which time slice receives it. -/
noncomputable def sourceStepProgram
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm) :
    Program (List Bool × ℕ) (List (ℕ × ℕ))
      (prodBitEncoding B N) L :=
  (program problem palette).comp (projectFirst B N)

theorem sourceStepProgram_formula
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (source : List Bool) (step : ℕ) :
    (sourceStepProgram problem palette).run (source, step) =
      (formula problem.verifierMachine.tm palette
        (problem.verifierStackPolynomial.eval source.length)).postfixTokens := by
  exact program_formula problem palette source

end Undec.Core.Holant.Problem.VerifierCanonicalTransitionRelationPostfix
