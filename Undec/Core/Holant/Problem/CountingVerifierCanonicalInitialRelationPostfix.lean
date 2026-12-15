module

public import Undec.Core.Holant.Problem.CountingVerifierCanonicalInitialRowShift
public import Undec.Core.Holant.Problem.CountingBooleanPostfixConditionalEquality
public import Undec.Core.Holant.Complexity.Structured.FramedListZipDefault

/-!
# Direct physical postfix printer for the canonical initial relation

The expected initial-bit streams and the shifted row-input streams
have the same explicit canonical bit order. A physical indexed zip
pairs them, a physical equality constructor prints each comparison,
and the existing physical big-conjunction assembler closes the row
relation. The theorem states exact typed expression syntax and TM2
output, with no old width-dependent bit enumeration in the printer.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.VerifierCanonicalInitialRelationPostfix

open scoped Classical
open Undec.Core.Holant.Statement
open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Problem.TM2FiniteBitCoding
open Undec.Core.Holant.Problem.TM2CanonicalBitIndex
open Undec.Core.Holant.Problem.BooleanExpression
open Undec.Core.Holant.Problem.VerifierCanonicalInitialBitStreams

local notation "N" => natBitEncoding
local notation "T" => prodBitEncoding N N
local notation "L" => listBitEncoding T
local notation "R" => listBitEncoding L
local notation "B" => bitstringEncoding

/-- The initial witness formula's input numbers are unchanged when
included as the left block of witness-plus-row inputs. -/
theorem postfixTokens_castAdd
    {witnessLength rowBits : ℕ}
    (expr : BooleanExpression witnessLength) :
    (expr.reindex (Fin.castAdd rowBits)).postfixTokens =
      expr.postfixTokens := by
  induction expr with
  | falseExpr | trueExpr | input _ => rfl
  | neg child ih =>
      simp [BooleanExpression.reindex,
        BooleanExpression.postfixTokens, ih]
  | conj first second ihFirst ihSecond =>
      simp [BooleanExpression.reindex,
        BooleanExpression.postfixTokens,
        ihFirst, ihSecond]

/-- One canonical initial-row equality term. -/
noncomputable def bitTerm
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (source : List Bool)
    (bit : BitIndex problem.verifierMachine.tm
      (problem.verifierStackPolynomial.eval source.length)) :
    BooleanExpression
      (problem.witnessLength.eval source.length +
        palette.dimension
          (problem.verifierStackPolynomial.eval source.length)) :=
  BooleanExpression.equal
    ((TM2InitialRowFormula.initialBitFormula
      problem.verifierMachine.tm
      problem.verifierMachine.inputAlphabet.invFun
      source
      (problem.witnessLength.eval source.length)
      (problem.verifierStackPolynomial.eval source.length)
      bit).reindex
        (Fin.castAdd
          (palette.dimension
            (problem.verifierStackPolynomial.eval source.length))))
    (.input (Fin.natAdd
      (problem.witnessLength.eval source.length)
      (palette.wire
        (problem.verifierStackPolynomial.eval source.length)
        bit)))

/-- Direct canonical initial-row formula over witness and row wires. -/
noncomputable def formula
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (source : List Bool) :
    BooleanExpression
      (problem.witnessLength.eval source.length +
        palette.dimension
          (problem.verifierStackPolynomial.eval source.length)) :=
  BooleanExpression.bigAnd
    ((bitList problem.verifierMachine.tm palette
      (problem.verifierStackPolynomial.eval source.length)).map
        (bitTerm problem palette source))

/-- The two physical lists have the same source-paid canonical
dimension, so the zip default is never consulted. -/
theorem streamLengths
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (source : List Bool) :
    ((VerifierCanonicalInitialBitStreams.program
      problem palette).run source).length =
      ((VerifierCanonicalInitialRowShift.program
        problem palette).run source).length := by
  rw [VerifierCanonicalInitialBitStreams.program_initialBitFormulas,
    VerifierCanonicalInitialRowShift.program_bitList]
  simp

/-- Physical source-to-token machine for the entire initial row
relation. -/
noncomputable def program
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm) :
    Program (List Bool) (List (ℕ × ℕ)) B L := by
  let expected : Program _ _ B R :=
    VerifierCanonicalInitialBitStreams.program problem palette
  let actual : Program _ _ B R :=
    VerifierCanonicalInitialRowShift.program problem palette
  let paired : Program _ _ B (listBitEncoding
      (prodBitEncoding L L)) :=
    (zipFramedListsWithDefault L L []).comp
      (expected.fanout actual)
  let terms : Program _ _ B R :=
    (mapFramedList PostfixConditionalEquality.equality).comp
      paired
  exact PostfixConjunction.program.comp terms

/-- Exact postfix output of the direct canonical initial-row formula. -/
theorem program_formula
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (source : List Bool) :
    (program problem palette).run source =
      (formula problem palette source).postfixTokens := by
  let bits := bitList problem.verifierMachine.tm palette
    (problem.verifierStackPolynomial.eval source.length)
  have hlength := streamLengths problem palette source
  have hzip := zipFramedListsWithDefault_eq_zip_of_length_eq
    L L ([] : List (ℕ × ℕ))
    ((VerifierCanonicalInitialBitStreams.program
      problem palette).run source)
    ((VerifierCanonicalInitialRowShift.program
      problem palette).run source) hlength
  change PostfixConjunction.program.run
      ((mapFramedList PostfixConditionalEquality.equality).run
        ((zipFramedListsWithDefault L L []).run
          ((VerifierCanonicalInitialBitStreams.program
            problem palette).run source,
           (VerifierCanonicalInitialRowShift.program
            problem palette).run source))) = _
  rw [hzip,
    VerifierCanonicalInitialBitStreams.program_initialBitFormulas,
    VerifierCanonicalInitialRowShift.program_bitList]
  simp only [mapFramedList_run]
  -- Both lists are maps of the same explicit bit order.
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
      [(2, problem.witnessLength.eval source.length +
        (palette.wire
          (problem.verifierStackPolynomial.eval source.length)
          bit).val)] =
      (BooleanExpression.input
        (Fin.natAdd
          (problem.witnessLength.eval source.length)
          (palette.wire
            (problem.verifierStackPolynomial.eval source.length)
            bit)) : BooleanExpression
          (problem.witnessLength.eval source.length +
            palette.dimension
              (problem.verifierStackPolynomial.eval
                source.length))).postfixTokens := rfl
  rw [hinput]
  rw [← postfixTokens_castAdd
    (rowBits := palette.dimension
      (problem.verifierStackPolynomial.eval source.length))
    (TM2InitialRowFormula.initialBitFormula
      problem.verifierMachine.tm
      problem.verifierMachine.inputAlphabet.invFun
      source
      (problem.witnessLength.eval source.length)
      (problem.verifierStackPolynomial.eval source.length)
      bit)]
  rw [PostfixConditionalEquality.equality_tokens]
  unfold bitTerm
  rfl

end Undec.Core.Holant.Problem.VerifierCanonicalInitialRelationPostfix
