module

public import Undec.Core.Holant.Problem.CountingSignedTriplePositiveWordProgram
public import Undec.Core.Holant.Problem.CountingSignedTripleOneInThreeExtension
public import Undec.Core.Holant.Problem.CountingOneInThreePublicEncoding
public import Undec.Core.Holant.Problem.CountingVerifierCanonicalExactThreeCNFReduction
public import Undec.Core.Holant.Reduction.ExactProgram
public import Undec.Core.Holant.Complexity.EncodingTransport

/-!
# A proved positive one-in-three counting source

The checked signed-to-positive compiler is parsimonious and has an
exact standard-TM2 public-word writer. Transporting its structured
numeric writer to the two official formula encodings yields a
parsimonious reduction from the already proved exact-three-CNF anchor.
This establishes positive one-in-three counting hardness before the
separate planar three-colouring construction.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.PositiveOneInThreeHardness

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Bridge
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Reduction.Exact

private theorem rawClause_injective (n : ℕ) :
    Function.Injective
      (OneInThreeWordProgram.rawClause (n := n)) := by
  rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
  change (a.val, b.val, c.val) =
    (a'.val, b'.val, c'.val) at h
  obtain ⟨ha, hbc⟩ := Prod.mk.inj h
  obtain ⟨hb, hc⟩ := Prod.mk.inj hbc
  exact Prod.ext (Fin.ext ha)
    (Prod.ext (Fin.ext hb) (Fin.ext hc))

/-- The official unary width and the three ordered finite indices in
each clause determine the entire positive formula. -/
theorem encode_injective :
    Function.Injective PositiveOneInThreeCNF.encode := by
  rintro ⟨firstCount, firstClauses⟩
    ⟨secondCount, secondClauses⟩ h
  have hword (n : ℕ) (clauses :
      List (Fin n × Fin n × Fin n)) :
      OneInThreePublicEncoding.fieldsWord
        (n, clauses.map OneInThreeWordProgram.rawClause) =
      (PositiveOneInThreeCNF.mk n clauses).encode := by
    change OneInThreeWordProgram.word.run
      (n, clauses.map OneInThreeWordProgram.rawClause) = _
    exact OneInThreeWordProgram.word_typed
      (PositiveOneInThreeCNF.mk n clauses)
  have hfields :
      OneInThreePublicEncoding.fieldsWord
        (firstCount, firstClauses.map
          OneInThreeWordProgram.rawClause) =
      OneInThreePublicEncoding.fieldsWord
        (secondCount, secondClauses.map
          OneInThreeWordProgram.rawClause) := by
    rw [hword, hword]
    exact h
  have hpair := OneInThreePublicEncoding.fieldsWord_injective
    hfields
  obtain ⟨hcount, hclauses⟩ := Prod.mk.inj hpair
  cases hcount
  have hrows : firstClauses = secondClauses :=
    (List.map_injective_iff.mpr
      (rawClause_injective firstCount)) hclauses
  cases hrows
  rfl

/-- The target uses precisely its public three-bit statement word. -/
noncomputable def targetEncoding : BitEncoding PositiveOneInThreeCNF :=
  bitizedEncoding PositiveOneInThreeCNF.encode encode_injective

/-- A structured standard-TM2 program for the exact official
signed-to-positive formula transformation. -/
noncomputable def exactWidthProgram :
    Program ThreeCNF.ExactThreeCNF PositiveOneInThreeCNF
      VerifierCanonicalExactThreeCNFReduction.targetEncoding
      targetEncoding := by
  let rawFields (formula : ThreeCNF.ExactThreeCNF) :
      ℕ × List (List (ℕ × Bool)) :=
    (formula.formula.varCount,
      formula.formula.clauses.map (List.map ThreeCNF.rawLiteral))
  let raw := SignedTriplePositiveWordProgram.word
  let output := fun formula : ThreeCNF.ExactThreeCNF =>
    formula.signedTripleView.positiveFormula
  have hinput (formula : ThreeCNF.ExactThreeCNF) :
      ThreeCNF.bitizedRawFormulaFieldsEncoding.encode
        (rawFields formula) =
      VerifierCanonicalExactThreeCNFReduction.targetEncoding.encode
        formula := by
    simpa [rawFields, ThreeCNF.bitizedRawFormulaFieldsEncoding,
      bitizedEncoding_encode,
      VerifierCanonicalExactThreeCNFReduction.targetEncoding] using
      congrArg encodeAlphabetWord
        (SignedTriplePositiveWordProgram.source_word_typed formula)
  have houtput (formula : ThreeCNF.ExactThreeCNF) :
      alphabetWordBitEncoding.encode
        (raw.run (rawFields formula)) =
      targetEncoding.encode (output formula) := by
    simpa [raw, rawFields, output, targetEncoding,
      bitizedEncoding_encode, alphabetWordBitEncoding] using
      congrArg encodeAlphabetWord
        (SignedTriplePositiveWordProgram.word_typed formula)
  exact {
    run := output
    outputSize := PolynomialOutputSize.transport_encoding
      rawFields output hinput houtput raw.outputSize
    polytime := PolytimeComputable.transport_encoding
      rawFields output hinput houtput raw.polytime }

/-- Exact-width signed clauses reduce parsimoniously to positive
one-in-three clauses on their complete numbered variable sets. -/
noncomputable def exactWidthReduction :
    ProgramParsimonious
      VerifierCanonicalExactThreeCNFReduction.targetEncoding
      targetEncoding
      ThreeCNF.ExactThreeCNF.count
      PositiveOneInThreeCNF.count where
  transformProgram := exactWidthProgram
  correct formula := formula.positiveOneInThree_count

/-- A named #P-hard starting source for subsequent planarization.
This proposition quantifies over the statement's entire encoded
counting-verifier class. -/
def PositiveOneInThreeSharpPComplete : Prop :=
  ∀ problem : CountingProblem,
    Nonempty (ProgramParsimonious
      bitstringEncoding targetEncoding problem.count
      PositiveOneInThreeCNF.count)

theorem positiveOneInThreeSharpPComplete :
    PositiveOneInThreeSharpPComplete := by
  intro problem
  obtain ⟨sourceReduction⟩ :=
    VerifierCanonicalExactThreeCNFReduction.exactThreeCNFSharpPComplete
      problem
  exact ⟨exactWidthReduction.comp sourceReduction⟩

end Undec.Core.Holant.Problem.PositiveOneInThreeHardness
