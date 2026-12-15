module

public import Undec.Core.Holant.Bridge.ChallengeRationalPairMachine
public import Undec.Core.Holant.Bridge.ChallengeRationalPairDecodeMachine
public import Undec.Core.Holant.Complexity.Structured.ProductRouting
public import Mathlib.Tactic

/-!
# Rational translation at the statement boundary

The pair parser turns the bracketed rational numerator/denominator words
into a Boolean product whose integer component uses signed magnitude. The
proved integer circuit converts that component to the canonical `negSucc`
code. The resulting product bits are exactly `ratBitEncoding`.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured

/-- The pair parser's output length is at most twice its bracketed input
length. -/
theorem rationalPairParser_outputBound
    (pair : ℤ × ℕ) :
    ((prodBitEncoding signedMagnitudeBitEncoding natBitEncoding).encode pair).length ≤
      (Polynomial.C 2 * Polynomial.X).eval
        (encodePair encodeInt encodeNat pair).length := by
  rcases pair with ⟨numerator, denominator⟩
  rw [encodePair_length]
  change
    (prodBitEncoding signedMagnitudeBitEncoding
      natBitEncoding).size (numerator, denominator) ≤ _
  rw [prodBitEncoding_size]
  have hnum := signedMagnitudeWord_length numerator
  have hden :=
    encodeNat_length_eq_natBitEncoding_size denominator
  simp only [Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]
  change
    2 * (signedMagnitudeWord numerator).length + 1 +
      natBitEncoding.size denominator ≤
        2 *
          (3 + (encodeInt numerator).length +
            (encodeNat denominator).length)
  omega

/-- Every bracketed integer/natural pair is translated to the canonical
Boolean integer/natural product by a standard polynomial-time TM2. -/
theorem statementRationalPairToCanonicalPolytime :
    Nonempty
      (Turing.TM2ComputableInPolyTime
        (encodePair encodeInt encodeNat)
        (prodBitEncoding intBitEncoding natBitEncoding).encode
        (id : ℤ × ℕ → ℤ × ℕ)) := by
  let numeratorProgram :=
    signedMagnitudeToCanonicalProgram.mapFirst natBitEncoding
  have h :=
    tm2Polytime_comp_of_output_length
      ⟨RationalPairMachine.pairPolytimeWitness⟩
      numeratorProgram.polytime
      (Polynomial.C 2 * Polynomial.X)
      rationalPairParser_outputBound
  have hrun :
      numeratorProgram.run =
        (id : ℤ × ℕ → ℤ × ℕ) := by
    funext pair
    rcases pair with ⟨numerator, denominator⟩
    simp [numeratorProgram,
      signedMagnitudeToCanonicalProgram]
  change Nonempty
    (Turing.TM2ComputableInPolyTime
      (encodePair encodeInt encodeNat)
      (prodBitEncoding intBitEncoding natBitEncoding).encode
      (fun pair : ℤ × ℕ => pair))
  simpa only [Function.comp_def, id_eq, hrun] using h

/-- A rational in the statement's alphabet representation can be written
in the integrated canonical rational bit code in polynomial time. -/
theorem statementRationalToCanonicalPolytime :
    Nonempty
      (Turing.TM2ComputableInPolyTime
        encodeRat ratBitEncoding.encode
        (id : ℚ → ℚ)) := by
  obtain ⟨witness⟩ :=
    statementRationalPairToCanonicalPolytime
  refine ⟨{
    tm := witness.tm
    inputAlphabet := witness.inputAlphabet
    outputAlphabet := witness.outputAlphabet
    time := witness.time
    outputsFun := ?_
  }⟩
  intro value
  simpa only [encodeRat, ratBitEncoding,
    id_eq] using
      witness.outputsFun (value.num, value.den)

/-- Every canonical Boolean integer/natural product can be translated
back to the statement's bracketed pair in polynomial time. -/
theorem canonicalRationalPairToStatementPolytime :
    Nonempty
      (Turing.TM2ComputableInPolyTime
        (prodBitEncoding intBitEncoding natBitEncoding).encode
        (encodePair encodeInt encodeNat)
        (id : ℤ × ℕ → ℤ × ℕ)) := by
  let numeratorProgram :=
    canonicalToSignedMagnitudeProgram.mapFirst natBitEncoding
  obtain ⟨bound, hbound⟩ :=
    numeratorProgram.outputSize.exists_polynomial_majorant
  have h :=
    tm2Polytime_comp_of_output_length
      numeratorProgram.polytime
      ⟨RationalPairDecodeMachine.pairPolytimeWitness⟩
      bound hbound
  have hrun :
      numeratorProgram.run =
        (id : ℤ × ℕ → ℤ × ℕ) := by
    funext pair
    rcases pair with ⟨numerator, denominator⟩
    simp [numeratorProgram,
      canonicalToSignedMagnitudeProgram]
  change Nonempty
    (Turing.TM2ComputableInPolyTime
      (prodBitEncoding intBitEncoding natBitEncoding).encode
      (encodePair encodeInt encodeNat)
      (fun pair : ℤ × ℕ => pair))
  simpa only [Function.comp_def, id_eq, hrun] using h

/-- The canonical rational bit code can be written in the statement's
alphabet rational word in polynomial time. -/
theorem canonicalRationalToStatementPolytime :
    Nonempty
      (Turing.TM2ComputableInPolyTime
        ratBitEncoding.encode encodeRat
        (id : ℚ → ℚ)) := by
  obtain ⟨witness⟩ :=
    canonicalRationalPairToStatementPolytime
  refine ⟨{
    tm := witness.tm
    inputAlphabet := witness.inputAlphabet
    outputAlphabet := witness.outputAlphabet
    time := witness.time
    outputsFun := ?_
  }⟩
  intro value
  simpa only [encodeRat, ratBitEncoding,
    id_eq] using
      witness.outputsFun (value.num, value.den)

end Undec.Core.Holant.Bridge
