module

public import Undec.Core.Holant.Complexity.Structured.GeometricPowerFromFrames
public import Undec.Core.Holant.Complexity.Structured.NaturalMultiplication
public import Mathlib.Tactic

/-!
# Powers of three paid by physical frames

The power `3^k` has output length proportional to `k`, so a binary
exponent alone cannot pay for its output. A framed list supplies one
physical marker per multiplication. An indexed call uses only the
first `min k length` markers, giving a total polynomial-time program.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.Structured

open Undec.Core.Holant.Complexity.TM2ThreadedListFold

def geometricTripleStep (input : ℕ × ℕ) : ℕ :=
  3 * input.1

noncomputable def geometricTripleStepProgram :
    Program (ℕ × ℕ) ℕ
      (prodBitEncoding natBitEncoding natBitEncoding)
      natBitEncoding := by
  let first := projectFirst natBitEncoding natBitEncoding
  exact (multiplication.comp
    ((constant _ natBitEncoding 3).fanout first)).transport
      geometricTripleStep
      (by intro input; simp [geometricTripleStep, first])

@[simp] theorem geometricTripleStepProgram_run (input : ℕ × ℕ) :
    geometricTripleStepProgram.run input = geometricTripleStep input := rfl

theorem geometricTripleStep_stateAfter
    (initial : ℕ) (entries : List ℕ) :
    stateAfter geometricTripleStep initial entries =
      initial * 3 ^ entries.length := by
  induction entries generalizing initial with
  | nil => simp [stateAfter]
  | cons entry entries ih =>
      simpa [stateAfter, geometricTripleStep, pow_succ,
        mul_assoc, mul_comm, mul_left_comm] using ih (3 * initial)

theorem geometricTripleStep_prefixBound :
    IntermediateStateSizeBound
      natBitEncoding natBitEncoding
      geometricTripleStep (monomialMajorant 4 1) := by
  intro initial entries consumed remaining hsplit
  have hprefix : consumed.length ≤ entries.length := by
    rw [hsplit]
    simp
  have hentries := entriesLength_le_inputSize
    natBitEncoding natBitEncoding initial entries
  have hmul := natBitEncoding_size_mul_le initial (3 ^ consumed.length)
  have hpow := natBitEncoding_size_pow_le 3 consumed.length
  have hthree : Nat.size 3 = 2 := by decide
  rw [hthree] at hpow
  simp only [inputEncoding, prodBitEncoding_size] at hentries
  simp only [geometricTripleStep_stateAfter,
    monomialMajorant_eval, pow_one,
    inputEncoding, prodBitEncoding_size] at ⊢
  omega

/-- Multiply by three once per physically supplied frame. -/
noncomputable def geometricTripleFoldProgram :
    Program (ℕ × List ℕ) ℕ
      (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))
      natBitEncoding :=
  threadedListFold natBitEncoding natBitEncoding
    geometricTripleStepProgram 4 1 geometricTripleStep_prefixBound

@[simp] theorem geometricTripleFoldProgram_run
    (initial : ℕ) (entries : List ℕ) :
    geometricTripleFoldProgram.run (initial, entries) =
      initial * 3 ^ entries.length := by
  change foldWords geometricTripleStep (initial, entries) = _
  rw [foldWords_eq_stateAfter, geometricTripleStep_stateAfter]

/-- Exact `3^n` from an actual list of `n` frames. -/
noncomputable def geometricTriplePowerFromFramedLength :
    Program (List ℕ) ℕ
      (listBitEncoding natBitEncoding) natBitEncoding := by
  let E := listBitEncoding natBitEncoding
  let one := constant E natBitEncoding 1
  exact geometricTripleFoldProgram.comp
    (one.fanout (Program.identity E))

@[simp] theorem geometricTriplePowerFromFramedLength_run
    (entries : List ℕ) :
    geometricTriplePowerFromFramedLength.run entries =
      3 ^ entries.length := by
  simp [geometricTriplePowerFromFramedLength]

/-- Total bounded-index power of three, with every output bit paid
for by a supplied marker frame. -/
noncomputable def geometricTriplePowerAtFramedIndex :
    Program (List ℕ × ℕ) ℕ
      (prodBitEncoding (listBitEncoding natBitEncoding) natBitEncoding)
      natBitEncoding :=
  geometricTriplePowerFromFramedLength.comp
    ((takeFramedList natBitEncoding).comp
      (swapProduct (listBitEncoding natBitEncoding) natBitEncoding))

@[simp] theorem geometricTriplePowerAtFramedIndex_run
    (entries : List ℕ) (index : ℕ) :
    geometricTriplePowerAtFramedIndex.run (entries, index) =
      3 ^ min index entries.length := by
  simp [geometricTriplePowerAtFramedIndex]

end Undec.Core.Holant.Complexity.Structured
