module

public import Undec.Core.Holant.Complexity.Structured.Natural
public import Undec.Core.Holant.Complexity.Structured.ThreadedListFold
public import Undec.Core.Holant.Complexity.Structured.FramedListSplitAt
public import Undec.Core.Holant.Complexity.Structured.ProductRouting
public import Mathlib.Tactic

/-!
# Powers of two paid by physical frames

A binary exponent alone cannot pay for the output word `2^k`.  Here the
exponent is the length of an actual framed list, or a prefix of one.
Every intermediate power has bit length linear in the consumed frames.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.Structured

open Undec.Core.Holant.Complexity.TM2ThreadedListFold

def geometricDoubleStep (input : ℕ × ℕ) : ℕ :=
  2 * input.1

noncomputable def geometricDoubleStepProgram :
    Program (ℕ × ℕ) ℕ
      (prodBitEncoding natBitEncoding natBitEncoding)
      natBitEncoding := by
  let first := projectFirst natBitEncoding natBitEncoding
  exact (add.comp (first.fanout first)).transport
    geometricDoubleStep (by intro input; simp [geometricDoubleStep, first, two_mul])

@[simp] theorem geometricDoubleStepProgram_run (input : ℕ × ℕ) :
    geometricDoubleStepProgram.run input = geometricDoubleStep input := rfl

theorem geometricDoubleStep_stateAfter
    (initial : ℕ) (entries : List ℕ) :
    stateAfter geometricDoubleStep initial entries =
      initial * 2 ^ entries.length := by
  induction entries generalizing initial with
  | nil => simp [stateAfter]
  | cons entry entries ih =>
      simpa [stateAfter, geometricDoubleStep, pow_succ,
        mul_assoc, mul_comm, mul_left_comm] using ih (2 * initial)

theorem geometricDoubleStep_prefixBound :
    IntermediateStateSizeBound
      natBitEncoding natBitEncoding
      geometricDoubleStep (monomialMajorant 4 1) := by
  intro initial entries consumed remaining hsplit
  have hprefix : consumed.length ≤ entries.length := by
    rw [hsplit]
    simp
  have hentries := entriesLength_le_inputSize
    natBitEncoding natBitEncoding initial entries
  have hmul := natBitEncoding_size_mul_le initial (2 ^ consumed.length)
  have hpow := natBitEncoding_size_pow_le 2 consumed.length
  have htwo : Nat.size 2 = 2 := by decide
  rw [htwo] at hpow
  simp only [inputEncoding, prodBitEncoding_size] at hentries
  simp only [geometricDoubleStep_stateAfter,
    monomialMajorant_eval, pow_one,
    inputEncoding, prodBitEncoding_size] at ⊢
  omega

/-- Doubling once per physically supplied frame. -/
noncomputable def geometricDoubleFoldProgram :
    Program (ℕ × List ℕ) ℕ
      (prodBitEncoding natBitEncoding (listBitEncoding natBitEncoding))
      natBitEncoding :=
  threadedListFold natBitEncoding natBitEncoding
    geometricDoubleStepProgram 4 1 geometricDoubleStep_prefixBound

@[simp] theorem geometricDoubleFoldProgram_run
    (initial : ℕ) (entries : List ℕ) :
    geometricDoubleFoldProgram.run (initial, entries) =
      initial * 2 ^ entries.length := by
  change foldWords geometricDoubleStep (initial, entries) = _
  rw [foldWords_eq_stateAfter, geometricDoubleStep_stateAfter]

/-- The exact power `2^n` whose exponent is an actual list length. -/
noncomputable def geometricPowerFromFramedLength :
    Program (List ℕ) ℕ
      (listBitEncoding natBitEncoding) natBitEncoding := by
  let E := listBitEncoding natBitEncoding
  let one := constant E natBitEncoding 1
  exact geometricDoubleFoldProgram.comp
    (one.fanout (Program.identity E))

@[simp] theorem geometricPowerFromFramedLength_run
    (entries : List ℕ) :
    geometricPowerFromFramedLength.run entries = 2 ^ entries.length := by
  simp [geometricPowerFromFramedLength]

/-- Total binary-indexed power: it truncates at the length of the supplied
physical list, so every output bit has an input-frame witness. -/
noncomputable def geometricPowerAtFramedIndex :
    Program (List ℕ × ℕ) ℕ
      (prodBitEncoding (listBitEncoding natBitEncoding) natBitEncoding)
      natBitEncoding :=
  geometricPowerFromFramedLength.comp
    ((takeFramedList natBitEncoding).comp
      (swapProduct (listBitEncoding natBitEncoding) natBitEncoding))

@[simp] theorem geometricPowerAtFramedIndex_run
    (entries : List ℕ) (index : ℕ) :
    geometricPowerAtFramedIndex.run (entries, index) =
      2 ^ min index entries.length := by
  simp [geometricPowerAtFramedIndex]

end Undec.Core.Holant.Complexity.Structured
