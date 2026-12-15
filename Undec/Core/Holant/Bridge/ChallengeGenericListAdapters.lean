module

public import Undec.Core.Holant.Bridge.ChallengeListReserializer.Run
public import Undec.Core.Holant.Bridge.ChallengeListDeserializer.General
public import Undec.Core.Holant.Bridge.ChallengeAlphabetDecodeMachine
public import Undec.Core.Holant.Complexity.TM2.Composition

/-!
# Generic adapters for public bracketed lists

The list machines are physical scanners of the statement alphabet. These
endpoints expose them for any element type whose Boolean code is the fixed
three-bit form of a statement word. They let a reduction use a different
intermediate query type without building another list scanner.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Complexity

/-- Convert a Boolean framed list back to the exact public `Γ'` list word,
including empty element words. -/
theorem framedListToStatementPolynomialTime
    {α : Type} (encoding : BitEncoding α)
    (word : α → List Alphabet)
    (hencode : ∀ value,
      encoding.encode value = encodeAlphabetWord (word value)) :
    Nonempty
      (Turing.TM2ComputableInPolyTime
        (listBitEncoding encoding).encode
        (encodeList word)
        (id : List α → List α)) := by
  have hbound (values : List α) :
      (encodeAlphabetWord (encodeList word values)).length ≤
        (Polynomial.C 3 * Polynomial.X).eval
          ((listBitEncoding encoding).encode values).length := by
    rw [encodeAlphabetWord_length]
    simp only [Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    exact Nat.mul_le_mul_left 3
      (ListDeserializer.statementList_length_le_framed
        encoding word hencode values)
  simpa [Function.comp_def, id] using
    (tm2Polytime_comp_of_output_length
      ⟨ListDeserializer.framedToBitizedAnyWitness
        encoding word hencode⟩
      ⟨AlphabetDecodeMachine.unbitizeAnyWitness
        (encodeList word)⟩
      (Polynomial.C 3 * Polynomial.X) hbound)

/-- Convert a public list of wrapped element words into Boolean frames.
This scanner needs no decoder for the semantic element type. -/
theorem statementWrappedListToFramedPolynomialTime
    {α : Type} (word : α → List Alphabet)
    (hinj : Function.Injective word)
    (hwrapped : ∀ value, WrappedBracketWord (word value)) :
    Nonempty
      (Turing.TM2ComputableInPolyTime
        (encodeList word)
        (listBitEncoding (bitizedEncoding word hinj)).encode
        (id : List α → List α)) :=
  ⟨ListReserializer.encodedWrappedListWitness word hinj hwrapped⟩

end Undec.Core.Holant.Bridge
