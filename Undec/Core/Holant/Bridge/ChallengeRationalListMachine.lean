module

public import Undec.Core.Holant.Bridge.ChallengeRationalMachine
public import Undec.Core.Holant.Bridge.ChallengeListReserializer.Run
public import Undec.Core.Holant.Bridge.ChallengeListDeserializer.Run
public import Undec.Core.Holant.Bridge.ChallengeAlphabetMachine
public import Undec.Core.Holant.Bridge.ChallengeAlphabetDecodeMachine
public import Undec.Core.Holant.Complexity.Structured.FramedListMap
public import Mathlib.Tactic

/-!
# Translating bracketed rational lists

The generic wrapped-list machines move between the statement's bracketed
outer list and a Boolean framed list of three-bit alphabet words. The
single-rational machines then convert every entry to or from the canonical
rational bits using the proved framed-list map host.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured

local notation "rationalAlphabetBitEncoding" =>
  bitizedEncoding encodeRat encodeRat_injective

def rationalWrappedWord (value : ℚ) : WrappedWord :=
  ⟨encodeRat value,
    wrapped_encodePair encodeInt encodeNat
      (value.num, value.den)
      (bracketWord_encodeInt _)
      (bracketWord_encodeNat _)⟩

theorem encodeList_rationalWrapped_map
    (values : List ℚ) :
    encodeList Subtype.val
        (values.map rationalWrappedWord) =
      encodeList encodeRat values := by
  simp [encodeList, List.flatMap_map,
    rationalWrappedWord]

theorem framed_rationalWrapped_map
    (values : List ℚ) :
    (listBitEncoding wrappedWordBitEncoding).encode
        (values.map rationalWrappedWord) =
      (listBitEncoding rationalAlphabetBitEncoding).encode
        values := by
  apply listBitEncoding_encode_map_of_encode_eq
  intro value
  rfl

/-- The bracketed rational list becomes a Boolean framed list of
three-bit rational words in linear time. -/
noncomputable def statementRationalListToBitizedWitness :
    Turing.TM2ComputableInPolyTime
      (encodeList encodeRat)
      (listBitEncoding rationalAlphabetBitEncoding).encode
      (id : List ℚ → List ℚ) where
  tm := ListReserializer.wrappedListWitness.tm
  inputAlphabet := ListReserializer.wrappedListWitness.inputAlphabet
  outputAlphabet := ListReserializer.wrappedListWitness.outputAlphabet
  time := ListReserializer.wrappedListWitness.time
  outputsFun values := by
    simpa [encodeList_rationalWrapped_map,
      framed_rationalWrapped_map] using
      ListReserializer.wrappedListWitness.outputsFun
        (values.map rationalWrappedWord)

/-- The inverse generic list machine writes the bracketed rational list
from Boolean framed three-bit rational words. -/
theorem bitizedRationalListToStatementWitness :
    Nonempty
      (Turing.TM2ComputableInPolyTime
        (listBitEncoding rationalAlphabetBitEncoding).encode
        (encodeList encodeRat)
        (id : List ℚ → List ℚ)) := by
  obtain ⟨witness⟩ :=
    ListDeserializer.framedToStatementWitness
  exact ⟨{
    tm := witness.tm
    inputAlphabet := witness.inputAlphabet
    outputAlphabet := witness.outputAlphabet
    time := witness.time
    outputsFun := fun values => by
      simpa [encodeList_rationalWrapped_map,
        framed_rationalWrapped_map] using
        witness.outputsFun
          (values.map rationalWrappedWord)
  }⟩

/-- The bitized statement word of a single rational can be translated to
its canonical rational bits in polynomial time. -/
theorem bitizedRationalToCanonicalPolytime :
    PolytimeComputable
      rationalAlphabetBitEncoding ratBitEncoding
      (id : ℚ → ℚ) := by
  have hbound (value : ℚ) :
      (encodeRat value).length ≤
        Polynomial.X.eval
          ((rationalAlphabetBitEncoding).encode value).length := by
    simp [bitizedEncoding_encode,
      encodeAlphabetWord_length]
    omega
  change Nonempty
    (Turing.TM2ComputableInPolyTime
      (rationalAlphabetBitEncoding).encode
      ratBitEncoding.encode
      (fun value : ℚ => value))
  simpa only [Function.comp_def, id_eq] using
    (tm2Polytime_comp_of_output_length
      ⟨AlphabetDecodeMachine.unbitizeInputWitness
        encodeRat encodeRat_injective⟩
      statementRationalToCanonicalPolytime
      Polynomial.X hbound)

/-- Canonical rational bits can be written as a bitized statement word in
polynomial time. -/
theorem canonicalRationalToBitizedPolytime :
    PolytimeComputable
      ratBitEncoding rationalAlphabetBitEncoding
      (id : ℚ → ℚ) := by
  have hbound (value : ℚ) :
      (encodeRat value).length ≤
        (Polynomial.X + Polynomial.C 3).eval
          (ratBitEncoding.encode value).length := by
    have h :=
      encodeRat_length_le_ratBitEncoding_size_add_three value
    simpa [BitEncoding.size] using h
  change Nonempty
    (Turing.TM2ComputableInPolyTime
      ratBitEncoding.encode
      (rationalAlphabetBitEncoding).encode
      (fun value : ℚ => value))
  simpa only [Function.comp_def, id_eq] using
    (tm2Polytime_comp_of_output_length
      canonicalRationalToStatementPolytime
      ⟨AlphabetMachine.bitizeOutputWitness
        encodeRat encodeRat_injective⟩
      (Polynomial.X + Polynomial.C 3) hbound)

noncomputable def bitizedRationalToCanonicalProgram :
    Program ℚ ℚ
      rationalAlphabetBitEncoding ratBitEncoding where
  run := id
  outputSize := by
    refine ⟨1, 1, ?_⟩
    intro value
    have h :=
      ratBitEncoding_size_le_two_encodeRat_length value
    simp only [id_eq, pow_one, one_mul]
    rw [bitizedEncoding_size]
    omega
  polytime := bitizedRationalToCanonicalPolytime

noncomputable def canonicalRationalToBitizedProgram :
    Program ℚ ℚ
      ratBitEncoding rationalAlphabetBitEncoding where
  run := id
  outputSize := by
    refine ⟨9, 1, ?_⟩
    intro value
    have h :=
      encodeRat_length_le_ratBitEncoding_size_add_three value
    simp only [id_eq, pow_one]
    rw [bitizedEncoding_size]
    omega
  polytime := canonicalRationalToBitizedPolytime

noncomputable def bitizedRationalListToCanonicalProgram :
    Program (List ℚ) (List ℚ)
      (listBitEncoding rationalAlphabetBitEncoding)
      (listBitEncoding ratBitEncoding) :=
  (mapFramedList bitizedRationalToCanonicalProgram).transport
    id (by intro values; change values.map id = values; simp)

@[simp] theorem bitizedRationalListToCanonicalProgram_run
    (values : List ℚ) :
    bitizedRationalListToCanonicalProgram.run values = values :=
  rfl

noncomputable def canonicalRationalListToBitizedProgram :
    Program (List ℚ) (List ℚ)
      (listBitEncoding ratBitEncoding)
      (listBitEncoding rationalAlphabetBitEncoding) :=
  (mapFramedList canonicalRationalToBitizedProgram).transport
    id (by intro values; change values.map id = values; simp)

@[simp] theorem canonicalRationalListToBitizedProgram_run
    (values : List ℚ) :
    canonicalRationalListToBitizedProgram.run values = values :=
  rfl

/-- Full translation of an arbitrary bracketed statement rational list
to a Boolean framed list of canonical rational codes. -/
theorem statementRationalListToCanonicalPolytime :
    Nonempty
      (Turing.TM2ComputableInPolyTime
        (encodeList encodeRat)
        (listBitEncoding ratBitEncoding).encode
        (id : List ℚ → List ℚ)) := by
  have hbound (values : List ℚ) :
      ((listBitEncoding rationalAlphabetBitEncoding).encode
        values).length ≤
          (Polynomial.C 6 * Polynomial.X).eval
            (encodeList encodeRat values).length := by
    have h := bitizedList_size_le_six_encodeList_length
      encodeRat encodeRat_injective values
    simpa [BitEncoding.size] using h
  change Nonempty
    (Turing.TM2ComputableInPolyTime
      (encodeList encodeRat)
      (listBitEncoding ratBitEncoding).encode
      (fun values : List ℚ => values))
  have h := tm2Polytime_comp_of_output_length
    ⟨statementRationalListToBitizedWitness⟩
    bitizedRationalListToCanonicalProgram.polytime
    (Polynomial.C 6 * Polynomial.X) hbound
  have hrun : bitizedRationalListToCanonicalProgram.run =
      (id : List ℚ → List ℚ) := by
    funext values
    exact bitizedRationalListToCanonicalProgram_run values
  rw [hrun] at h
  simpa only [Function.comp_def, id_eq] using h

/-- Full translation of a Boolean framed list of canonical rational
codes to the statement's bracketed rational list. -/
theorem canonicalRationalListToStatementPolytime :
    Nonempty
      (Turing.TM2ComputableInPolyTime
        (listBitEncoding ratBitEncoding).encode
        (encodeList encodeRat)
        (id : List ℚ → List ℚ)) := by
  obtain ⟨bound, hbound⟩ :=
    canonicalRationalListToBitizedProgram.outputSize.exists_polynomial_majorant
  change Nonempty
    (Turing.TM2ComputableInPolyTime
      (listBitEncoding ratBitEncoding).encode
      (encodeList encodeRat)
      (fun values : List ℚ => values))
  have h := tm2Polytime_comp_of_output_length
    canonicalRationalListToBitizedProgram.polytime
    bitizedRationalListToStatementWitness
    bound hbound
  have hrun : canonicalRationalListToBitizedProgram.run =
      (id : List ℚ → List ℚ) := by
    funext values
    exact canonicalRationalListToBitizedProgram_run values
  rw [hrun] at h
  simpa only [Function.comp_def, id_eq] using h

end Undec.Core.Holant.Bridge
