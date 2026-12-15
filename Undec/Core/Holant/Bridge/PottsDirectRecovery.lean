module

public import Undec.Core.Holant.Problem.PlanarPottsDartExpansionTarget
public import Undec.Core.Holant.Bridge.PottsEncodedComposition
public import Undec.Core.Holant.Bridge.WrappedPairUnpacker
public import Undec.Core.Holant.Bridge.EncodedRecoveryProgram
public import Undec.Core.Holant.Bridge.ChallengeValueMachine
public import Undec.Core.Holant.Bridge.ChallengeNaturalMachine
public import Undec.Core.Holant.Complexity.Structured.RationalNaturalCast

/-!
# Public recovery for the direct fixed-palette Potts expansion

The direct expansion asks one Holant query whose rational value is a natural
count. The total recovery function reads the first answer, defaults to zero
on an empty list, and extracts its nonnegative numerator. This file supplies
a standard polynomial-time TM2 for that function on the public statement
words, including the nested bracketed pair and answer list.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Problem
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured

local notation "directPresentation" =>
  Potts.rationalPottsPresentation

noncomputable def pottsDirectFirstAnswerProgram :
    Program (List ℚ) ℕ
      (bitizedEncoding
        (encodeList (encodeValue directPresentation))
        (encodeValueList_injective directPresentation))
      natBitEncoding := by
  let P := directPresentation
  let valueBits := valueBitEncoding P
  let listBits := bitizedEncoding
    (encodeList (encodeValue P)) (encodeValueList_injective P)
  let parse : Program (List ℚ) (List ℚ)
      listBits (listBitEncoding valueBits) :=
    bitizedStatementListToFramedProgram
      (encodeValue P) (encodeValue_injective P)
      (encodeValueList_injective P) (wrapped_encodeValue P)
  let first : Program (List ℚ) ℚ
      (listBitEncoding valueBits) valueBits :=
    (selectFramedListGetD valueBits (0 : ℚ)).comp
      ((constant (listBitEncoding valueBits) natBitEncoding 0).fanout
        (Program.identity (listBitEncoding valueBits)))
  let convert : Program ℚ ℕ valueBits natBitEncoding :=
    rationalNumeratorToNatural.comp
      ((P.coordinateReadProgram (0 : Fin 1)).comp
        ((presentationValueEncodingAdapters P).toCoordinatesProgram))
  exact ((convert.comp first).comp parse).transport
    (fun answers => (answers[0]?.getD (0 : ℚ)).num.toNat)
    (by intro answers; rfl)

@[simp] theorem pottsDirectFirstAnswerProgram_run
    (answers : List ℚ) :
    pottsDirectFirstAnswerProgram.run answers =
      (answers[0]?.getD (0 : ℚ)).num.toNat :=
  rfl

private theorem wrapped_encodeDirectValueList
    (answers : List ℚ) :
    WrappedBracketWord
      (encodeList (encodeValue directPresentation) answers) := by
  apply wrapped_encodeList
  intro answer _
  exact (wrapped_encodeValue directPresentation answer).bracketWord

/-- Exact recovery on the challenge's public source/answer pair and natural
output word. The source map is parsed solely to locate the answer list. -/
theorem pottsDirectRecovery_public_polytime :
    Nonempty (Turing.TM2ComputableInPolyTime
      (encodePair encodePlanarPottsInput
        (encodeList (encodeValue directPresentation)))
      encodeNat
      (fun pair : PlanarPottsInput × List ℚ =>
        (pair.2[0]?.getD (0 : ℚ)).num.toNat)) := by
  let P := directPresentation
  let listBits := bitizedEncoding
    (encodeList (encodeValue P)) (encodeValueList_injective P)
  have hpair : Nonempty (Turing.TM2ComputableInPolyTime
      (encodePair encodePlanarPottsInput
        (encodeList (encodeValue P)))
      listBits.encode
      (Prod.snd : PlanarPottsInput × List ℚ → List ℚ)) := by
    exact WrappedPairUnpacker.secondField_polytime
      encodePlanarPottsInput (encodeList (encodeValue P))
      (encodeValueList_injective P)
      wrapped_encodePlanarPottsInput
      wrapped_encodeDirectValueList
  have hcanonical := TM2OutputSize.comp_polytime_witnesses
    hpair pottsDirectFirstAnswerProgram.polytime
  have hpublic := TM2OutputSize.comp_polytime_witnesses
    hcanonical ⟨naturalToStatementPolytimeWitness⟩
  obtain ⟨witness⟩ := hpublic
  exact ⟨{
    tm := witness.tm
    inputAlphabet := witness.inputAlphabet
    outputAlphabet := witness.outputAlphabet
    time := witness.time
    outputsFun pair := by
      convert witness.outputsFun pair using 1
      congr 2
  }⟩

end Undec.Core.Holant.Bridge
