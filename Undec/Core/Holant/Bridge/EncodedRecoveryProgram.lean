module

public import Undec.Core.Holant.Bridge.ChallengeGenericListAdapters
public import Undec.Core.Holant.Bridge.ChallengeRecoveryPairMachine.Run
public import Undec.Core.Holant.Bridge.ChallengeAlphabetMachine
public import Undec.Core.Holant.Bridge.ChallengeAlphabetDecodeMachine
public import Undec.Core.Holant.Complexity.Structured.OfPolytime
public import Undec.Core.Holant.Complexity.Structured.ProductRouting

/-!
# Public recovery machines as structured Boolean programs

The public reduction interface uses bracketed statement words for its
source/answer pair. The structured finite-query composition uses a Boolean
product with a framed answer list. These concrete scanners connect the two
representations, then run the original recovery machine and bitize its
result. All composition bounds follow from the TM2 time witnesses.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured

/-- Re-encode a Boolean-framed list as the bitized public bracketed list.
The semantic list itself is unchanged. -/
noncomputable def framedListToBitizedStatementProgram
    {Value : Type}
    (encodeValue : Value → List Alphabet)
    (hinjValue : Function.Injective encodeValue)
    (hinjList : Function.Injective (encodeList encodeValue)) :
    Program (List Value) (List Value)
      (listBitEncoding (bitizedEncoding encodeValue hinjValue))
      (bitizedEncoding (encodeList encodeValue) hinjList) := by
  let valueBits := bitizedEncoding encodeValue hinjValue
  let listBits := bitizedEncoding (encodeList encodeValue) hinjList
  have hmachine : Nonempty
      (Turing.TM2ComputableInPolyTime
        (listBitEncoding valueBits).encode
        listBits.encode
        (id : List Value → List Value)) := by
    simpa [valueBits, listBits, Function.comp_def, id] using
      (TM2OutputSize.comp_polytime_witnesses
        (framedListToStatementPolynomialTime
          valueBits encodeValue (fun _ => rfl))
        ⟨AlphabetMachine.bitizeOutputWitness
          (encodeList encodeValue) hinjList⟩)
  exact Program.ofPolytime
    (listBitEncoding valueBits) listBits id hmachine

/-- Parse a bitized public bracketed list into Boolean element frames.
Each public element word has one balanced outer bracket pair. -/
noncomputable def bitizedStatementListToFramedProgram
    {Value : Type}
    (encodeValue : Value → List Alphabet)
    (hinjValue : Function.Injective encodeValue)
    (hinjList : Function.Injective (encodeList encodeValue))
    (hwrapped : ∀ value,
      WrappedBracketWord (encodeValue value)) :
    Program (List Value) (List Value)
      (bitizedEncoding (encodeList encodeValue) hinjList)
      (listBitEncoding (bitizedEncoding encodeValue hinjValue)) := by
  let valueBits := bitizedEncoding encodeValue hinjValue
  let listBits := bitizedEncoding (encodeList encodeValue) hinjList
  have hmachine : Nonempty
      (Turing.TM2ComputableInPolyTime
        listBits.encode
        (listBitEncoding valueBits).encode
        (id : List Value → List Value)) := by
    simpa [valueBits, listBits, Function.comp_def, id] using
      (TM2OutputSize.comp_polytime_witnesses
        ⟨AlphabetDecodeMachine.unbitizeInputWitness
          (encodeList encodeValue) hinjList⟩
        (statementWrappedListToFramedPolynomialTime
          encodeValue hinjValue hwrapped))
  exact Program.ofPolytime
    listBits (listBitEncoding valueBits) id hmachine

/-- Convert a product of bitized public words into the bitized public pair
word, using the physical finite pair scanner. -/
noncomputable def publicPairBitizerWitness
    {Source Value : Type}
    (encodeSource : Source → List Alphabet)
    (encodeValue : Value → List Alphabet)
    (hinjSource : Function.Injective encodeSource)
    (hinjList : Function.Injective (encodeList encodeValue)) :
    Turing.TM2ComputableInPolyTime
      (prodBitEncoding
        (bitizedEncoding encodeSource hinjSource)
        (bitizedEncoding (encodeList encodeValue) hinjList)).encode
      (fun pair : Source × List Value =>
        encodeAlphabetWord
          (encodePair encodeSource (encodeList encodeValue) pair))
      (id : Source × List Value → Source × List Value) where
  tm := RecoveryPairMachine.machine
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := RecoveryPairMachine.pairWitness.time
  outputsFun pair := by
    simpa [RecoveryPairMachine.pairWitness,
      bitizedEncoding_encode, prodBitEncoding_encode,
      encodePair, id] using
        RecoveryPairMachine.pairWitness.outputsFun
          (encodeSource pair.1,
            encodeList encodeValue pair.2)

/-- A Boolean product of two bitized public words becomes the original
statement-alphabet pair word accepted by a recovery machine. -/
theorem publicPairToStatementPolynomialTime
    {Source Value : Type}
    (encodeSource : Source → List Alphabet)
    (encodeValue : Value → List Alphabet)
    (hinjSource : Function.Injective encodeSource)
    (hinjList : Function.Injective (encodeList encodeValue)) :
    Nonempty
      (Turing.TM2ComputableInPolyTime
        (prodBitEncoding
          (bitizedEncoding encodeSource hinjSource)
          (bitizedEncoding (encodeList encodeValue) hinjList)).encode
        (encodePair encodeSource (encodeList encodeValue))
        (id : Source × List Value → Source × List Value)) := by
  simpa [Function.comp_def, id] using
    (TM2OutputSize.comp_polytime_witnesses
      ⟨publicPairBitizerWitness
        encodeSource encodeValue hinjSource hinjList⟩
      ⟨AlphabetDecodeMachine.unbitizeAnyWitness
        (encodePair encodeSource (encodeList encodeValue))⟩)

/-- A recovery machine using the public bracketed pair and result words
becomes a structured Boolean program on a product with framed answers. -/
noncomputable def publicRecoveryProgram
    {Source Value Result : Type}
    (encodeSource : Source → List Alphabet)
    (encodeValue : Value → List Alphabet)
    (encodeResult : Result → List Alphabet)
    (hinjSource : Function.Injective encodeSource)
    (hinjValue : Function.Injective encodeValue)
    (hinjList : Function.Injective (encodeList encodeValue))
    (hinjResult : Function.Injective encodeResult)
    (recover : Source × List Value → Result)
    (recoveryMachine : Nonempty
      (Turing.TM2ComputableInPolyTime
        (encodePair encodeSource (encodeList encodeValue))
        encodeResult recover)) :
    Program (Source × List Value) Result
      (prodBitEncoding
        (bitizedEncoding encodeSource hinjSource)
        (listBitEncoding (bitizedEncoding encodeValue hinjValue)))
      (bitizedEncoding encodeResult hinjResult) := by
  let sourceBits := bitizedEncoding encodeSource hinjSource
  let valueBits := bitizedEncoding encodeValue hinjValue
  let resultBits := bitizedEncoding encodeResult hinjResult
  let listBits := bitizedEncoding (encodeList encodeValue) hinjList
  let listConverter : Program (List Value) (List Value)
      (listBitEncoding valueBits) listBits :=
    framedListToBitizedStatementProgram
      encodeValue hinjValue hinjList
  let pairConverter := listConverter.mapSecond sourceBits
  have hpairConverter (pair : Source × List Value) :
      pairConverter.run pair = pair := by
    rcases pair with ⟨source, values⟩
    change (source, listConverter.run values) = (source, values)
    rfl
  have hraw : Nonempty
      (Turing.TM2ComputableInPolyTime
        (prodBitEncoding sourceBits listBits).encode
        encodeResult recover) := by
    have hpair :=
      publicPairToStatementPolynomialTime
        encodeSource encodeValue hinjSource hinjList
    simpa [sourceBits, listBits, Function.comp_def, id] using
      (TM2OutputSize.comp_polytime_witnesses
        hpair recoveryMachine)
  have hbitized : Nonempty
      (Turing.TM2ComputableInPolyTime
        (prodBitEncoding sourceBits listBits).encode
        resultBits.encode recover) := by
    simpa [resultBits, Function.comp_def, id] using
      (TM2OutputSize.comp_polytime_witnesses
        hraw
        ⟨AlphabetMachine.bitizeOutputWitness
          encodeResult hinjResult⟩)
  have hfull : Nonempty
      (Turing.TM2ComputableInPolyTime
        (prodBitEncoding sourceBits
          (listBitEncoding valueBits)).encode
        resultBits.encode recover) := by
    simpa [Function.comp_def, hpairConverter] using
      (TM2OutputSize.comp_polytime_witnesses
        pairConverter.polytime hbitized)
  exact Program.ofPolytime
    (prodBitEncoding sourceBits
      (listBitEncoding valueBits))
    resultBits recover hfull

end Undec.Core.Holant.Bridge
