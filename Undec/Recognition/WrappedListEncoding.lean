module

public import Undec.Statement.Defs
public import Undec.Core.Holant.Bridge.ChallengeListReserializer.Run
public import Undec.Core.Holant.Bridge.ChallengeNaturalMachine
public import Undec.Core.Holant.Bridge.ChallengeAlphabetMachine
public import Undec.Core.Holant.Bridge.ChallengeAlphabetDecodeMachine
public import Undec.Core.Holant.Complexity.EncodingInjectivityFromTM2
public import Undec.Core.Holant.Complexity.Structured.OfPolytime

/-! Injective public list encodings and the raw-to-statement bit conversions. -/

@[expose] public section

namespace Undec.Recognition

open Undec.Core.Holant Undec.Core.Holant.Bridge
open Undec.Core.Holant.Complexity Undec.Core.Holant.Complexity.Structured

/-- The deterministic bracket scanner uniquely recovers the frames of a list
whose entries each have one balanced outer bracket pair. -/
theorem encodeList_injective_of_wrapped {α : Type} (word : α → List Alphabet)
    (injective : Function.Injective word) (wrapped : ∀ x, WrappedBracketWord (word x)) :
    Function.Injective (encodeList word) := by
  change Function.Injective (Statement.encodeList word)
  exact input_injective_of_tm2_identity (ListReserializer.encodedWrappedListWitness word injective wrapped)
    (listBitEncoding (bitizedEncoding word injective)).encode_injective

/-- Tag each raw Boolean bit with its fixed-width statement symbol code. -/
noncomputable def rawBitsToStatementProgram :
    Program (List Bool) (List Bool) bitstringEncoding statementBitsBitEncoding :=
  Program.ofPolytime _ _ id (by
    let retag := encodeBitsPolytimeWitness
    have tagged : Nonempty (Turing.TM2ComputableInPolyTime bitstringEncoding.encode
        Statement.encodeBits (id : List Bool → List Bool)) :=
      ⟨⟨retag.toTM2ComputableAux, retag.time, retag.outputsFun⟩⟩
    simpa only [PolytimeComputable, statementBitsBitEncoding, Function.comp_id] using
      TM2OutputSize.comp_polytime_witnesses tagged
        ⟨AlphabetMachine.bitizeOutputWitness Statement.encodeBits Statement.encodeBits_injective⟩)

/-- Read the fixed-width statement bit symbols as a raw Boolean word. -/
noncomputable def statementBitsToRawProgram :
    Program (List Bool) (List Bool) statementBitsBitEncoding bitstringEncoding :=
  Program.ofPolytime _ _ id (by
    have decoded : Nonempty (Turing.TM2ComputableInPolyTime Statement.encodeBits
        bitstringEncoding.encode (id : List Bool → List Bool)) := ⟨decodeBitsPolytimeWitness⟩
    simpa only [PolytimeComputable, statementBitsBitEncoding, Function.comp_id] using
      TM2OutputSize.comp_polytime_witnesses
        ⟨AlphabetDecodeMachine.unbitizeInputWitness Statement.encodeBits Statement.encodeBits_injective⟩ decoded)

@[simp] theorem rawBitsToStatementProgram_run (input : List Bool) :
    rawBitsToStatementProgram.run input = input := rfl

@[simp] theorem statementBitsToRawProgram_run (input : List Bool) :
    statementBitsToRawProgram.run input = input := rfl

end Undec.Recognition
