module

public import Undec.Core.Holant.Bridge.ChallengeEncoding
public import Undec.Core.Holant.Complexity.TM2.SymbolMap

/-!
# Machine translation of primitive statement bit words

The statement's binary natural is Mathlib's canonical Boolean word with
each bit retagged as a symbol of its six-letter alphabet. The uniform
finite-symbol mapper gives standard linear-time TM2s in both directions.
The reverse machine is specified on canonical words; malformed alphabet
symbols receive an arbitrary Boolean value.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Complexity.TM2SymbolMap

/-- Extract a Boolean bit from the statement alphabet. The other symbols
have a fixed default value to make the physical machine total. -/
def bitOfAlphabet : Alphabet → Bool
  | .bit bit => bit
  | _ => false

@[simp] theorem bitOfAlphabet_bit (bit : Bool) :
    bitOfAlphabet (.bit bit) = bit :=
  rfl

@[simp] theorem encodeBits_map_bitOfAlphabet
    (bits : List Bool) :
    (encodeBits bits).map bitOfAlphabet = bits := by
  simp [encodeBits, List.map_map, Function.comp_def,
    bitOfAlphabet]

/-- Retagging a raw Boolean word as statement symbols has a concrete
linear-time standard TM2. -/
noncomputable def encodeBitsPolytimeWitness :
    Turing.TM2ComputableInPolyTime
      (id : List Bool → List Bool)
      (id : List Alphabet → List Alphabet)
      encodeBits := by
  change Turing.TM2ComputableInPolyTime
    (id : List Bool → List Bool)
    (id : List Alphabet → List Alphabet)
    (fun word => word.map Computability.Γ'.bit)
  exact mapWordPolytimeWitness Computability.Γ'.bit

/-- Removing the tags from a canonically encoded Boolean word also has
a concrete linear-time standard TM2. -/
noncomputable def decodeBitsPolytimeWitness :
    Turing.TM2ComputableInPolyTime
      encodeBits
      (id : List Bool → List Bool)
      (id : List Bool → List Bool) where
  tm := (mapWordPolytimeWitness bitOfAlphabet).tm
  inputAlphabet := (mapWordPolytimeWitness bitOfAlphabet).inputAlphabet
  outputAlphabet := (mapWordPolytimeWitness bitOfAlphabet).outputAlphabet
  time := (mapWordPolytimeWitness bitOfAlphabet).time
  outputsFun bits := by
    simpa [encodeBits_map_bitOfAlphabet] using
      (mapWordPolytimeWitness bitOfAlphabet).outputsFun
        (encodeBits bits)

/-- The canonical Boolean natural word can be written in the challenge's
alphabet in linear time. -/
noncomputable def naturalToStatementPolytimeWitness :
    Turing.TM2ComputableInPolyTime
      natBitEncoding.encode encodeNat
      (id : ℕ → ℕ) where
  tm := encodeBitsPolytimeWitness.tm
  inputAlphabet := encodeBitsPolytimeWitness.inputAlphabet
  outputAlphabet := encodeBitsPolytimeWitness.outputAlphabet
  time := encodeBitsPolytimeWitness.time
  outputsFun value := by
    simpa [encodeNat, encodeBits, natBitEncoding_encode] using
      encodeBitsPolytimeWitness.outputsFun
        (natBitEncoding.encode value)

/-- The challenge's canonical binary natural word can be read into the
integrated Boolean natural encoding in linear time. -/
noncomputable def statementToNaturalPolytimeWitness :
    Turing.TM2ComputableInPolyTime
      encodeNat natBitEncoding.encode
      (id : ℕ → ℕ) where
  tm := decodeBitsPolytimeWitness.tm
  inputAlphabet := decodeBitsPolytimeWitness.inputAlphabet
  outputAlphabet := decodeBitsPolytimeWitness.outputAlphabet
  time := decodeBitsPolytimeWitness.time
  outputsFun value := by
    simpa [encodeNat, encodeBits, natBitEncoding_encode] using
      decodeBitsPolytimeWitness.outputsFun
        (natBitEncoding.encode value)

end Undec.Core.Holant.Bridge
