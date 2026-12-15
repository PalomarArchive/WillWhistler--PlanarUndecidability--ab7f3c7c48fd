module

public import Undec.Core.Holant.Bridge.ChallengeListDeserializer.General
public import Undec.Core.Holant.Bridge.ChallengeNaturalMachine
public import Undec.Core.Holant.Bridge.ChallengeAlphabetMachine
public import Undec.Core.Holant.Complexity.Structured.FramedListMap
public import Undec.Core.Holant.Statement.EncodingProperties

/-!
# Official serialization of a framed natural-number list

The canonical binary word for zero is empty. The generalized finite list
deserializer emits its comma from the separator token, so a zero entry is
serialized exactly. Every conversion below is a standard finite TM2 with a
polynomial output-size certificate.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured

/-- Three-bit statement-symbol encoding of one canonical natural. -/
noncomputable abbrev bitizedNaturalEncoding : BitEncoding ℕ :=
  bitizedEncoding encodeNat encodeNat_injective

/-- Three-bit statement-symbol encoding of a bracketed list of naturals. -/
noncomputable abbrev bitizedNaturalListEncoding :
    BitEncoding (List ℕ) :=
  bitizedEncoding (encodeList encodeNat) encodeNatList_injective

/-- The canonical Boolean natural word can be converted to its bitized
statement word by two independently proved finite alphabet machines. -/
theorem naturalToBitized_polytime :
    PolytimeComputable natBitEncoding
      bitizedNaturalEncoding (id : ℕ → ℕ) := by
  change Nonempty
    (Turing.TM2ComputableInPolyTime
      natBitEncoding.encode
      bitizedNaturalEncoding.encode
      (id : ℕ → ℕ))
  have hbound (value : ℕ) :
      (encodeNat value).length ≤
        Polynomial.X.eval (natBitEncoding.encode value).length := by
    simp [encodeNat_length]
  simpa [bitizedNaturalEncoding] using
    (tm2Polytime_comp_of_output_length
      ⟨naturalToStatementPolytimeWitness⟩
      ⟨AlphabetMachine.bitizeOutputWitness
        encodeNat encodeNat_injective⟩
      Polynomial.X hbound)

theorem naturalToBitized_outputSize :
    PolynomialOutputSize natBitEncoding
      bitizedNaturalEncoding (id : ℕ → ℕ) := by
  refine ⟨3, 1, ?_⟩
  intro value
  have hlength := encodeNat_length_eq_natBitEncoding_size value
  simp only [Function.id_def, bitizedNaturalEncoding,
    bitizedEncoding_size, pow_one]
  omega

/-- Proof-carrying conversion of one canonical natural. -/
noncomputable def naturalToBitizedProgram :
    Program ℕ ℕ natBitEncoding bitizedNaturalEncoding where
  run := id
  outputSize := naturalToBitized_outputSize
  polytime := naturalToBitized_polytime

/-- The generalized finite scanner serializes a framed list of bitized
naturals, including every occurrence of zero. -/
theorem framedBitizedNaturals_polytime :
    PolytimeComputable
      (listBitEncoding bitizedNaturalEncoding)
      bitizedNaturalListEncoding
      (id : List ℕ → List ℕ) := by
  change Nonempty
    (Turing.TM2ComputableInPolyTime
      (listBitEncoding bitizedNaturalEncoding).encode
      bitizedNaturalListEncoding.encode
      (id : List ℕ → List ℕ))
  exact ⟨ListDeserializer.framedToBitizedAnyWitness
    bitizedNaturalEncoding encodeNat
    (fun _ => rfl)⟩

theorem framedBitizedNaturals_outputSize :
    PolynomialOutputSize
      (listBitEncoding bitizedNaturalEncoding)
      bitizedNaturalListEncoding
      (id : List ℕ → List ℕ) := by
  refine ⟨3, 1, ?_⟩
  intro values
  have hlength :=
    ListDeserializer.statementList_length_le_framed
      bitizedNaturalEncoding encodeNat
      (fun _ => rfl) values
  simp only [Function.id_def, bitizedNaturalListEncoding,
    bitizedEncoding_size, pow_one]
  omega

noncomputable def framedBitizedNaturalsProgram :
    Program (List ℕ) (List ℕ)
      (listBitEncoding bitizedNaturalEncoding)
      bitizedNaturalListEncoding where
  run := id
  outputSize := framedBitizedNaturals_outputSize
  polytime := framedBitizedNaturals_polytime

/-- Complete standard-machine serializer from a canonical Boolean framed
natural list to the exact three-bit challenge list representation. -/
noncomputable def naturalListSerializerProgram :
    Program (List ℕ) (List ℕ)
      (listBitEncoding natBitEncoding)
      bitizedNaturalListEncoding :=
  (framedBitizedNaturalsProgram.comp
    (mapFramedList naturalToBitizedProgram)).transport
      id (fun values => by
        simp [framedBitizedNaturalsProgram,
          naturalToBitizedProgram])

@[simp] theorem naturalListSerializerProgram_run
    (values : List ℕ) :
    naturalListSerializerProgram.run values = values := rfl

theorem naturalListSerializer_polytime :
    PolytimeComputable
      (listBitEncoding natBitEncoding)
      bitizedNaturalListEncoding
      (id : List ℕ → List ℕ) :=
  naturalListSerializerProgram.polytime

end Undec.Core.Holant.Bridge
