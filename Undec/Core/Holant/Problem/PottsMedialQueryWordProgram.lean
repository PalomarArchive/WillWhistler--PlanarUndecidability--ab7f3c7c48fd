module

public import Undec.Core.Holant.Problem.PottsMedialNumericCodeAssembly
public import Undec.Core.Holant.Problem.PottsMedialOfficialQuery
public import Undec.Core.Holant.Bridge.ChallengeRawCodeSerializer
public import Undec.Core.Holant.Bridge.ChallengeAlphabetMachine
public import Undec.Core.Holant.Bridge.ChallengeAlphabetDecodeMachine
public import Undec.Core.Holant.Complexity.EncodingTransport
public import Undec.Core.Holant.Complexity.TM2.OutputSize

/-!
# Official medial query word from a numeric printer

The proof-free numeric code has exactly the official raw-code bytes.
This module transports a source-paid numeric printer to the challenge's
public `PlaneInput` encoding. The printer's run equation is the only
construction-specific input.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.PottsMedial

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Bridge
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured

local notation "Source" => pottsInputBitEncoding

noncomputable def numericMedialQueryWordProgram
    {d : ℕ} (P : Presentation d) (u : ℕ)
    (_R : DirectPaletteResources P u)
    (codeProgram : Program PlanarPottsInput NumericCode
      Source numericCodeBitEncoding) :
    Program PlanarPottsInput (List Alphabet)
      Source alphabetWordBitEncoding :=
  numericRawCodeSerializerProgram.comp codeProgram

theorem numericMedialQueryWordProgram_run
    {d : ℕ} (P : Presentation d) (u : ℕ)
    (R : DirectPaletteResources P u)
    (codeProgram : Program PlanarPottsInput NumericCode
      Source numericCodeBitEncoding)
    (codeProgram_run : ∀ input : PlanarPottsInput,
      codeProgram.run input =
        numericMedialCode (Potts.numericPottsTables input)
          u R.siteLabel.val R.turnLabel.val)
    (input : PlanarPottsInput) :
    (numericMedialQueryWordProgram P u R codeProgram).run input =
      encodePlaneInput P (officialQuery P u R input) := by
  change numericRawCodeStatementWord (codeProgram.run input) = _
  rw [codeProgram_run input,
    numericMedialCode_eq_rawCode_toNumeric,
    numericRawCodeStatementWord_toNumeric]
  rfl

/-- Polynomial time for the challenge's exact public planar-input
encoding, conditional only on a source-paid numeric code printer. -/
theorem officialQuery_polytime_of_codeProgram
    {d : ℕ} (P : Presentation d) (u : ℕ)
    (R : DirectPaletteResources P u)
    (codeProgram : Program PlanarPottsInput NumericCode
      Source numericCodeBitEncoding)
    (codeProgram_run : ∀ input : PlanarPottsInput,
      codeProgram.run input =
        numericMedialCode (Potts.numericPottsTables input)
          u R.siteLabel.val R.turnLabel.val) :
    Nonempty (Turing.TM2ComputableInPolyTime
      encodePlanarPottsInput (encodePlaneInput P)
      (officialQuery P u R)) := by
  let word := numericMedialQueryWordProgram P u R codeProgram
  have hbit : PolytimeComputable Source
      (planeInputBitEncoding P) (officialQuery P u R) := by
    apply PolytimeComputable.transport_encoding
      (inputMap := id)
      (function := officialQuery P u R)
      (raw := word.polytime)
    · intro input
      rfl
    · intro input
      change encodeAlphabetWord
        ((numericMedialQueryWordProgram P u R codeProgram).run input) =
          encodeAlphabetWord
            (encodePlaneInput P (officialQuery P u R input))
      exact congrArg encodeAlphabetWord
        (numericMedialQueryWordProgram_run P u R
          codeProgram codeProgram_run input)
  have hsource : Nonempty (Turing.TM2ComputableInPolyTime
      encodePlanarPottsInput (Source).encode
      (id : PlanarPottsInput → PlanarPottsInput)) :=
    ⟨AlphabetMachine.bitizeOutputWitness
      encodePlanarPottsInput encodePlanarPottsInput_injective⟩
  have hmiddle := TM2OutputSize.comp_polytime_witnesses
    hsource hbit
  have hresult := TM2OutputSize.comp_polytime_witnesses
    hmiddle
    ⟨AlphabetDecodeMachine.unbitizeInputWitness
      (encodePlaneInput P) (encodePlaneInput_injective P)⟩
  simpa only [Function.comp_def, id_eq] using hresult

end Undec.Core.Holant.Problem.PottsMedial
