module

public import Undec.Core.Holant.Problem.PottsMedialSiteRowsProgram
public import Undec.Core.Holant.Problem.PottsMedialQueryWordProgram
public import Undec.Core.Holant.Bridge.ChallengeGenericListAdapters
public import Undec.Core.Holant.Complexity.Structured.FramedListSingleton

/-!
# Source-paid official medial query machine

The site-list and turn-list printers assemble the exact numeric code.
The public raw-code serializer, exact proof-erasure equation, and
alphabet transcoders give a standard-TM2 machine for the official
planar query and its singleton query list.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.PottsMedial

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Bridge
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured

/-- The source-paid standard-TM2 for the exact numeric medial code. -/
noncomputable def sourceCodeProgram
    (u siteLabel turnLabel : ℕ) :
    Program PlanarPottsInput NumericCode
      pottsInputBitEncoding numericCodeBitEncoding :=
  numericMedialSourceCodeProgram u siteLabel turnLabel
    (numericSiteRowsProgram u siteLabel)
    (numericSiteRowsProgram_run u siteLabel)

theorem sourceCodeProgram_run
    (u siteLabel turnLabel : ℕ)
    (input : PlanarPottsInput) :
    (sourceCodeProgram u siteLabel turnLabel).run input =
      numericMedialCode (Potts.numericPottsTables input)
        u siteLabel turnLabel :=
  numericMedialSourceCodeProgram_run u siteLabel turnLabel
    (numericSiteRowsProgram u siteLabel)
    (numericSiteRowsProgram_run u siteLabel) input

/-- The physical code printer's numeric data is exactly the code of
the certified planar instance. -/
theorem sourceCodeProgram_eq_officialNumeric
    {d : ℕ} (P : Presentation d) (u : ℕ)
    (R : DirectPaletteResources P u)
    (input : PlanarPottsInput) :
    (sourceCodeProgram u R.siteLabel.val R.turnLabel.val).run
        input =
      (officialQuery P u R input).val.toNumeric := by
  rw [sourceCodeProgram_run,
    numericMedialCode_eq_rawCode_toNumeric]
  rfl

/-- Exact official-query polynomial-time machine, with source cost
paid by the public map word. -/
theorem officialQuery_polytime
    {d : ℕ} (P : Presentation d) (u : ℕ)
    (R : DirectPaletteResources P u) :
    Nonempty (Turing.TM2ComputableInPolyTime
      encodePlanarPottsInput (encodePlaneInput P)
      (officialQuery P u R)) :=
  officialQuery_polytime_of_codeProgram P u R
    (sourceCodeProgram u R.siteLabel.val R.turnLabel.val)
    (sourceCodeProgram_run u R.siteLabel.val R.turnLabel.val)

/-- The challenge's public singleton-query encoding is produced in
polynomial time from the source plane map. -/
theorem officialQuery_singleton_polytime
    {d : ℕ} (P : Presentation d) (u : ℕ)
    (R : DirectPaletteResources P u) :
    Nonempty (Turing.TM2ComputableInPolyTime
      encodePlanarPottsInput
      (encodeList (encodePlaneInput P))
      (fun input : PlanarPottsInput =>
        [officialQuery P u R input])) := by
  have hplane := officialQuery_polytime P u R
  have hplaneBit : Nonempty (Turing.TM2ComputableInPolyTime
      encodePlanarPottsInput
      (planeInputBitEncoding P).encode
      (officialQuery P u R)) := by
    have h := TM2OutputSize.comp_polytime_witnesses
      hplane
      ⟨AlphabetMachine.bitizeOutputWitness
        (encodePlaneInput P) (encodePlaneInput_injective P)⟩
    simpa [planeInputBitEncoding, Function.comp_def] using h
  have hframed : Nonempty (Turing.TM2ComputableInPolyTime
      encodePlanarPottsInput
      (listBitEncoding (planeInputBitEncoding P)).encode
      (fun input : PlanarPottsInput =>
        [officialQuery P u R input])) := by
    have h := TM2OutputSize.comp_polytime_witnesses
      hplaneBit (singletonFramedList
        (planeInputBitEncoding P)).polytime
    simpa [Function.comp_def] using h
  have hpublic := TM2OutputSize.comp_polytime_witnesses
    hframed
    (framedListToStatementPolynomialTime
      (planeInputBitEncoding P)
      (encodePlaneInput P) (fun _ => rfl))
  simpa [Function.comp_def] using hpublic

end Undec.Core.Holant.Problem.PottsMedial
