module

public import Undec.Core.Holant.Bridge.PottsDirectReduction
public import Undec.Core.Holant.Problem.PlanarPottsDartExpansionNumericProgram
public import Undec.Core.Holant.Bridge.ChallengeRawCodeSerializer
public import Undec.Core.Holant.Bridge.ChallengeGenericListAdapters
public import Undec.Core.Holant.Complexity.Structured.FramedListSingleton

/-!
# Serializing the direct Potts query

The numeric expansion already has a standard TM2. This module connects its
output to the exact public planar-input word and then frames the singleton
query list. It assumes only a machine that reads the public source map into
its two numeric successor tables.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Problem
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured

local notation "tablesEncoding" =>
  (prodBitEncoding (listBitEncoding natBitEncoding)
    (listBitEncoding natBitEncoding))

/-- The numeric code producer followed by the already certified official
raw-code serializer. -/
private noncomputable def pottsDirectNumericWordProgram :
    Program (List ℕ × List ℕ) (List Alphabet)
      tablesEncoding alphabetWordBitEncoding :=
  numericRawCodeSerializerProgram.comp
    Potts.numericDartExpansionProgram

/-- On certified source tables, the numeric machine's public word is exactly
the official word of the proved planar Holant query. -/
private theorem pottsDirectNumericWordProgram_run
    (input : PlanarPottsInput) :
    pottsDirectNumericWordProgram.run
        (Potts.numericPottsTables input) =
      encodePlaneInput Potts.rationalPottsPresentation
        (Potts.dartExpansionPlaneInput input) := by
  change numericRawCodeStatementWord
    (Potts.numericDartExpansionCode
      (Potts.numericPottsTables input)) = _
  rw [Potts.numericDartExpansionCode_map,
    numericRawCodeStatementWord_toNumeric]
  rfl

/-- Exact public table-parser obligation. The query output stage below is
complete under this one machine certificate. -/
def PottsDirectTablesMachine : Prop :=
  Nonempty (Turing.TM2ComputableInPolyTime
    encodePlanarPottsInput (tablesEncoding).encode
    Potts.numericPottsTables)

/-- The table parser, numeric construction, and serializer produce one
certified planar-input word under the challenge's Boolean bitization. -/
theorem pottsDirectPlaneInput_polytime_of_tablesMachine
    (htables : PottsDirectTablesMachine) :
    Nonempty (Turing.TM2ComputableInPolyTime
      encodePlanarPottsInput
      (planeInputBitEncoding Potts.rationalPottsPresentation).encode
      Potts.dartExpansionPlaneInput) := by
  obtain ⟨witness⟩ := TM2OutputSize.comp_polytime_witnesses
    htables pottsDirectNumericWordProgram.polytime
  exact ⟨{
    tm := witness.tm
    inputAlphabet := witness.inputAlphabet
    outputAlphabet := witness.outputAlphabet
    time := witness.time
    outputsFun input := by
      have hword := pottsDirectNumericWordProgram_run input
      have hbits :
          alphabetWordBitEncoding.encode
            (pottsDirectNumericWordProgram.run
              (Potts.numericPottsTables input)) =
          (planeInputBitEncoding
            Potts.rationalPottsPresentation).encode
              (Potts.dartExpansionPlaneInput input) := by
        exact congrArg encodeAlphabetWord hword
      simpa [Function.comp_def, hbits] using
        witness.outputsFun input
  }⟩

/-- Once the public source table parser exists, the full encoded one-query
generator has no further machine premise. -/
theorem pottsDirectQueryMachine_of_tablesMachine
    (htables : PottsDirectTablesMachine) :
    PottsDirectQueryMachine := by
  have hplane :=
    pottsDirectPlaneInput_polytime_of_tablesMachine htables
  have hsingle : Nonempty (Turing.TM2ComputableInPolyTime
      encodePlanarPottsInput
      (listBitEncoding
        (planeInputBitEncoding Potts.rationalPottsPresentation)).encode
      (fun input : PlanarPottsInput =>
        [Potts.dartExpansionPlaneInput input])) := by
    have h := TM2OutputSize.comp_polytime_witnesses
      hplane
      (singletonFramedList
        (planeInputBitEncoding Potts.rationalPottsPresentation)).polytime
    simpa [Function.comp_def] using h
  have hpublic := TM2OutputSize.comp_polytime_witnesses
    hsingle
    (framedListToStatementPolynomialTime
      (planeInputBitEncoding Potts.rationalPottsPresentation)
      (encodePlaneInput Potts.rationalPottsPresentation)
      (fun _ => rfl))
  simpa [PottsDirectQueryMachine, Function.comp_def] using hpublic

/-- The remaining concrete Potts work is exactly parsing the two public
successor tables. All later machine and reduction stages are discharged. -/
theorem rationalPotts_isSharpPHard_of_tablesMachine
    (hanchor : PlanarThreeColouringsSharpPComplete)
    (htables : PottsDirectTablesMachine) :
    IsSharpPHard Potts.rationalPottsPresentation :=
  rationalPotts_isSharpPHard_of_queryMachine hanchor
    (pottsDirectQueryMachine_of_tablesMachine htables)

end Undec.Core.Holant.Bridge
