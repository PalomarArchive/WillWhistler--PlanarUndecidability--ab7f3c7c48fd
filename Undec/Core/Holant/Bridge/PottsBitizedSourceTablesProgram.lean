module

public import Undec.Core.Holant.Problem.PlanarPottsSourceTableProgram
public import Undec.Core.Holant.Bridge.PottsTemperatureQueryMachine
public import Undec.Core.Holant.Bridge.ChallengeAlphabetDecodeMachine
public import Undec.Core.Holant.Complexity.Structured.OfPolytime
public import Undec.Core.Holant.Complexity.TM2.OutputSize

/-!
# Public Potts word parser with a bitized input

The source-table parser reads the official statement-alphabet word. This
module pays for converting its canonical bit encoding back to that word,
then exposes the resulting framed numeric rotation and pairing tables as
a reusable standard TM2 program.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Problem
open Undec.Core.Holant.Problem.Potts
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured

local notation "Tables" =>
  (prodBitEncoding (listBitEncoding natBitEncoding)
    (listBitEncoding natBitEncoding))

/-- Convert the exact three-bit public source word to the source's two
ordinary numeric successor tables. -/
noncomputable def pottsBitizedSourceTablesProgram :
    Program PlanarPottsInput (List ℕ × List ℕ)
      pottsInputBitEncoding Tables := by
  have hdecode : Nonempty (Turing.TM2ComputableInPolyTime
      pottsInputBitEncoding.encode encodePlanarPottsInput
      (id : PlanarPottsInput → PlanarPottsInput)) := by
    exact ⟨AlphabetDecodeMachine.unbitizeInputWitness
      encodePlanarPottsInput encodePlanarPottsInput_injective⟩
  have htables := TM2OutputSize.comp_polytime_witnesses
    hdecode ⟨pottsSourceTablesWitness⟩
  have hpoly : PolytimeComputable
      pottsInputBitEncoding Tables numericPottsTables := by
    change Nonempty (Turing.TM2ComputableInPolyTime
      pottsInputBitEncoding.encode (Tables).encode numericPottsTables)
    simpa only [Function.comp_def, id_eq] using htables
  exact Program.ofPolytime pottsInputBitEncoding Tables
    numericPottsTables hpoly

@[simp] theorem pottsBitizedSourceTablesProgram_run
    (input : PlanarPottsInput) :
    pottsBitizedSourceTablesProgram.run input =
      numericPottsTables input := rfl

end Undec.Core.Holant.Bridge
