module

public import Undec.Core.Holant.Problem.PlanarPottsParallelSampleWordProgram
public import Undec.Core.Holant.Bridge.PottsTemperatureQueryMachine
public import Undec.Core.Holant.Complexity.Structured.UnaryBoundedConversion
public import Undec.Core.Holant.Complexity.Structured.PhysicalEncodingSize
public import Undec.Core.Holant.Complexity.Structured.OfPolytime
public import Undec.Core.Holant.Complexity.TM2.OutputSize
public import Undec.Core.Holant.Bridge.PublicPairUnpacker.Run

/-!
# Binary-index public source to parallel plane-map word

The sample index is binary on input. A unary budget extracted from the
physical source map word limits conversion to `3L+1`. Thus the total
machine is polynomial on malformed indices too, and it prints the
exact `k`-fold parallel map whenever `k` is in the word-sample range.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.Potts

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Bridge
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured

local notation "N" => natBitEncoding
local notation "NL" => listBitEncoding N
local notation "Rows" => prodBitEncoding NL NL
local notation "U" => unaryNatBitEncoding
local notation "B" => alphabetWordBitEncoding
local notation "P" => pottsInputBitEncoding
local notation "Input" => prodBitEncoding P N

/-- Standard-TM2 parsing of the official map word into its two framed
numeric tables, with the input word supplied in three-bit form. -/
noncomputable def parallelSourceRowsProgram :
    Program PlanarPottsInput (List ℕ × List ℕ) P Rows := by
  have hdecode : Nonempty (Turing.TM2ComputableInPolyTime
      (P).encode encodePlanarPottsInput
      (id : PlanarPottsInput → PlanarPottsInput)) :=
    ⟨AlphabetDecodeMachine.unbitizeInputWitness
      encodePlanarPottsInput encodePlanarPottsInput_injective⟩
  have hparsed := TM2OutputSize.comp_polytime_witnesses
    hdecode ⟨pottsSourceTablesWitness⟩
  have hmachine : Nonempty (Turing.TM2ComputableInPolyTime
      (P).encode (Rows).encode numericPottsTables) := by
    simpa [Function.comp_def] using hparsed
  exact Program.ofPolytime P Rows numericPottsTables hmachine

@[simp] theorem parallelSourceRowsProgram_run
    (input : PlanarPottsInput) :
    parallelSourceRowsProgram.run input =
      numericPottsTables input := rfl

/-- The source map's actual three-bit representation pays for one
unary marker per bit, plus the final sample slot. -/
local notation "parallelSampleBoundProgram" =>
  Program.comp successorUnary (physicalEncodingSizeUnary P)

@[simp] private theorem parallelSampleBoundProgram_run
    (input : PlanarPottsInput) :
    (parallelSampleBoundProgram).run input =
      3 * (encodePlanarPottsInput input).length + 1 := by
  simp [pottsInputBitEncoding]

/-- Convert a binary sample index to a unary copy count, clamping an
oversized index to the source-paid word-sample bound. -/
local notation "parallelSampleCountProgram" =>
  Program.comp boundedBinaryToUnary
    (Program.fanout (projectSecond P N)
      (Program.comp parallelSampleBoundProgram (projectFirst P N)))

@[simp] private theorem parallelSampleCountProgram_run
    (input : PlanarPottsInput) (k : ℕ) :
    (parallelSampleCountProgram).run (input, k) =
      min k (3 * (encodePlanarPottsInput input).length + 1) := by
  simp

/-- Standard-TM2 public word writer from the framed public map and a
binary interpolation index. Its total run clamps an oversized index. -/
noncomputable def parallelSamplePublicWordProgram :
    Program (PlanarPottsInput × ℕ) (List Alphabet) Input B := by
  let source : Program _ PlanarPottsInput Input P := projectFirst P N
  let rows := parallelSourceRowsProgram.comp source
  exact parallelAllWordProgram.comp
    (Program.fanout parallelSampleCountProgram rows)

/-- Exact semantic output, including the specified behavior for an
index outside the source-paid interpolation schedule. -/
theorem parallelSamplePublicWordProgram_run
    (input : PlanarPottsInput) (k : ℕ) :
    parallelSamplePublicWordProgram.run (input, k) =
      encodePlanarPottsInput
        (parallelThickenAllPlanarPottsInput input
          (min k (3 * (encodePlanarPottsInput input).length + 1))) := by
  change parallelAllWordProgram.run
    ((parallelSampleCountProgram).run (input, k),
      parallelSourceRowsProgram.run input) = _
  rw [parallelSampleCountProgram_run,
    parallelSourceRowsProgram_run,
    parallelAllWordProgram_correct]

/-- On any sample index in the word-sample range, the physical
machine prints precisely that many additional parallel copies. -/
theorem parallelSamplePublicWordProgram_correct
    (input : PlanarPottsInput) (k : ℕ)
    (hk : k ≤ 3 * (encodePlanarPottsInput input).length + 1) :
    parallelSamplePublicWordProgram.run (input, k) =
      encodePlanarPottsInput
        (parallelThickenAllPlanarPottsInput input k) := by
  rw [parallelSamplePublicWordProgram_run, min_eq_left hk]

private noncomputable def parallelTemperaturePairUnpackWitness :
    Turing.TM2ComputableInPolyTime
      encodePottsTemperatureInput
      (prodBitEncoding bitizedNaturalEncoding P).encode
      (fun pair : PlanarPottsInput × ℕ => (pair.2, pair.1)) := by
  let base := PublicPairUnpacker.pairPolytimeWitness
    encodeNat encodePlanarPottsInput
    encodeNat_injective encodePlanarPottsInput_injective
    (by
      intro n symbol hmem
      obtain ⟨bit, _, rfl⟩ := List.mem_map.mp hmem
      cases bit <;> decide)
  exact {
    tm := base.tm
    inputAlphabet := base.inputAlphabet
    outputAlphabet := base.outputAlphabet
    time := base.time
    outputsFun pair := by
      simpa [encodePottsTemperatureInput] using
        base.outputsFun (pair.2, pair.1)
  }

private noncomputable def parallelTemperaturePairToInput :
    Program (ℕ × PlanarPottsInput) (PlanarPottsInput × ℕ)
      (prodBitEncoding bitizedNaturalEncoding P) Input :=
  (swapProduct N P).comp
    (bitizedNaturalToCanonical.parallel (Program.identity P))

@[simp] private theorem parallelTemperaturePairToInput_run
    (k : ℕ) (input : PlanarPottsInput) :
    parallelTemperaturePairToInput.run (k, input) = (input, k) :=
  rfl

set_option maxHeartbeats 1000000 in
/-- A genuine standard-TM2 machine transforms the actual public
temperature-query pair word into the exact official parallel-map word.
For oversized indices it uses the source-paid clamp displayed here. -/
theorem parallelSample_public_polytime :
    Nonempty (Turing.TM2ComputableInPolyTime
      encodePottsTemperatureInput
      (id : List Alphabet → List Alphabet)
      (fun pair : PlanarPottsInput × ℕ =>
        encodePlanarPottsInput
          (parallelThickenAllPlanarPottsInput pair.1
            (min pair.2
              (3 * (encodePlanarPottsInput pair.1).length + 1))))) := by
  have hparsed := TM2OutputSize.comp_polytime_witnesses
    ⟨parallelTemperaturePairUnpackWitness⟩
    parallelTemperaturePairToInput.polytime
  have hcore := TM2OutputSize.comp_polytime_witnesses
    hparsed parallelSamplePublicWordProgram.polytime
  have hpublic := TM2OutputSize.comp_polytime_witnesses
    hcore ⟨AlphabetDecodeMachine.unbitizeAnyWitness id⟩
  simpa only [Function.comp_def, id_eq,
    parallelTemperaturePairToInput_run,
    parallelSamplePublicWordProgram_run] using hpublic

end Undec.Core.Holant.Problem.Potts
