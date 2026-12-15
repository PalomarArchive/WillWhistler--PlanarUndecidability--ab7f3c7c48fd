module

public import Undec.Core.Holant.Problem.PlanarPottsPolynomial
public import Undec.Core.Holant.Bridge.ChallengeFramedEncoding
public import Undec.Core.Holant.Bridge.ChallengeNaturalListSerializer
public import Undec.Core.Holant.Bridge.ChallengeRecoveryPairMachine.Run
public import Undec.Core.Holant.Bridge.ChallengeGenericListAdapters
public import Undec.Core.Holant.Bridge.ChallengeAlphabetMachine
public import Undec.Core.Holant.Complexity.Structured.FramedListPrefixRange
public import Undec.Core.Holant.Complexity.Structured.RetainedWordRow
public import Undec.Core.Holant.Complexity.Structured.OfPolytime
public import Undec.Core.Holant.Complexity.TM2.BitListFramer
public import Undec.Core.Holant.Complexity.TM2.OutputSize

/-!
# Input-paid Potts interpolation queries

The map's public word itself pays for the number of samples. A finite
machine frames each of its physical bits; the generic list enumerator
creates one natural index per frame and one final index. The retained-row
host then pairs each index with the unchanged planar map. The exact
algebraic reduction lives in `PlanarPottsPolynomial`.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Problem
open Undec.Core.Holant.Statement
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured

/-- Three-bit Boolean representation of the anchor's injective public
map word. -/
noncomputable abbrev pottsInputBitEncoding :
    BitEncoding PlanarPottsInput :=
  bitizedEncoding encodePlanarPottsInput
    encodePlanarPottsInput_injective

/-- Reinterpret the complete encoded map as a raw Boolean word. This is
an exact representation transport of the identity TM2. -/
noncomputable def pottsInputWordProgram :
    Program PlanarPottsInput (List Bool)
      pottsInputBitEncoding bitstringEncoding :=
  Program.ofPolytime pottsInputBitEncoding bitstringEncoding
    (fun input => pottsInputBitEncoding.encode input) (by
      apply PolytimeComputable.transport_encoding
        (inputMap := fun input : PlanarPottsInput =>
          pottsInputBitEncoding.encode input)
        (function := fun input : PlanarPottsInput =>
          pottsInputBitEncoding.encode input)
        (raw := identity_polytime bitstringEncoding)
      · intro input
        rfl
      · intro input
        rfl)

@[simp] theorem pottsInputWordProgram_run
    (input : PlanarPottsInput) :
    pottsInputWordProgram.run input =
      pottsInputBitEncoding.encode input :=
  rfl

/-- Frame the raw input bits with one physical list entry per bit. -/
noncomputable def pottsBitFramer :
    Program (List Bool) (List Bool)
      bitstringEncoding
      (listBitEncoding boolBitEncoding) :=
  Program.ofPolytime bitstringEncoding
    (listBitEncoding boolBitEncoding) id
    TM2BitListFramer.polytime

/-- Consecutive nonnegative sample weights through the map-word bit
length. No arithmetic value controls the number of emitted frames. -/
noncomputable def pottsWordSampleIndices :
    Program PlanarPottsInput (List ℕ)
      pottsInputBitEncoding
      (listBitEncoding natBitEncoding) :=
  (framedRangeSucc boolBitEncoding).comp
    (pottsBitFramer.comp pottsInputWordProgram)

@[simp] theorem pottsWordSampleIndices_run
    (input : PlanarPottsInput) :
    pottsWordSampleIndices.run input =
      List.range (planarPottsWordSampleCount input) := by
  simp [pottsWordSampleIndices, pottsBitFramer,
    planarPottsWordSampleCount, pottsInputBitEncoding]

/-- Pair every generated weight with the unchanged certified plane map.
The result is a framed list under the canonical Boolean product encoding. -/
noncomputable def pottsWordQueryProgram :
    Program PlanarPottsInput (List (PlanarPottsInput × ℕ))
      pottsInputBitEncoding
      (listBitEncoding
        (prodBitEncoding pottsInputBitEncoding natBitEncoding)) :=
  (retainedWordRow
      (Program.identity
        (prodBitEncoding pottsInputBitEncoding natBitEncoding))).comp
    ((Program.identity pottsInputBitEncoding).fanout
      pottsWordSampleIndices)

theorem pottsWordQueryProgram_run
    (input : PlanarPottsInput) :
    pottsWordQueryProgram.run input =
      (planarThreeColouringToNaturalPottsTemperatureWord.queries input) := by
  simp only [pottsWordQueryProgram, Program.comp_run,
    Program.fanout_run, Program.identity_run,
    retainedWordRow_run, pottsWordSampleIndices_run]
  change (List.range (planarPottsWordSampleCount input)).map
      (fun index => (input, index)) =
    List.ofFn (fun index : Fin (planarPottsWordSampleCount input) =>
      (input, index.val))
  rw [List.ofFn_eq_map,
    ← List.map_coe_finRange_eq_range]
  rw [List.map_map]
  rfl

/-- Public temperature-query word, with the comma-free natural weight
first and the complete wrapped planar map second. -/
def encodePottsTemperatureInput
    (query : PlanarPottsInput × ℕ) : List Alphabet :=
  encodePair encodeNat encodePlanarPottsInput
    (query.2, query.1)

theorem encodePottsTemperatureInput_injective :
    Function.Injective encodePottsTemperatureInput := by
  rintro ⟨first, weight⟩ ⟨second, otherWeight⟩ h
  have hpair :
      (weight, first) = (otherWeight, second) :=
    encodePair_injective_of_noComma
      encodeNat encodePlanarPottsInput
      encodeNat_injective encodePlanarPottsInput_injective
      (by intro n; simp [encodeNat]) h
  exact Prod.ext (congrArg Prod.snd hpair)
    (congrArg Prod.fst hpair)

noncomputable abbrev pottsTemperatureBitEncoding :
    BitEncoding (PlanarPottsInput × ℕ) :=
  bitizedEncoding encodePottsTemperatureInput
    encodePottsTemperatureInput_injective

/-- Insert the exact public pair punctuation after converting the weight
to its three-bit alphabet representation. -/
private noncomputable def pottsTemperaturePairProgram :
    Program (PlanarPottsInput × ℕ) (PlanarPottsInput × ℕ)
      (prodBitEncoding pottsInputBitEncoding natBitEncoding)
      pottsTemperatureBitEncoding := by
  let converted :=
    (naturalToBitizedProgram.mapFirst pottsInputBitEncoding).comp
      (swapProduct pottsInputBitEncoding natBitEncoding)
  have hpair : PolytimeComputable
      (prodBitEncoding bitizedNaturalEncoding
        pottsInputBitEncoding)
      pottsTemperatureBitEncoding
      (fun pair : ℕ × PlanarPottsInput => (pair.2, pair.1)) := by
    exact ⟨{
      tm := RecoveryPairMachine.pairWitness.tm
      inputAlphabet := RecoveryPairMachine.pairWitness.inputAlphabet
      outputAlphabet := RecoveryPairMachine.pairWitness.outputAlphabet
      time := RecoveryPairMachine.pairWitness.time
      outputsFun pair := by
        have h := RecoveryPairMachine.pairWitness.outputsFun
          (encodeNat pair.1, encodePlanarPottsInput pair.2)
        simpa [pottsTemperatureBitEncoding,
          pottsInputBitEncoding, bitizedNaturalEncoding,
          bitizedEncoding_encode, prodBitEncoding_encode,
          encodePottsTemperatureInput,
          encodePair, id] using h
    }⟩
  exact (Program.ofPolytime _ _ _ hpair).comp converted

private theorem pottsTemperaturePairProgram_run
    (input : PlanarPottsInput) (weight : ℕ) :
    pottsTemperaturePairProgram.run (input, weight) =
      (input, weight) :=
  rfl

/-- The full ordered query list in framed three-bit public words. -/
@[no_expose]
noncomputable def pottsWordQueryBitizedProgram :
    Program PlanarPottsInput (List (PlanarPottsInput × ℕ))
      pottsInputBitEncoding
      (listBitEncoding pottsTemperatureBitEncoding) :=
  (mapFramedList pottsTemperaturePairProgram).comp
    pottsWordQueryProgram

theorem pottsWordQueryBitizedProgram_run
    (input : PlanarPottsInput) :
    pottsWordQueryBitizedProgram.run input =
      (planarThreeColouringToNaturalPottsTemperatureWord.queries input) := by
  rw [pottsWordQueryBitizedProgram,
    Program.comp_run, mapFramedList_run,
    pottsWordQueryProgram_run]
  change (planarThreeColouringToNaturalPottsTemperatureWord.queries
    input).map id = _
  exact List.map_id _

/-- A standard polynomial-time TM2 computes the complete public list of
temperature queries from the named source's public map word. -/
theorem pottsWordQueries_public_polytime :
    Nonempty (Turing.TM2ComputableInPolyTime
      encodePlanarPottsInput
      (encodeList encodePottsTemperatureInput)
      planarThreeColouringToNaturalPottsTemperatureWord.queries) := by
  have hbitized : Nonempty (Turing.TM2ComputableInPolyTime
      encodePlanarPottsInput
      (listBitEncoding pottsTemperatureBitEncoding).encode
      planarThreeColouringToNaturalPottsTemperatureWord.queries) := by
    have h := TM2OutputSize.comp_polytime_witnesses
      ⟨AlphabetMachine.bitizeOutputWitness
        encodePlanarPottsInput encodePlanarPottsInput_injective⟩
      pottsWordQueryBitizedProgram.polytime
    obtain ⟨witness⟩ := h
    exact ⟨{
      tm := witness.tm
      inputAlphabet := witness.inputAlphabet
      outputAlphabet := witness.outputAlphabet
      time := witness.time
      outputsFun input := by
        simpa [Function.comp_def,
          pottsWordQueryBitizedProgram_run] using
          witness.outputsFun input
    }⟩
  have h := TM2OutputSize.comp_polytime_witnesses
    hbitized
    (framedListToStatementPolynomialTime
      pottsTemperatureBitEncoding
      encodePottsTemperatureInput (fun _ => rfl))
  simpa [Function.comp_def, id] using h

/-- The actual query machine supplies the public transcript bound. -/
theorem pottsWordQueries_public_lengthBound :
    ∃ bound : Polynomial ℕ, ∀ input : PlanarPottsInput,
      (encodeList encodePottsTemperatureInput
        (planarThreeColouringToNaturalPottsTemperatureWord.queries
          input)).length ≤
      bound.eval (encodePlanarPottsInput input).length := by
  obtain ⟨witness⟩ := pottsWordQueries_public_polytime
  exact ⟨Polynomial.X + witness.time *
      Polynomial.C (TM2OutputSize.machinePushBudget witness.tm),
    fun input => by
      simpa using TM2OutputSize.witness_output_length_le
        witness input⟩

/-- The corresponding ordered natural-answer list is bounded by the
explicit cubic polynomial proved for the spin sum. -/
theorem pottsWordAnswers_public_lengthBound :
    ∃ bound : Polynomial ℕ, ∀ input : PlanarPottsInput,
      (encodeList encodeNat
        ((planarThreeColouringToNaturalPottsTemperatureWord.queries
          input).map planarPottsTemperatureCount)).length ≤
      bound.eval (encodePlanarPottsInput input).length := by
  obtain ⟨bound, hbound⟩ :=
    planarPottsWordSampleAnswers_public_lengthBound
  refine ⟨bound, ?_⟩
  intro input
  simpa [planarPottsWordSampleAnswers,
    planarThreeColouringToNaturalPottsTemperatureWord,
    List.map_ofFn, Function.comp_def] using hbound input

end Undec.Core.Holant.Bridge
