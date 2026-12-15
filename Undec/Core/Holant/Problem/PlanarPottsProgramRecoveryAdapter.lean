module

public import Undec.Core.Holant.Problem.PlanarPottsSourceTableProgram
public import Undec.Core.Holant.Bridge.PottsTemperatureQueryMachine
public import Undec.Core.Holant.Bridge.ChallengeGenericListAdapters
public import Undec.Core.Holant.Bridge.ChallengeNaturalMachine
public import Undec.Core.Holant.Bridge.PublicPairUnpacker.Run
public import Undec.Core.Holant.Complexity.Structured.FramedListSingleton
public import Undec.Core.Holant.Complexity.Structured.FramedListSelect
public import Undec.Core.Holant.Reduction.ExactProgram

/-!
# A costed one-query adapter to the named planar Potts source

Any structured exact recovery reduction from a Boolean-word counting
source to certified planar maps supplies a genuine singleton finite-query
reduction. The query and recovery machines below use the public Γ′ words,
and their transcript bound is extracted from the constructed TM2 writer.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.PlanarPottsProgramRecoveryAdapter

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Bridge
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Reduction.Exact

local notation "N" => natBitEncoding
local notation "NL" => listBitEncoding N
local notation "S" => statementBitsBitEncoding
local notation "P" => pottsInputBitEncoding

/-- Convert the public three-bit form of `encodeBits` back to the
canonical raw Boolean-word representation used by counting sources. -/
noncomputable def sourceToRaw :
    Program (List Bool) (List Bool)
      S bitstringEncoding := by
  have hmachine : Nonempty
      (Turing.TM2ComputableInPolyTime
        (S).encode bitstringEncoding.encode
        (id : List Bool → List Bool)) := by
    have h := TM2OutputSize.comp_polytime_witnesses
      ⟨AlphabetDecodeMachine.unbitizeInputWitness
        encodeBits encodeBits_injective⟩
      ⟨decodeBitsPolytimeWitness⟩
    have hencode : bitstringEncoding.encode =
        (id : List Bool → List Bool) :=
      funext bitstringEncoding_encode
    rw [hencode]
    simpa [statementBitsBitEncoding,
      Function.comp_def] using h
  exact Program.ofPolytime S bitstringEncoding id hmachine

@[simp] theorem sourceToRaw_run (bits : List Bool) :
    sourceToRaw.run bits = bits := rfl

variable {source : List Bool → ℕ}

/-- The actual single compiled plane-map query, retaining its planarity
certificate in the semantic output type. -/
noncomputable def queriesProgram
    (reduction : ProgramRecovery bitstringEncoding P
      N N source planarThreeColouringCount) :
    Program (List Bool) (List PlanarPottsInput)
      S (listBitEncoding P) :=
  (singletonFramedList P).comp
    (reduction.transformProgram.comp sourceToRaw)

@[simp] theorem queriesProgram_run
    (reduction : ProgramRecovery bitstringEncoding P
      N N source planarThreeColouringCount)
    (bits : List Bool) :
    (queriesProgram reduction).run bits =
      [reduction.transformProgram.run bits] := by
  simp [queriesProgram]

/-- Recovery on a framed answer list selects its only expected answer
and calls the supplied structured recovery algorithm. It is total even
on an empty or longer list. -/
noncomputable def recoverProgram
    (reduction : ProgramRecovery bitstringEncoding P
      N N source planarThreeColouringCount) :
    Program (List Bool × List ℕ) ℕ
      (prodBitEncoding S NL) N := by
  let firstAnswer := (selectFramedListGetD N 0).comp
    ((constant (prodBitEncoding S NL) N 0).fanout (projectSecond S NL))
  exact reduction.recoverProgram.comp
    ((sourceToRaw.comp (projectFirst S NL)).fanout firstAnswer)

@[simp] theorem recoverProgram_run
    (reduction : ProgramRecovery bitstringEncoding P
      N N source planarThreeColouringCount)
    (bits : List Bool) (answers : List ℕ) :
    (recoverProgram reduction).run (bits, answers) =
      reduction.recoverProgram.run
        (bits, answers[0]?.getD 0) := by
  simp [recoverProgram]

private theorem encodeBits_noComma
    (bits : List Bool) (symbol : Alphabet)
    (hmem : symbol ∈ encodeBits bits) :
    symbol ≠ .comma := by
  obtain ⟨bit, _, rfl⟩ := List.mem_map.mp hmem
  cases bit <;> decide

/-- The singleton query list is printed in the exact official public
Potts-list encoding by a composed standard TM2. -/
theorem queries_publicPolytime
    (reduction : ProgramRecovery bitstringEncoding P
      N N source planarThreeColouringCount) :
    Nonempty (Turing.TM2ComputableInPolyTime
      encodeBits (encodeList encodePlanarPottsInput)
      (fun bits => [reduction.transformProgram.run bits])) := by
  have hbitized := TM2OutputSize.comp_polytime_witnesses
    ⟨AlphabetMachine.bitizeOutputWitness
      encodeBits encodeBits_injective⟩
    (queriesProgram reduction).polytime
  have hpublic := TM2OutputSize.comp_polytime_witnesses
    hbitized
    (framedListToStatementPolynomialTime
      P encodePlanarPottsInput (fun _ => rfl))
  simpa only [Function.comp_def, id_eq,
    queriesProgram_run] using hpublic

/-- The complete public recovery pair is parsed into a bitized source
word and a canonically framed natural answer list. -/
noncomputable def recoveryInputParser :
    Program (List Bool × List ℕ) (List Bool × List ℕ)
      (prodBitEncoding S bitizedNaturalListEncoding)
      (prodBitEncoding S NL) :=
  (Program.identity S).parallel
    Potts.bitizedNaturalListToFramed

@[simp] theorem recoveryInputParser_run
    (bits : List Bool) (answers : List ℕ) :
    recoveryInputParser.run (bits, answers) =
      (bits, answers) := rfl

/-- Literal Γ′ recovery-pair input and natural-number output, with
the source and answer-list parsing performed by actual TM2 machines. -/
theorem recovery_publicPolytime
    (reduction : ProgramRecovery bitstringEncoding P
      N N source planarThreeColouringCount) :
    Nonempty (Turing.TM2ComputableInPolyTime
      encodePottsRecoveryInput encodeNat
      (fun pair => reduction.recoverProgram.run
        (pair.1, pair.2[0]?.getD 0))) := by
  have hpair : Nonempty
      (Turing.TM2ComputableInPolyTime
        encodePottsRecoveryInput
        (prodBitEncoding S
          bitizedNaturalListEncoding).encode
        (id : List Bool × List ℕ → List Bool × List ℕ)) := by
    exact ⟨PublicPairUnpacker.pairPolytimeWitness
      encodeBits (encodeList encodeNat)
      encodeBits_injective encodeNatList_injective
      encodeBits_noComma⟩
  have hframed := TM2OutputSize.comp_polytime_witnesses
    hpair recoveryInputParser.polytime
  have hcore := TM2OutputSize.comp_polytime_witnesses
    hframed (recoverProgram reduction).polytime
  have hpublic := TM2OutputSize.comp_polytime_witnesses
    hcore ⟨naturalToStatementPolytimeWitness⟩
  have hrun :
      (fun pair => (recoverProgram reduction).run
        (recoveryInputParser.run pair)) =
      (fun pair => reduction.recoverProgram.run
        (pair.1, pair.2[0]?.getD 0)) := by
    funext pair
    rcases pair with ⟨bits, answers⟩
    simp
  simpa only [Function.comp_def, id_eq, hrun] using hpublic

/-- A costed `ProgramRecovery` yields all fields of the named finite-query
source reduction. The official query transcript bound follows from the
constructed public machine's push budget. -/
noncomputable def finiteQuery
    (reduction : ProgramRecovery bitstringEncoding P
      N N source planarThreeColouringCount) :
    PlanarPottsFiniteQuery source where
  queries bits := [reduction.transformProgram.run bits]
  recover bits answers := reduction.recoverProgram.run
    (bits, answers[0]?.getD 0)
  correct bits := by
    simpa using reduction.correct bits
  queriesPolynomialTime := queries_publicPolytime reduction
  recoveryPolynomialTime := recovery_publicPolytime reduction
  queryLengthBound := by
    obtain ⟨witness⟩ := queries_publicPolytime reduction
    refine ⟨Polynomial.X + witness.time *
      Polynomial.C (TM2OutputSize.machinePushBudget witness.tm), ?_⟩
    intro bits
    simpa using TM2OutputSize.witness_output_length_le
      witness bits

end Undec.Core.Holant.Problem.PlanarPottsProgramRecoveryAdapter
