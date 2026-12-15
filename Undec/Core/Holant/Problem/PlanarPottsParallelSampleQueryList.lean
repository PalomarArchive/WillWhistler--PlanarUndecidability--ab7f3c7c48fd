module

public import Undec.Core.Holant.Problem.PlanarPottsParallelSamplePublicMachine
public import Undec.Core.Holant.Bridge.ChallengeGenericListAdapters
public import Undec.Core.Holant.Complexity.Structured.FramedListMap

/-!
# Input-paid list of fixed-scalar parallel queries

The existing public-word sample-index machine supplies the list
frames. The element program turns each binary index into a certified
parallel plane map with an exact public word. The value theorem relates
the whole query row to the fixed-scalar interpolation nodes.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.Potts

set_option maxHeartbeats 1000000

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Bridge
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured

local notation "N" => natBitEncoding
local notation "B" => alphabetWordBitEncoding
local notation "P" => pottsInputBitEncoding
local notation "Input" => prodBitEncoding P N

/-- The bitized official output word is already the bit encoding of
the certified output map. Retype the same physical machine accordingly. -/
noncomputable def parallelSampleMapProgram :
    Program (PlanarPottsInput × ℕ) PlanarPottsInput Input P := by
  let parallelClampedSampleMap (pair : PlanarPottsInput × ℕ) : PlanarPottsInput :=
    parallelThickenAllPlanarPottsInput pair.1
      (min pair.2 (3 * (encodePlanarPottsInput pair.1).length + 1))
  let machine := Classical.choice parallelSamplePublicWordProgram.polytime
  have hencode (pair : PlanarPottsInput × ℕ) :
      (P).encode (parallelClampedSampleMap pair) =
        (B).encode (parallelSamplePublicWordProgram.run pair) := by
    rcases pair with ⟨input, k⟩
    rw [parallelSamplePublicWordProgram_run]
    rfl
  have hmachine : Nonempty (Turing.TM2ComputableInPolyTime
      (Input).encode (P).encode parallelClampedSampleMap) := by
    refine ⟨{
      tm := machine.tm
      inputAlphabet := machine.inputAlphabet
      outputAlphabet := machine.outputAlphabet
      time := machine.time
      outputsFun pair := ?_
    }⟩
    rw [hencode]
    exact machine.outputsFun pair
  exact Program.ofPolytime Input P parallelClampedSampleMap hmachine

@[simp] theorem parallelSampleMapProgram_run
    (input : PlanarPottsInput) (k : ℕ) :
    parallelSampleMapProgram.run (input, k) =
      parallelThickenAllPlanarPottsInput input
        (min k (3 * (encodePlanarPottsInput input).length + 1)) :=
  rfl

/-- Standard-TM2 query row, with one source-paid frame per public-word
interpolation index. -/
noncomputable def parallelSampleQueryListProgram :
    Program PlanarPottsInput (List PlanarPottsInput)
      P (listBitEncoding P) :=
  (mapFramedList parallelSampleMapProgram).comp
    pottsWordQueryProgram

/-- Every index emitted by the source-paid row is inside the clamp,
so its `i`th map has exactly `i` additional copies per original edge. -/
theorem parallelSampleQueryListProgram_run
    (input : PlanarPottsInput) :
    parallelSampleQueryListProgram.run input =
      List.ofFn (fun index : Fin (planarPottsWordSampleCount input) =>
        parallelThickenAllPlanarPottsInput input index.val) := by
  simp only [parallelSampleQueryListProgram, Program.comp_run,
    mapFramedList_run, pottsWordQueryProgram_run]
  change (List.ofFn (fun index : Fin
      (planarPottsWordSampleCount input) =>
        (input, index.val))).map parallelSampleMapProgram.run = _
  rw [List.map_ofFn]
  congr 1
  funext index
  change parallelSampleMapProgram.run (input, index.val) = _
  rw [parallelSampleMapProgram_run]
  change parallelThickenAllPlanarPottsInput input
      (min index.val (planarPottsWordSampleCount input)) = _
  rw [min_eq_left (Nat.le_of_lt index.isLt)]

/-- The values of the complete public query row are exactly the
fixed-scalar parallel interpolation values. This requires only a
commutative ring and includes loops and bridges. -/
theorem parallelSampleQueryList_values
    (K : Type*) [CommRing K] (q : ℕ) (v : K)
    (input : PlanarPottsInput) :
    (parallelSampleQueryListProgram.run input).map
        (planarPottsQPointValue K q v) =
      List.ofFn (fun index : Fin (planarPottsWordSampleCount input) =>
        planarPottsQPointValue K q
          ((1 + v) ^ (index.val + 1) - 1) input) := by
  rw [parallelSampleQueryListProgram_run]
  rw [List.map_ofFn]
  congr 1
  funext index
  exact planarPottsQPointValue_parallelThickenAll K q v input index.val

/-- The official list word for the entire input-paid sample row has
an explicit quintic source-word bound. -/
theorem parallelSampleQueryList_publicWord_length_le
    (input : PlanarPottsInput) :
    (encodeList encodePlanarPottsInput
      (parallelSampleQueryListProgram.run input)).length ≤
        2 + (3 * (encodePlanarPottsInput input).length + 1) *
          (18 * ((encodePlanarPottsInput input).length + 1) ^ 4 + 5) := by
  let L := (encodePlanarPottsInput input).length
  let queries := parallelSampleQueryListProgram.run input
  let M := 18 * (L + 1) ^ 4 + 5
  have hentry : ∀ query ∈ queries,
      1 + (encodePlanarPottsInput query).length ≤ M := by
    intro query hquery
    change query ∈ parallelSampleQueryListProgram.run input at hquery
    rw [parallelSampleQueryListProgram_run] at hquery
    obtain ⟨index, rfl⟩ := List.mem_ofFn.mp hquery
    have hk : index.val ≤ 3 * L + 1 := by
      have hi := index.isLt
      dsimp [planarPottsWordSampleCount, L] at hi
      omega
    have hword := parallelAll_sample_publicWord_length_le
      input index.val hk
    dsimp [M, L]
    omega
  have hsum := List.sum_le_length_nsmul
    (queries.map fun query =>
      1 + (encodePlanarPottsInput query).length) M (by
      intro value hvalue
      obtain ⟨query, hquery, rfl⟩ := List.mem_map.mp hvalue
      exact hentry query hquery)
  have hsum' :
      (queries.map fun query =>
        1 + (encodePlanarPottsInput query).length).sum ≤
      queries.length * M := by
    simpa [nsmul_eq_mul, Nat.mul_comm] using hsum
  have hlength : queries.length = 3 * L + 1 := by
    change (parallelSampleQueryListProgram.run input).length = 3 * L + 1
    rw [parallelSampleQueryListProgram_run]
    simp [planarPottsWordSampleCount, L]
  rw [encodeList_length]
  rw [hlength] at hsum'
  change 2 + (queries.map fun query =>
      1 + (encodePlanarPottsInput query).length).sum ≤
        2 + (3 * L + 1) * M
  omega

/-- The full official list of certified query-map words is printed
in polynomial time from the one official source-map word. -/
theorem parallelSampleQueries_public_polytime :
    Nonempty (Turing.TM2ComputableInPolyTime
      encodePlanarPottsInput
      (encodeList encodePlanarPottsInput)
      (fun input : PlanarPottsInput =>
        List.ofFn (fun index : Fin (planarPottsWordSampleCount input) =>
          parallelThickenAllPlanarPottsInput input index.val))) := by
  have hbitized := TM2OutputSize.comp_polytime_witnesses
    ⟨AlphabetMachine.bitizeOutputWitness
      encodePlanarPottsInput encodePlanarPottsInput_injective⟩
    parallelSampleQueryListProgram.polytime
  have hpublic := TM2OutputSize.comp_polytime_witnesses
    hbitized
    (framedListToStatementPolynomialTime P
      encodePlanarPottsInput (by intro; rfl))
  have hfun : parallelSampleQueryListProgram.run =
      (fun input : PlanarPottsInput =>
        List.ofFn (fun index : Fin (planarPottsWordSampleCount input) =>
          parallelThickenAllPlanarPottsInput input index.val)) := by
    funext input
    exact parallelSampleQueryListProgram_run input
  simpa only [Function.comp_def, id_eq, hfun] using hpublic

end Undec.Core.Holant.Problem.Potts
