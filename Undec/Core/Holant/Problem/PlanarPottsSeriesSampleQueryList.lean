module

public import Undec.Core.Holant.Problem.PlanarPottsSeriesSamplePublicMachine
public import Undec.Core.Holant.Problem.PlanarPottsSeriesFactorNormalization
public import Undec.Core.Holant.Bridge.ChallengeGenericListAdapters
public import Undec.Core.Holant.Complexity.Structured.FramedListMap

/-!
# Source-paid row of official fixed-scalar series queries

Each sample index is physically converted to a unary path-extension
count and printed as a certified plane map. The value row is the
generic series interpolation row, with its normalization factor
retained explicitly.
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

/-- The physical public-word machine retyped as a program returning
a certified plane map. The bit output is byte-for-byte its encoding. -/
noncomputable def seriesSampleMapProgram :
    Program (PlanarPottsInput × ℕ) PlanarPottsInput Input P := by
  let seriesClampedSampleMap (pair : PlanarPottsInput × ℕ) : PlanarPottsInput :=
    seriesSubdivideAllPlanarPottsInput pair.1
      (min pair.2 (3 * (encodePlanarPottsInput pair.1).length + 1))
  let machine := Classical.choice seriesSamplePublicWordProgram.polytime
  have hencode (pair : PlanarPottsInput × ℕ) :
      (P).encode (seriesClampedSampleMap pair) =
        (B).encode (seriesSamplePublicWordProgram.run pair) := by
    rcases pair with ⟨input, k⟩
    rw [seriesSamplePublicWordProgram_run]
    rfl
  have hmachine : Nonempty (Turing.TM2ComputableInPolyTime
      (Input).encode (P).encode seriesClampedSampleMap) := by
    refine ⟨{
      tm := machine.tm
      inputAlphabet := machine.inputAlphabet
      outputAlphabet := machine.outputAlphabet
      time := machine.time
      outputsFun pair := ?_
    }⟩
    rw [hencode]
    exact machine.outputsFun pair
  exact Program.ofPolytime Input P seriesClampedSampleMap hmachine

@[simp] theorem seriesSampleMapProgram_run
    (input : PlanarPottsInput) (k : ℕ) :
    seriesSampleMapProgram.run (input, k) =
      seriesSubdivideAllPlanarPottsInput input
        (min k (3 * (encodePlanarPottsInput input).length + 1)) := rfl

/-- Standard-TM2 list of all certified series query maps on the
source-paid interpolation index row. -/
noncomputable def seriesSampleQueryListProgram :
    Program PlanarPottsInput (List PlanarPottsInput)
      P (listBitEncoding P) :=
  (mapFramedList seriesSampleMapProgram).comp
    pottsWordQueryProgram

theorem seriesSampleQueryListProgram_run
    (input : PlanarPottsInput) :
    seriesSampleQueryListProgram.run input =
      List.ofFn (fun index : Fin (planarPottsWordSampleCount input) =>
        seriesSubdivideAllPlanarPottsInput input index.val) := by
  simp only [seriesSampleQueryListProgram, Program.comp_run,
    mapFramedList_run, pottsWordQueryProgram_run]
  change (List.ofFn (fun index : Fin
      (planarPottsWordSampleCount input) =>
        (input, index.val))).map seriesSampleMapProgram.run = _
  rw [List.map_ofFn]
  congr 1
  funext index
  change seriesSampleMapProgram.run (input, index.val) = _
  rw [seriesSampleMapProgram_run]
  change seriesSubdivideAllPlanarPottsInput input
      (min index.val (planarPottsWordSampleCount input)) = _
  rw [min_eq_left (Nat.le_of_lt index.isLt)]

/-- The entire public query row has the exact fixed-scalar series
point values, including the `k=0` direct-edge sample. -/
theorem seriesSampleQueryList_values
    (K : Type*) [CommRing K] (q : ℕ) (v : K)
    (input : PlanarPottsInput) :
    (seriesSampleQueryListProgram.run input).map
        (planarPottsQPointValue K q v) =
      List.ofFn (fun index : Fin (planarPottsWordSampleCount input) =>
        planarPottsQPointValue K q v
          (seriesSubdivideAllPlanarPottsInput input index.val)) := by
  rw [seriesSampleQueryListProgram_run, List.map_ofFn]
  rfl

/-- At a generic non-torsion series point, each official answer is
the original point at the corresponding distinct effective weight,
times the explicit nonzero per-edge factor. -/
theorem seriesSampleQueryList_values_normalized
    (K : Type*) [Field K] (q : ℕ) (v : K)
    (input : PlanarPottsInput)
    (hq : (q : K) ≠ 0) (hv : v ≠ 0)
    (hfinite : ¬ IsOfFinOrder (1 + (q : K) / v)) :
    (seriesSampleQueryListProgram.run input).map
        (planarPottsQPointValue K q v) =
      List.ofFn (fun index : Fin (planarPottsWordSampleCount input) =>
        (pottsScalarSeriesFactor (q : K) v (index.val + 1)) ^
          (planarPottsSortedEdgeRepresentatives input.val).length *
            planarPottsQPointValue K q
              (pottsScalarSeriesWeight (q : K) v
                (index.val + 1)) input) := by
  rw [seriesSampleQueryList_values]
  congr 1
  funext index
  exact planarPottsQPointValue_seriesOutput_normalized q v
    input index.val hq
      (pottsScalarSeriesFactor_ne_zero_of_not_finite
        (q : K) v index.val hq hv hfinite)

/-- Official framed list serialization of the whole query row is
quintic in the original public source-word length. -/
theorem seriesSampleQueryList_publicWord_length_le
    (input : PlanarPottsInput) :
    (encodeList encodePlanarPottsInput
      (seriesSampleQueryListProgram.run input)).length ≤
        2 + (3 * (encodePlanarPottsInput input).length + 1) *
          (200 * ((encodePlanarPottsInput input).length + 1) ^ 4 + 5) := by
  let L := (encodePlanarPottsInput input).length
  let queries := seriesSampleQueryListProgram.run input
  let M := 200 * (L + 1) ^ 4 + 5
  have hentry : ∀ query ∈ queries,
      1 + (encodePlanarPottsInput query).length ≤ M := by
    intro query hquery
    change query ∈ seriesSampleQueryListProgram.run input at hquery
    rw [seriesSampleQueryListProgram_run] at hquery
    obtain ⟨index, rfl⟩ := List.mem_ofFn.mp hquery
    have hk : index.val ≤ 3 * L + 1 := by
      have hi := index.isLt
      dsimp [planarPottsWordSampleCount, L] at hi
      omega
    have hword := seriesSample_publicWord_length_le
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
    change (seriesSampleQueryListProgram.run input).length = 3 * L + 1
    rw [seriesSampleQueryListProgram_run]
    simp [planarPottsWordSampleCount, L]
  rw [encodeList_length]
  rw [hlength] at hsum'
  change 2 + (queries.map fun query =>
      1 + (encodePlanarPottsInput query).length).sum ≤
        2 + (3 * L + 1) * M
  omega

/-- The list of certified public series query maps is printed by a
standard-TM2 machine in polynomial time from the source map word. -/
theorem seriesSampleQueries_public_polytime :
    Nonempty (Turing.TM2ComputableInPolyTime
      encodePlanarPottsInput
      (encodeList encodePlanarPottsInput)
      (fun input : PlanarPottsInput =>
        List.ofFn (fun index : Fin (planarPottsWordSampleCount input) =>
          seriesSubdivideAllPlanarPottsInput input index.val))) := by
  have hbitized := TM2OutputSize.comp_polytime_witnesses
    ⟨AlphabetMachine.bitizeOutputWitness
      encodePlanarPottsInput encodePlanarPottsInput_injective⟩
    seriesSampleQueryListProgram.polytime
  have hpublic := TM2OutputSize.comp_polytime_witnesses
    hbitized
    (framedListToStatementPolynomialTime P
      encodePlanarPottsInput (by intro; rfl))
  have hfun : seriesSampleQueryListProgram.run =
      (fun input : PlanarPottsInput =>
        List.ofFn (fun index : Fin (planarPottsWordSampleCount input) =>
          seriesSubdivideAllPlanarPottsInput input index.val)) := by
    funext input
    exact seriesSampleQueryListProgram_run input
  simpa only [Function.comp_def, id_eq, hfun] using hpublic

end Undec.Core.Holant.Problem.Potts
