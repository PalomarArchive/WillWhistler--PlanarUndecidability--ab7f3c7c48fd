module

public import Undec.Core.Holant.Problem.PlanarPottsRadialE5WordProgram
public import Undec.Core.Holant.Problem.PlanarPottsPendantWordSize
public import Mathlib.Tactic

/-!
# Explicit size bound for the E5 radial query word

The physical source word and unary width pay for the selective red
subdivision. The edge and dart formulas give an explicit polynomial
bound on the exact official output word.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Bridge
open Undec.Core.Holant.Complexity.Structured

local notation "U" => unaryNatBitEncoding
local notation "Source" =>
  prodBitEncoding pottsInputBitEncoding U

/-- The red-subdivided edge count is bounded by a degree-six
polynomial in source edge count plus width. -/
theorem pottsE5StretchedEdgeCount_le_sum_pow_six
    (k sourceEdges : ℕ) :
    pottsE5StretchedEdgeCount k sourceEdges ≤
      12 * (sourceEdges + k + 1) ^ 6 := by
  let s := sourceEdges + k + 1
  have hk : k ≤ s := by omega
  have hk1 : k + 1 ≤ s := by omega
  have hn : sourceEdges ≤ s := by omega
  have hblue : 4 * k ^ 2 * sourceEdges ≤ 4 * s ^ 3 := by
    calc
      _ ≤ 4 * s ^ 2 * s := by gcongr
      _ = 4 * s ^ 3 := by ring
  have hred : 2 * k * (k + 1) * sourceEdges ≤
      2 * s ^ 3 := by
    calc
      _ ≤ 2 * s * s * s := by gcongr
      _ = 2 * s ^ 3 := by ring
  have hpath : pottsE5RedPathLength k sourceEdges ≤
      4 * s ^ 3 := by
    unfold pottsE5RedPathLength
    calc
      _ ≤ 4 * s ^ 2 * s := by gcongr
      _ = 4 * s ^ 3 := by ring
  have hproduct := Nat.mul_le_mul hred hpath
  have hone : 1 ≤ s ^ 3 := by
    have hs : 0 < s := by dsimp [s]; omega
    have hpositive := pow_pos hs 3
    omega
  have hpow : s ^ 3 ≤ s ^ 6 := by
    calc
      s ^ 3 = s ^ 3 * 1 := by omega
      _ ≤ s ^ 3 * s ^ 3 := Nat.mul_le_mul_left _ hone
      _ = s ^ 6 := by ring
  have hproduct' :
      2 * k * (k + 1) * sourceEdges *
        pottsE5RedPathLength k sourceEdges ≤
      8 * s ^ 6 := by
    calc
      _ ≤ (2 * s ^ 3) * (4 * s ^ 3) := hproduct
      _ = 8 * s ^ 6 := by ring
  unfold pottsE5StretchedEdgeCount
  change 4 * k ^ 2 * sourceEdges +
    2 * k * (k + 1) * sourceEdges *
      pottsE5RedPathLength k sourceEdges ≤ 12 * s ^ 6
  omega

/-- Exact official output words are bounded by a degree-twelve
polynomial in source edge count plus width. -/
theorem radialSourceE5Word_length_le_edges_width
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k) :
    (radialSourceE5WordProgram.run (source, k)).length ≤
      1250 * (source.val.edgeCount + k + 1) ^ 12 + 4 := by
  rw [radialSourceE5WordProgram_correct source k hk]
  let s := source.val.edgeCount + k + 1
  let output := radialSourceE5Input source k hk
  have hword := encodePlanarPottsInput_length_le_dartCount output
  have hedge := pottsE5StretchedEdgeCount_le_sum_pow_six
    k source.val.edgeCount
  change pottsE5StretchedEdgeCount k source.val.edgeCount ≤
    12 * s ^ 6 at hedge
  have hdart : output.val.dartCount =
      2 * pottsE5StretchedEdgeCount k source.val.edgeCount := by
    rw [Undec.Core.Holant.Problem.MapCode.dartCount_eq_two_mul_edgeCount
      output.val output.property.1]
    rw [radialSourceE5Input_edgeCount]
  have hpow : 1 ≤ s ^ 6 := by
    have hs : 0 < s := by dsimp [s]; omega
    have hpositive := pow_pos hs 6
    omega
  have hbound : output.val.dartCount + 1 ≤
      25 * s ^ 6 := by
    rw [hdart]
    omega
  have hsq : (output.val.dartCount + 1) ^ 2 ≤
      (25 * s ^ 6) ^ 2 := by
    gcongr
  change (encodePlanarPottsInput output).length ≤
    1250 * s ^ 12 + 4
  calc
    (encodePlanarPottsInput output).length ≤
        2 * (output.val.dartCount + 1) ^ 2 + 4 := hword
    _ ≤ 2 * (25 * s ^ 6) ^ 2 + 4 := by omega
    _ = 1250 * s ^ 12 + 4 := by ring

/-- The official output word has an explicit polynomial bound in the
actual framed source map and unary width encoding. -/
theorem radialSourceE5Word_length_le_source_size
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k) :
    (radialSourceE5WordProgram.run (source, k)).length ≤
      5120000 * ((Source).size (source, k) + 1) ^ 12 + 4 := by
  let s := (Source).size (source, k)
  let L := (encodePlanarPottsInput source).length
  have hn : source.val.edgeCount ≤ L := by
    have hdart := dartCount_le_encodePlanarPottsInput_length source
    rw [Undec.Core.Holant.Problem.MapCode.dartCount_eq_two_mul_edgeCount
      source.val source.property.1] at hdart
    exact Nat.le_trans (by omega : source.val.edgeCount ≤
      2 * source.val.edgeCount) hdart
  have hL : L ≤ s := by
    simp only [s, prodBitEncoding_size,
      pottsInputBitEncoding, bitizedEncoding_size]
    omega
  have hwidthSize : k ≤ s := by
    have hsize := value_le_unaryNatBitEncoding_size k
    have hle : (U).size k ≤ s := by
      simp only [s, prodBitEncoding_size]
      omega
    exact hsize.trans hle
  have hsum : source.val.edgeCount + k + 1 ≤
      2 * (s + 1) := by
    omega
  have hpow : (source.val.edgeCount + k + 1) ^ 12 ≤
      (2 * (s + 1)) ^ 12 := by
    gcongr
  calc
    (radialSourceE5WordProgram.run (source, k)).length ≤
        1250 * (source.val.edgeCount + k + 1) ^ 12 + 4 :=
      radialSourceE5Word_length_le_edges_width source k hk
    _ ≤ 1250 * (2 * (s + 1)) ^ 12 + 4 := by gcongr
    _ = 5120000 * (s + 1) ^ 12 + 4 := by ring

/-- The three-bit alphabet encoding gives the corresponding exact
physical output-size bound. -/
theorem radialSourceE5Word_bits_le_source_size
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k) :
    alphabetWordBitEncoding.size
      (radialSourceE5WordProgram.run (source, k)) ≤
      15360000 * ((Source).size (source, k) + 1) ^ 12 + 12 := by
  have hlength :=
    radialSourceE5Word_length_le_source_size source k hk
  simp only [alphabetWordBitEncoding_size]
  omega

end Undec.Core.Holant.Problem
