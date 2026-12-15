module

public import Undec.Core.Holant.Problem.PlanarPottsParallelScalarAll
public import Undec.Core.Holant.Problem.PlanarPottsPublicWordSerializer
public import Undec.Core.Holant.Problem.PlanarPottsRepresentativeCount
public import Mathlib.Tactic

/-!
# Public word bound for all-edge parallel thickening

The number of inserted copies may vary with the source, but a source
paid bound `k ≤ dartCount + 1` keeps the official encoded plane map
polynomial in the source word length.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source

theorem parallelAll_dartCount_le_publicWord_sq
    (input : PlanarPottsInput) (k : ℕ)
    (hk : k ≤ input.val.dartCount + 1) :
    (parallelThickenAllPlanarPottsInput input k).val.dartCount + 1 ≤
      2 * ((encodePlanarPottsInput input).length + 1) ^ 2 := by
  let n := input.val.dartCount
  let m := (planarPottsEdgeRepresentatives input.val).card
  let L := (encodePlanarPottsInput input).length
  have hcount := parallelThickenAll_dartCount input k
  have hrep :=
    planarPottsEdgeRepresentatives_two_mul_card_eq_dartCount
      input.val input.property.1
  have hn : n ≤ L :=
    dartCount_le_encodePlanarPottsInput_length input
  have hmul : n * (n + 1) ≤ L * (L + 1) :=
    Nat.mul_le_mul hn (by omega)
  have hmk : 2 * m * k ≤ 2 * m * (n + 1) :=
    Nat.mul_le_mul_left _ hk
  nlinarith

/-- Every encoded rotation and pairing entry of the parallel output
fits a quartic source-word bound, including binary index lengths and
public punctuation. -/
theorem parallelAll_publicWord_length_le
    (input : PlanarPottsInput) (k : ℕ)
    (hk : k ≤ input.val.dartCount + 1) :
    (encodePlanarPottsInput
      (parallelThickenAllPlanarPottsInput input k)).length ≤
      8 * ((encodePlanarPottsInput input).length + 1) ^ 4 + 4 := by
  let M := (parallelThickenAllPlanarPottsInput input k).val.dartCount + 1
  let L := (encodePlanarPottsInput input).length
  have hword := encodePlanarPottsInput_length_le_dartCount
    (parallelThickenAllPlanarPottsInput input k)
  have hsize := parallelAll_dartCount_le_publicWord_sq input k hk
  have hmul : M * M ≤
      (2 * (L + 1) ^ 2) * (2 * (L + 1) ^ 2) :=
    Nat.mul_le_mul hsize hsize
  nlinarith

end Undec.Core.Holant.Problem
