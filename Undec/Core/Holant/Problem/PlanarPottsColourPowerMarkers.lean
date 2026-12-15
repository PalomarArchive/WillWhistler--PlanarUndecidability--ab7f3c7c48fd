module

public import Undec.Core.Holant.Problem.PlanarPottsSourceTableProgram
public import Undec.Core.Holant.Problem.PlanarPottsCanonicalOrbitGraph
public import Undec.Core.Holant.Problem.PlanarPottsDartExpansionNumeric
public import Undec.Core.Holant.Complexity.Structured.PermutationTableWordProgram
public import Undec.Core.Holant.Complexity.Structured.TriplePowerFromFrames
public import Mathlib.Tactic

/-!
# Physical source markers for three-colouring powers

The public source word yields its rotation and pairing tables as
framed natural lists. Enumerating the rotation table gives one marker
per source dart. A planar Potts map has at most one rotation orbit per
dart, so every power of three used by the chromatic rank formula is
paid for by these actual source frames.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open Undec.Core.Holant.Algorithm.Pfaffian
open Undec.Core.Holant.Complexity.Structured
open Potts

local notation "N" => natBitEncoding
local notation "NL" => listBitEncoding N
local notation "Tables" => prodBitEncoding NL NL

/-- Enumerate one physical marker per framed source rotation entry. -/
noncomputable def planarPottsDartMarkerProgram :
    Program (List ℕ × List ℕ) (List ℕ) Tables NL :=
  framedTablePositions.comp (projectFirst NL NL)

@[simp] theorem planarPottsDartMarkerProgram_run
    (rotation pairing : List ℕ) :
    planarPottsDartMarkerProgram.run (rotation, pairing) =
      List.range rotation.length := by
  simp [planarPottsDartMarkerProgram]

/-- The number of public rotation orbits never exceeds the physical
dart count. -/
theorem planarPottsCanonicalVertexCount_le_dartCount
    (input : PlanarPottsInput) :
    planarPottsCanonicalVertexCount input ≤ input.val.dartCount := by
  unfold planarPottsCanonicalVertexCount canonicalOrbitSeeds
  simpa using List.length_filter_le
    (fun dart => decide
      (dart = permutationOrbitId
        (input.val.rotationPermutation input.property.1) dart))
    (List.finRange input.val.dartCount)

/-- Bounded powers of three using the actual framed public rotation
table to pay for every output bit. -/
noncomputable def planarPottsThreePowerFromTablesProgram :
    Program ((List ℕ × List ℕ) × ℕ) ℕ
      (prodBitEncoding Tables N) N :=
  geometricTriplePowerAtFramedIndex.comp
    (planarPottsDartMarkerProgram.mapFirst N)

@[simp] theorem planarPottsThreePowerFromTablesProgram_run
    (rotation pairing : List ℕ) (exponent : ℕ) :
    planarPottsThreePowerFromTablesProgram.run
      ((rotation, pairing), exponent) =
        3 ^ min exponent rotation.length := by
  simp [planarPottsThreePowerFromTablesProgram]

/-- On a certified public source, every exponent at most its vertex
count is computed exactly. The source word itself supplies the marker
list; no unary expansion of an arbitrary binary exponent occurs. -/
theorem planarPottsThreePowerFromTablesProgram_source
    (input : PlanarPottsInput) (exponent : ℕ)
    (hexponent : exponent ≤ planarPottsCanonicalVertexCount input) :
    planarPottsThreePowerFromTablesProgram.run
      (numericPottsTables input, exponent) = 3 ^ exponent := by
  cases htables : numericPottsTables input with
  | mk rotation pairing =>
      rw [planarPottsThreePowerFromTablesProgram_run]
      have hrotation : rotation.length = input.val.dartCount := by
        have h := numericPottsTables_rotation_length input
        rw [htables] at h
        exact h
      rw [hrotation, min_eq_left
        (hexponent.trans
          (planarPottsCanonicalVertexCount_le_dartCount input))]

end Undec.Core.Holant.Problem
