module

public import Undec.Core.Holant.Bridge.PottsCanonicalGraphCodeProgram
public import Undec.Core.Holant.Bridge.PottsDegeneratePointProgram
public import Undec.Core.Holant.Problem.PlanarPottsRepresentativeIndex
public import Undec.Core.Holant.Complexity.Structured.UnaryConversion
public import Mathlib.Tactic

/-!
# Source-paid edge and vertex counts for chromatic recovery

The public plane-map word contains no precomputed number of vertex
orbits. Existing source-paid programs print the canonical edge-dart
representatives and canonical vertex roots. Taking their physical
framed lengths and converting the unary counters to binary supplies
the two source parameters used by the signed rank-digit decoder.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Bridge
open Undec.Core.Holant.Complexity.Structured

local notation "N" => natBitEncoding

/-- Count the physically printed source edge representatives. -/
noncomputable def planarPottsSourceEdgeCountProgram :
    Program PlanarPottsInput ℕ pottsInputBitEncoding N :=
  unaryToBinary.comp
    ((framedListLengthUnary N).comp
      pottsCanonicalEdgeDartsProgram)

@[simp] theorem planarPottsSourceEdgeCountProgram_run
    (input : PlanarPottsInput) :
    planarPottsSourceEdgeCountProgram.run input =
      (planarPottsSortedEdgeRepresentatives input.val).length := by
  simp [planarPottsSourceEdgeCountProgram,
    pottsCanonicalEdgeDartsProgram_length,
    planarPottsSortedEdgeRepresentatives_length]

/-- Count the physically printed canonical vertex-orbit roots. -/
noncomputable def planarPottsSourceVertexCountProgram :
    Program PlanarPottsInput ℕ pottsInputBitEncoding N :=
  unaryToBinary.comp
    ((framedListLengthUnary N).comp
      pottsSourceVertexRepresentativesProgram)

@[simp] theorem planarPottsSourceVertexCountProgram_run
    (input : PlanarPottsInput) :
    planarPottsSourceVertexCountProgram.run input =
      planarPottsCanonicalVertexCount input := by
  simp [planarPottsSourceVertexCountProgram,
    pottsCanonicalGraphVertexCount_eq]

/-- Both parameters are computed from the same official source word
by a standard-TM2 fanout. -/
noncomputable def planarPottsColourSourceCountsProgram :
    Program PlanarPottsInput (ℕ × ℕ)
      pottsInputBitEncoding (prodBitEncoding N N) :=
  planarPottsSourceEdgeCountProgram.fanout
    planarPottsSourceVertexCountProgram

@[simp] theorem planarPottsColourSourceCountsProgram_run
    (input : PlanarPottsInput) :
    planarPottsColourSourceCountsProgram.run input =
      ((planarPottsSortedEdgeRepresentatives input.val).length,
        planarPottsCanonicalVertexCount input) := by
  simp [planarPottsColourSourceCountsProgram]

end Undec.Core.Holant.Problem
