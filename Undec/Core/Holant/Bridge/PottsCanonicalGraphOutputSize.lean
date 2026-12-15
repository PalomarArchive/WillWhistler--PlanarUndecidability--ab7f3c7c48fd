module

public import Undec.Core.Holant.Bridge.PottsCanonicalGraphCodeValue

/-!
# Explicit size bound for the printed Potts orbit graph

The graph has at most one vertex and at most one selected edge per
source dart. Its public graph code therefore has a quadratic bound
in the source's physically represented dart count, including loops,
parallel edges, and all declared vertices.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Problem
open Undec.Core.Holant.Source

theorem planarPottsCanonicalVertexCount_le_dartCount
    (input : PlanarPottsInput) :
    planarPottsCanonicalVertexCount input ≤ input.val.dartCount := by
  unfold planarPottsCanonicalVertexCount canonicalOrbitSeeds
  simpa using
    (List.length_filter_le
      (fun dart : Fin input.val.dartCount =>
        decide (dart =
          Undec.Core.Holant.Algorithm.Pfaffian.permutationOrbitId
            (input.val.rotationPermutation input.property.1) dart))
      (List.finRange input.val.dartCount))

theorem pottsCanonicalGraphPrintedEdges_length_le_dartCount
    (input : PlanarPottsInput) :
    (pottsCanonicalGraphPrintedEdges input).length ≤
      input.val.dartCount := by
  rw [(pottsCanonicalGraphPrintedEdges_perm_canonical input).length_eq]
  simp only [planarPottsCanonicalEdges, List.length_map,
    Finset.length_toList]
  simpa using (Finset.card_le_univ
    (planarPottsEdgeRepresentatives input.val))

/-- The three-bit public map encoding physically pays for every dart
declared in its rotation and pairing tables. -/
theorem dartCount_le_pottsInputBitEncoding_size
    (input : PlanarPottsInput) :
    input.val.dartCount ≤ pottsInputBitEncoding.size input := by
  have hsource := dartCount_le_encodePlanarPottsInput_length input
  simp only [pottsInputBitEncoding, bitizedEncoding_size]
  omega

/-- Concrete quadratic public graph-word bound. The standard-TM2
printer separately certifies polynomial runtime in the full source
encoding. -/
theorem pottsCanonicalGraphCheckedCodeProgram_size_le
    (input : PlanarPottsInput) :
    GraphMatrix.bitEncoding.size
      (pottsCanonicalGraphCheckedCodeProgram.run input) ≤
        8 * (input.val.dartCount + 2) *
          (input.val.dartCount + 1) := by
  rw [pottsCanonicalGraphCheckedCodeProgram_run,
    pottsCanonicalGraphCheckedCode_eq_ofEdges]
  calc
    GraphMatrix.bitEncoding.size
        (GraphMatrix.ofEdges
          (planarPottsCanonicalVertexCount input)
          (pottsCanonicalGraphPrintedEdges input)) ≤
      8 * (planarPottsCanonicalVertexCount input + 2) *
        ((pottsCanonicalGraphPrintedEdges input).length + 1) :=
      GraphMatrix.bitEncoding_size_ofEdges_le _ _
    _ ≤ 8 * (input.val.dartCount + 2) *
        (input.val.dartCount + 1) := by
      gcongr
      · exact planarPottsCanonicalVertexCount_le_dartCount input
      · exact pottsCanonicalGraphPrintedEdges_length_le_dartCount input

/-- The explicit graph-word bound in the official three-bit public
source length. -/
theorem pottsCanonicalGraphCheckedCodeProgram_sourceSize_le
    (input : PlanarPottsInput) :
    GraphMatrix.bitEncoding.size
      (pottsCanonicalGraphCheckedCodeProgram.run input) ≤
        8 * (pottsInputBitEncoding.size input + 2) *
          (pottsInputBitEncoding.size input + 1) := by
  calc
    _ ≤ 8 * (input.val.dartCount + 2) *
        (input.val.dartCount + 1) :=
      pottsCanonicalGraphCheckedCodeProgram_size_le input
    _ ≤ _ := by
      gcongr <;>
        exact dartCount_le_pottsInputBitEncoding_size input

end Undec.Core.Holant.Bridge
