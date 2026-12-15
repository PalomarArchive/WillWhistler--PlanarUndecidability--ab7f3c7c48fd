module

public import Undec.Core.Holant.Problem.PlanarPottsRadialIndexedLeafPairs
public import Undec.Core.Holant.Problem.PlanarPottsRadialLeafMatchingWord
public import Undec.Core.Holant.Source.MapFiniteLeafMatchingCounts

/-!
# Source-indexed radial leaf joins

The source rotation determines one disjoint pair of numbered tile
leaves for each source dart and width index. The generic finite-leaf
operation applies those pairs to the repeated tile base.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source

/-- Join the radial boundary leaves according to the source rotation. -/
noncomputable def radialSourceJoinedMap
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k) : MapCode :=
  (repeatedRadialTileMapCode k hk code.edgeCount).joinLeafPairs
    (radialIndexedLeafPairs code hwell k hk)

/-- Joining source ports preserves the repeated tile's dart carrier. -/
theorem radialSourceJoinedMap_dartCount
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k) :
    (radialSourceJoinedMap code hwell k hk).dartCount =
      code.edgeCount * RadialTileDartCount k := by
  change (repeatedRadialTileMapCode k hk code.edgeCount).dartCount = _
  exact repeatedRadialTileMapCode_dartCount k hk code.edgeCount

/-- Every source dart and width index removes one boundary-leaf vertex.
The identity does not need a planar trace. -/
theorem radialSourceJoinedMap_vertexCount_add_joins
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k) :
    (radialSourceJoinedMap code hwell k hk).vertexCount +
        code.dartCount * k =
      code.edgeCount *
        (radialTileArithmeticMapCode k hk).vertexCount := by
  change ((repeatedRadialTileMapCode k hk code.edgeCount).joinLeafPairs
      (radialIndexedLeafPairs code hwell k hk)).vertexCount + _ = _
  rw [← radialIndexedLeafPairs_length code hwell k hk]
  rw [(repeatedRadialTileMapCode k hk code.edgeCount).joinLeafPairs_vertexCount_add_length
    (repeatedRadialTileMapCode_isPlanar k hk code.edgeCount).1
    (radialIndexedLeafPairs code hwell k hk)
    (radialIndexedLeafPairs_disjoint code hwell k hk)
    (radialIndexedLeafPairs_fixed code hwell k hk)]
  exact repeatedRadialTileMapCode_vertexCount k hk code.edgeCount

/-- Numeric vertex count of the full source-indexed radial map. -/
theorem radialSourceJoinedMap_vertexCount
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k) :
    (radialSourceJoinedMap code hwell k hk).vertexCount +
        code.dartCount * k =
      code.edgeCount * (4 * k * k + 4 * k) := by
  rw [radialSourceJoinedMap_vertexCount_add_joins code hwell k hk,
    radialTileArithmeticMapCode_vertexCount k hk]

/-- Leaf matching leaves the repeated tiles' edge set unchanged. -/
theorem radialSourceJoinedMap_edgeCount
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k) :
    (radialSourceJoinedMap code hwell k hk).edgeCount =
      code.edgeCount * (6 * k * k + 2 * k) := by
  change (repeatedRadialTileMapCode k hk code.edgeCount).edgeCount = _
  rw [repeatedRadialTileMapCode_edgeCount k hk code.edgeCount,
    radialTileArithmeticMapCode_edgeCount k hk]

/-- The source pairing involution turns the join-count equation into
the closed radial vertex formula. -/
theorem radialSourceJoinedMap_vertexCount_exact
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k) :
    (radialSourceJoinedMap code hwell k hk).vertexCount =
      code.edgeCount * (4 * k * k + 2 * k) := by
  have hvertex := radialSourceJoinedMap_vertexCount code hwell k hk
  rw [Undec.Core.Holant.Problem.MapCode.dartCount_eq_two_mul_edgeCount
    code hwell] at hvertex
  nlinarith

/-- Once the joined radial map is certified plane, its face count is
fixed by the already proved vertex and edge formulas. -/
theorem radialSourceJoinedMap_faceCount_of_plane
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (hplane : (radialSourceJoinedMap code hwell k hk).IsPlane) :
    (radialSourceJoinedMap code hwell k hk).faceCount =
      2 + code.edgeCount * (2 * k * k) := by
  have hv := radialSourceJoinedMap_vertexCount_exact code hwell k hk
  have he := radialSourceJoinedMap_edgeCount code hwell k hk
  have hEuler := hplane.2.2.2
  unfold MapCode.eulerCharacteristic at hEuler
  nlinarith

theorem radialSourceJoinedMap_wellFormed
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k) :
    (radialSourceJoinedMap code hwell k hk).WellFormed :=
  (repeatedRadialTileMapCode k hk code.edgeCount).joinLeafPairs_wellFormed
    (repeatedRadialTileMapCode_isPlanar k hk code.edgeCount).1
    (radialIndexedLeafPairs code hwell k hk)

/-- Each declared source-rotation pair is exactly a two-cycle of the
joined map's vertex rotation. -/
theorem radialSourceJoinedMap_rotation_pair
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (site : Fin code.dartCount × Fin k) :
    (radialSourceJoinedMap code hwell k hk).rotation
        (radialIndexedLeafPair code hwell k hk site).1 =
          (radialIndexedLeafPair code hwell k hk site).2 ∧
      (radialSourceJoinedMap code hwell k hk).rotation
        (radialIndexedLeafPair code hwell k hk site).2 =
          (radialIndexedLeafPair code hwell k hk site).1 := by
  exact (repeatedRadialTileMapCode k hk code.edgeCount).joinLeafPairs_rotation_pair
    (repeatedRadialTileMapCode_isPlanar k hk code.edgeCount).1
    (radialIndexedLeafPairs code hwell k hk)
    (radialIndexedLeafPairs_disjoint code hwell k hk)
    (radialIndexedLeafPairs_fixed code hwell k hk)
    (radialIndexedLeafPair code hwell k hk site)
    (radialIndexedLeafPair_mem code hwell k hk site)

/-- All darts outside the source-selected boundary leaves retain their
tile rotation entries. -/
theorem radialSourceJoinedMap_rotation_other
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (dart : Fin (repeatedRadialTileMapCode k hk code.edgeCount).dartCount)
    (hother : dart ∉ MapCode.leafPairEndpoints
      (radialIndexedLeafPairs code hwell k hk)) :
    (radialSourceJoinedMap code hwell k hk).rotation dart =
      (repeatedRadialTileMapCode k hk code.edgeCount).rotation dart :=
  (repeatedRadialTileMapCode k hk code.edgeCount).joinLeafPairs_rotation_other
    (repeatedRadialTileMapCode_isPlanar k hk code.edgeCount).1
    (radialIndexedLeafPairs code hwell k hk) dart hother

/-- The source-indexed leaf joins do not edit any blue or red edge
pairing. -/
theorem radialSourceJoinedMap_pairing
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (dart : Fin (repeatedRadialTileMapCode k hk code.edgeCount).dartCount) :
    (radialSourceJoinedMap code hwell k hk).pairing dart =
      (repeatedRadialTileMapCode k hk code.edgeCount).pairing dart :=
  (repeatedRadialTileMapCode k hk code.edgeCount).joinLeafPairs_pairing
    (radialIndexedLeafPairs code hwell k hk) dart

/-- The entire source-indexed join is componentwise planar when its
source-specific per-step geometric trace is supplied. -/
theorem radialSourceJoinedMap_isPlanar
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (htrace : MapCode.LeafPairPlanarityTrace
      (repeatedRadialTileMapCode k hk code.edgeCount)
      (radialIndexedLeafPairs code hwell k hk)) :
    (radialSourceJoinedMap code hwell k hk).IsPlanar :=
  (repeatedRadialTileMapCode k hk code.edgeCount).joinLeafPairs_isPlanar
    (repeatedRadialTileMapCode_isPlanar k hk code.edgeCount)
    (radialIndexedLeafPairs code hwell k hk) htrace

/-- The geometric trace records an exact number of tile-component
merges, bounded by the number of source rotation joins. -/
theorem radialSourceJoinedMap_componentCount_add_merges
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (htrace : MapCode.LeafPairPlanarityTrace
      (repeatedRadialTileMapCode k hk code.edgeCount)
      (radialIndexedLeafPairs code hwell k hk)) :
    ∃ merges : ℕ,
      (radialSourceJoinedMap code hwell k hk).componentCount + merges =
        code.edgeCount ∧
      merges ≤ code.dartCount * k := by
  obtain ⟨merges, hcount, hbound⟩ :=
    (repeatedRadialTileMapCode k hk code.edgeCount)
      |>.joinLeafPairs_componentCount_add_merges
        (radialIndexedLeafPairs code hwell k hk) htrace
  refine ⟨merges, ?_, ?_⟩
  · simpa [radialSourceJoinedMap,
      repeatedRadialTileMapCode_componentCount] using hcount
  · simpa [radialIndexedLeafPairs_length] using hbound

/-- Under the source-specific geometric trace, the face change is
determined by the number of component merges. -/
theorem radialSourceJoinedMap_faceCount_add_twice_merges
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (htrace : MapCode.LeafPairPlanarityTrace
      (repeatedRadialTileMapCode k hk code.edgeCount)
      (radialIndexedLeafPairs code hwell k hk)) :
    ∃ merges : ℕ,
      (radialSourceJoinedMap code hwell k hk).faceCount +
          2 * merges =
        code.edgeCount *
          (radialTileArithmeticMapCode k hk).faceCount +
          code.dartCount * k ∧
      (radialSourceJoinedMap code hwell k hk).componentCount + merges =
        code.edgeCount ∧
      merges ≤ code.dartCount * k := by
  obtain ⟨merges, hfaces, hcomponents, hbound⟩ :=
    (repeatedRadialTileMapCode k hk code.edgeCount)
      |>.joinLeafPairs_faceCount_add_twice_merges
        (repeatedRadialTileMapCode_isPlanar k hk code.edgeCount)
        (radialIndexedLeafPairs code hwell k hk)
        (radialIndexedLeafPairs_disjoint code hwell k hk)
        (radialIndexedLeafPairs_fixed code hwell k hk)
        htrace
  refine ⟨merges, ?_, ?_, ?_⟩
  · simpa [radialSourceJoinedMap,
      repeatedRadialTileMapCode_faceCount,
      radialIndexedLeafPairs_length] using hfaces
  · simpa [radialSourceJoinedMap,
      repeatedRadialTileMapCode_componentCount] using hcomponents
  · simpa [radialIndexedLeafPairs_length] using hbound

/-- The source-specific list feeds the exact costed numeric table
writer without a geometry premise. -/
theorem radialSourceJoinedMap_tablesProgram_correct
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k) :
    Potts.vertexCornerListCappedTablesProgram.run
      (radialRepeatedTileTablesProgram.run (k, code.edgeCount),
        (radialIndexedLeafPairs code hwell k hk).map fun pair =>
          (pair.1.val, pair.2.val)) =
      Potts.rawPottsTables
        (radialSourceJoinedMap code hwell k hk) :=
  radialLeafMatchingTablesProgram_correct k code.edgeCount hk
    (radialIndexedLeafPairs code hwell k hk)

/-- For a source with at least one edge, a per-join geometric trace
and final connectivity certify the official public query word. -/
theorem radialSourceJoinedMap_publicWord_of_trace
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k) (hedge : 0 < code.edgeCount)
    (htrace : MapCode.LeafPairPlanarityTrace
      (repeatedRadialTileMapCode k hk code.edgeCount)
      (radialIndexedLeafPairs code hwell k hk))
    (hconnected : (radialSourceJoinedMap code hwell k hk).Connected) :
    Potts.leafMatchingWordFromRowsProgram.run
      (radialRepeatedTileTablesProgram.run (k, code.edgeCount),
        (radialIndexedLeafPairs code hwell k hk).map fun pair =>
          (pair.1.val, pair.2.val)) =
      encodePlanarPottsInput
        (Potts.radialJoinedPlanarInput k code.edgeCount hk hedge
          (radialIndexedLeafPairs code hwell k hk)
          htrace hconnected) :=
  Potts.radialLeafMatchingWordFromRowsProgram_of_trace
    k code.edgeCount hk hedge
    (radialIndexedLeafPairs code hwell k hk)
    htrace hconnected

end Undec.Core.Holant.Problem
