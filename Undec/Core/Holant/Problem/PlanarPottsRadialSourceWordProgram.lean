module

public import Undec.Core.Holant.Problem.PlanarPottsRadialSourcePairListProgram
public import Undec.Core.Holant.Problem.PlanarPottsRadialSourceLeafJoin
public import Undec.Core.Holant.Bridge.PottsDegeneratePointProgram
public import Undec.Core.Holant.Complexity.Structured.UnaryBoundedConversion

/-!
# Source-paid radial query-word printer

The certified source map pays for the number of repeated tiles. The
unary width pays for the tile rows and the source-indexed leaf pairs.
The final standard-TM2 composition prints numeric joined-map tables
and then the public Potts alphabet word. A plane-map certificate for
that word requires a trace of the joins and final connectivity.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open Undec.Core.Holant.Bridge
open Undec.Core.Holant.Complexity.Structured

local notation "N" => natBitEncoding
local notation "U" => unaryNatBitEncoding
private abbrev NL := listBitEncoding N
private abbrev Rows := prodBitEncoding NL NL
private abbrev Site := prodBitEncoding N N
local notation "Source" =>
  prodBitEncoding pottsInputBitEncoding U

/-- Count source edges by first printing their canonical smaller darts
and then taking the framed row length in unary. -/
noncomputable def radialSourceEdgeCountUnaryProgram :
    Program PlanarPottsInput ℕ pottsInputBitEncoding U :=
  (framedListLengthUnary N).comp pottsCanonicalEdgeDartsProgram

@[simp] theorem radialSourceEdgeCountUnaryProgram_run
    (source : PlanarPottsInput) :
    radialSourceEdgeCountUnaryProgram.run source =
      source.val.edgeCount := by
  simp [radialSourceEdgeCountUnaryProgram,
    pottsCanonicalEdgeDartsProgram_length,
    planarPottsEdgeRepresentatives_card_eq_edgeCount
      source.val source.property.1]

/-- Route the supplied width and the source-paid edge count to the
repeated-tile table printer. -/
noncomputable def radialSourceTileParametersProgram :
    Program (PlanarPottsInput × ℕ) (ℕ × ℕ)
      Source (prodBitEncoding U U) := by
  let source : Program _ PlanarPottsInput Source
      pottsInputBitEncoding :=
    projectFirst pottsInputBitEncoding U
  let width : Program _ ℕ Source U :=
    projectSecond pottsInputBitEncoding U
  exact width.fanout (radialSourceEdgeCountUnaryProgram.comp source)

@[simp] theorem radialSourceTileParametersProgram_run
    (source : PlanarPottsInput) (k : ℕ) :
    radialSourceTileParametersProgram.run (source, k) =
      (k, source.val.edgeCount) := by
  simp [radialSourceTileParametersProgram]

/-- A single costed word writer composes source-paid tile count,
repeated tile rows, the exact source-indexed numeric pair list, the
corner-list joins, and public alphabet serialization. -/
noncomputable def radialSourceJoinedWordProgram :
    Program (PlanarPottsInput × ℕ)
      (List Undec.Core.Holant.Statement.Alphabet)
      Source alphabetWordBitEncoding :=
  Potts.leafMatchingWordFromRowsProgram.comp
    ((radialRepeatedTileTablesProgram.comp
      radialSourceTileParametersProgram).fanout
        radialSourceLeafPairNumbersProgram)

@[simp] theorem radialSourceJoinedWordProgram_run
    (source : PlanarPottsInput) (k : ℕ) :
    radialSourceJoinedWordProgram.run (source, k) =
      Potts.leafMatchingWordFromRowsProgram.run
        (radialRepeatedTileTablesProgram.run
          (k, source.val.edgeCount),
          radialSourceLeafPairNumbersProgram.run (source, k)) := by
  simp [radialSourceJoinedWordProgram]

/-- For positive width, the writer serializes the exact numeric
rotation and pairing tables of the source-indexed radial join. This
equality does not require a planarity certificate for the joined map. -/
theorem radialSourceJoinedWordProgram_raw
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k) :
    radialSourceJoinedWordProgram.run (source, k) =
      Potts.rawTablesWordProgram.run
        (Potts.rawPottsTables
          (radialSourceJoinedMap source.val source.property.1 k hk)) := by
  rw [radialSourceJoinedWordProgram_run,
    radialSourceLeafPairNumbersProgram_correct source k hk]
  change Potts.rawTablesWordProgram.run
    (Potts.vertexCornerListCappedTablesProgram.run
      (radialRepeatedTileTablesProgram.run
        (k, source.val.edgeCount),
        radialIndexedLeafPairNumbers source.val
          source.property.1 k hk)) = _
  rw [radialIndexedLeafPairNumbers,
    radialSourceJoinedMap_tablesProgram_correct
      source.val source.property.1 k hk]

/-- A traced positive-width join on at least one tile prints the
official encoding of its certified planar Potts input. -/
theorem radialSourceJoinedWordProgram_of_trace
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (hedge : 0 < source.val.edgeCount)
    (htrace : MapCode.LeafPairPlanarityTrace
      (repeatedRadialTileMapCode k hk source.val.edgeCount)
      (radialIndexedLeafPairs source.val source.property.1 k hk))
    (hconnected :
      (radialSourceJoinedMap source.val source.property.1 k hk).Connected) :
    radialSourceJoinedWordProgram.run (source, k) =
      encodePlanarPottsInput
        (Potts.radialJoinedPlanarInput k source.val.edgeCount
          hk hedge
          (radialIndexedLeafPairs source.val source.property.1 k hk)
          htrace hconnected) := by
  rw [radialSourceJoinedWordProgram_run,
    radialSourceLeafPairNumbersProgram_correct source k hk]
  exact radialSourceJoinedMap_publicWord_of_trace
    source.val source.property.1 k hk hedge htrace hconnected

/-- The composed standard-TM2 word writer has polynomial running
time in the certified source word and unary width. -/
theorem radialSourceJoinedWordProgram_polytime :
    Undec.Core.Holant.Complexity.PolytimeComputable
      Source alphabetWordBitEncoding
      radialSourceJoinedWordProgram.run :=
  radialSourceJoinedWordProgram.polytime

/-- The official output word has the existing quadratic bound in the
dart count of the repeated radial tile base. -/
theorem radialSourceJoinedWordProgram_size_le_of_trace
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (hedge : 0 < source.val.edgeCount)
    (htrace : MapCode.LeafPairPlanarityTrace
      (repeatedRadialTileMapCode k hk source.val.edgeCount)
      (radialIndexedLeafPairs source.val source.property.1 k hk))
    (hconnected :
      (radialSourceJoinedMap source.val source.property.1 k hk).Connected) :
    alphabetWordBitEncoding.size
      (radialSourceJoinedWordProgram.run (source, k)) ≤
        3 * (2 *
          (source.val.edgeCount * RadialTileDartCount k + 1) ^ 2 + 4) := by
  rw [radialSourceJoinedWordProgram_run,
    radialSourceLeafPairNumbersProgram_correct source k hk]
  exact Potts.radialLeafMatchingWordFromRowsProgram_size_le
    k source.val.edgeCount hk
    (radialIndexedLeafPairs source.val source.property.1 k hk)
    (Potts.radialJoinedPlanarInput k source.val.edgeCount
      hk hedge
      (radialIndexedLeafPairs source.val source.property.1 k hk)
      htrace hconnected).property

end Undec.Core.Holant.Problem
