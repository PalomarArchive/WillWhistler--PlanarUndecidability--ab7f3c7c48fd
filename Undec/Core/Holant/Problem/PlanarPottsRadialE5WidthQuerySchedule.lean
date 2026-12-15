module

public import Undec.Core.Holant.Problem.PlanarPottsRadialE5ChromaticQueryRow
public import Undec.Core.Holant.Bridge.PottsSeriesFactorProgram
public import Undec.Core.Holant.Complexity.Structured.FramedListAppend
public import Undec.Core.Holant.Complexity.Structured.FramedUnaryIndices
public import Undec.Core.Holant.Complexity.Structured.RetainedWordRow

/-!
# Source-paid width schedule for E5 chromatic queries

The original source edge row supplies `2N+1` marker frames. Their
positions are the width predecessors `0,...,2N`; the physical row
machine increments each predecessor and queries the red-subdivided
radial map at that width.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Bridge
open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Problem.Potts

local notation "P" => pottsInputBitEncoding
local notation "U" => unaryNatBitEncoding
local notation "L" => listBitEncoding unitBitEncoding
local notation "SourceWidth" => prodBitEncoding P U

/-- One marker per width in the E5 radial schedule. -/
noncomputable def radialE5WidthScheduleMarkersProgram :
    Program PlanarPottsInput (List Unit) P L := by
  let edges := pottsSourceEdgeMarkersProgram
  let twice := (appendFramedList unitBitEncoding).comp
    (edges.fanout edges)
  let one := constant P L [()]
  exact (appendFramedList unitBitEncoding).comp (twice.fanout one)

theorem radialE5WidthScheduleMarkersProgram_run
    (source : PlanarPottsInput) :
    radialE5WidthScheduleMarkersProgram.run source =
      List.replicate (2 * source.val.edgeCount + 1) () := by
  simp only [radialE5WidthScheduleMarkersProgram, Program.comp_run,
    Program.fanout_run, appendFramedList_run, constant_run,
    pottsSourceEdgeMarkersProgram_run,
    planarPottsSortedEdgeRepresentatives_length,
    planarPottsEdgeRepresentatives_card_eq_edgeCount
      source.val source.property.1]
  change List.replicate source.val.edgeCount () ++
      List.replicate source.val.edgeCount () ++
        List.replicate 1 () =
      List.replicate (2 * source.val.edgeCount + 1) ()
  rw [← List.replicate_add, ← List.replicate_add]
  congr 1
  omega

/-- Unary width predecessors `0,...,2N` as a physical framed row. -/
noncomputable def radialE5WidthPredecessorsProgram :
    Program PlanarPottsInput (List ℕ) P
      (listBitEncoding U) :=
  (framedUnaryIndices unitBitEncoding).comp
    radialE5WidthScheduleMarkersProgram

theorem radialE5WidthPredecessorsProgram_run
    (source : PlanarPottsInput) :
    radialE5WidthPredecessorsProgram.run source =
      List.range (2 * source.val.edgeCount + 1) := by
  simp [radialE5WidthPredecessorsProgram,
    radialE5WidthScheduleMarkersProgram_run]

/-- Retain the public source map with each unary predecessor. -/
noncomputable def radialE5SourceWidthScheduleProgram :
    Program PlanarPottsInput (List (PlanarPottsInput × ℕ))
      P (listBitEncoding SourceWidth) :=
  (retainedWordRow (Program.identity SourceWidth)).comp
    ((Program.identity P).fanout radialE5WidthPredecessorsProgram)

theorem radialE5SourceWidthScheduleProgram_run
    (source : PlanarPottsInput) :
    radialE5SourceWidthScheduleProgram.run source =
      (List.range (2 * source.val.edgeCount + 1)).map
        (fun predecessor => (source, predecessor)) := by
  simp [radialE5SourceWidthScheduleProgram,
    radialE5WidthPredecessorsProgram_run]

/-- Nested rows of certified plane-map chromatic queries for widths
`1,...,2N+1`, each on the red-subdivided radial map. -/
noncomputable def radialE5ChromaticWidthQueryScheduleProgram :
    Program PlanarPottsInput (List (List PlanarPottsInput))
      P (listBitEncoding (listBitEncoding P)) :=
  (mapFramedList radialE5ChromaticQueryRowProgram).comp
    radialE5SourceWidthScheduleProgram

theorem radialE5ChromaticWidthQueryScheduleProgram_run
    (source : PlanarPottsInput) :
    radialE5ChromaticWidthQueryScheduleProgram.run source =
      (List.range (2 * source.val.edgeCount + 1)).map
        (fun predecessor =>
          seriesSampleQueryListProgram.run
            (radialSourceE5Input source
              (predecessor + 1) (Nat.succ_pos _))) := by
  simp [radialE5ChromaticWidthQueryScheduleProgram,
    radialE5SourceWidthScheduleProgram_run,
    radialE5ChromaticQueryRowProgram_run, List.map_map]

theorem radialE5ChromaticWidthQueryScheduleProgram_length
    (source : PlanarPottsInput) :
    (radialE5ChromaticWidthQueryScheduleProgram.run source).length =
      2 * source.val.edgeCount + 1 := by
  rw [radialE5ChromaticWidthQueryScheduleProgram_run]
  simp

end Undec.Core.Holant.Problem
