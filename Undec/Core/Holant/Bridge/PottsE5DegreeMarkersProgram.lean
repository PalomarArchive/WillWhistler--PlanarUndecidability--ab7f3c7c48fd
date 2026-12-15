module

public import Undec.Core.Holant.Bridge.PottsSeriesFactorProgram
public import Undec.Core.Holant.Problem.PlanarPottsFlowTransform
public import Undec.Core.Holant.Complexity.Structured.FramedListRepeat
public import Undec.Core.Holant.Complexity.Structured.FramedListAppend
public import Mathlib.Tactic

/-!
# Source-paid markers for the E5 selected degree

For a unary radial width and a public source map, the target degree is
a fixed polynomial in the width and the number of edge occurrences.
This module builds its unit markers by a fixed number of physical list
products and concatenations.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Problem
open Undec.Core.Holant.Complexity.Structured

local notation "U" => listBitEncoding unitBitEncoding

/-- Product of two physically framed marker counts. -/
noncomputable def markerProductProgram :
    Program (List Unit × List Unit) (List Unit)
      (prodBitEncoding U U) U :=
  repeatFramedListByMarkers unitBitEncoding

theorem markerProductProgram_length
    (left right : List Unit) :
    (markerProductProgram.run (left, right)).length =
      left.length * right.length := by
  simp [markerProductProgram, List.length_flatten, Nat.mul_comm]

/-- The selected radial flow degree is printed from unary width and
one physical marker per source edge occurrence. -/
noncomputable def pottsE5DegreeMarkersProgram :
    Program (List Unit × PlanarPottsInput) (List Unit)
      (prodBitEncoding U pottsInputBitEncoding) U := by
  let Input := prodBitEncoding U pottsInputBitEncoding
  let width : Program _ (List Unit) Input U :=
    projectFirst U pottsInputBitEncoding
  let source : Program _ PlanarPottsInput Input
      pottsInputBitEncoding :=
    projectSecond U pottsInputBitEncoding
  let edges := pottsSourceEdgeMarkersProgram.comp source
  let one := constant Input U [()]
  let two := constant Input U [(), ()]
  let four := constant Input U [(), (), (), ()]
  let widthPlusOne :=
    (appendFramedList unitBitEncoding).comp
      (width.fanout one)
  let square := markerProductProgram.comp
    (width.fanout width)
  let squareEdges := markerProductProgram.comp
    (square.fanout edges)
  let first := markerProductProgram.comp
    (two.fanout squareEdges)
  let widthProduct := markerProductProgram.comp
    (width.fanout widthPlusOne)
  let widthProductEdges := markerProductProgram.comp
    (widthProduct.fanout edges)
  let redTwice := markerProductProgram.comp
    (two.fanout widthProductEdges)
  let pathLength := markerProductProgram.comp
    (four.fanout squareEdges)
  let second := markerProductProgram.comp
    (redTwice.fanout pathLength)
  exact (appendFramedList unitBitEncoding).comp
    (first.fanout second)

theorem pottsE5DegreeMarkersProgram_length
    (width : List Unit) (source : PlanarPottsInput) :
    (pottsE5DegreeMarkersProgram.run (width, source)).length =
      pottsE5FlowTargetDegree width.length source.val.edgeCount := by
  simp only [pottsE5DegreeMarkersProgram, Program.comp_run,
    Program.fanout_run, projectFirst_run, projectSecond_run,
    constant_run, appendFramedList_run,
    markerProductProgram_length,
    pottsSourceEdgeMarkersProgram_run,
    List.length_replicate, List.length_append,
    List.length_cons, List.length_nil]
  rw [planarPottsSortedEdgeRepresentatives_length]
  rw [planarPottsEdgeRepresentatives_card_eq_edgeCount
    source.val source.property.1]
  unfold pottsE5FlowTargetDegree
  ring

/-- Every output frame is a unit marker, so the length theorem fixes
the complete output word. -/
theorem pottsE5DegreeMarkersProgram_run
    (width : List Unit) (source : PlanarPottsInput) :
    pottsE5DegreeMarkersProgram.run (width, source) =
      List.replicate
        (pottsE5FlowTargetDegree width.length source.val.edgeCount) () := by
  have hunit (row : List Unit) :
      row = List.replicate row.length () := by
    induction row with
    | nil => rfl
    | cons head tail ih =>
        cases head
        simpa only [List.length_cons, List.replicate_succ,
          List.cons.injEq, true_and] using ih
  rw [hunit (pottsE5DegreeMarkersProgram.run (width, source)),
    pottsE5DegreeMarkersProgram_length]

end Undec.Core.Holant.Bridge
