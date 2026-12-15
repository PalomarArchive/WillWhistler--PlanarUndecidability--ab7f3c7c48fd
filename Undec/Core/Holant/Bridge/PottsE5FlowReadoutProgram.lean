module

public import Undec.Core.Holant.Bridge.PottsE5DegreeMarkersProgram
public import Undec.Core.Holant.Bridge.PottsSeriesFlowCoefficientProgram

/-!
# Source-paid E5 flow-coefficient readout

The unary width and source edge occurrences print the selected degree
markers. A separately supplied public output map and its genuine
chromatic series answers then determine the exact intrinsic flow
coefficient. The radial graph construction and its selected-circuit
identity are independent of this arithmetic readout.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

set_option maxHeartbeats 1000000

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Problem
open Undec.Core.Holant.Problem.Potts
open Undec.Core.Holant.Complexity.Structured

local notation "U" => listBitEncoding unitBitEncoding
local notation "WidthSource" =>
  prodBitEncoding U pottsInputBitEncoding

/-- The fixed-`q` readout takes physical width, source map, output
map, and exact chromatic oracle answer row. -/
noncomputable def pottsE5FlowReadoutProgram
    (q : ℕ) (P : Presentation q) :
    Program
      ((List Unit × PlanarPottsInput) ×
        (PlanarPottsInput × List ℕ)) ℚ
      (prodBitEncoding WidthSource
        (prodBitEncoding pottsInputBitEncoding
          (listBitEncoding natBitEncoding)))
      ratBitEncoding := by
  let Answers := listBitEncoding natBitEncoding
  let OutputAnswers := prodBitEncoding pottsInputBitEncoding Answers
  let widthSource : Program _ (List Unit × PlanarPottsInput)
      (prodBitEncoding WidthSource OutputAnswers) WidthSource :=
    projectFirst WidthSource OutputAnswers
  let outputAnswers : Program _ (PlanarPottsInput × List ℕ)
      (prodBitEncoding WidthSource OutputAnswers) OutputAnswers :=
    projectSecond WidthSource OutputAnswers
  let degree := pottsE5DegreeMarkersProgram.comp widthSource
  exact (pottsChromaticFlowCoefficientFromSourceProgram q P).comp
    (degree.fanout outputAnswers)

theorem pottsE5FlowReadoutProgram_run
    (q : ℕ) (P : Presentation q)
    (width : List Unit) (source output : PlanarPottsInput)
    (answers : List ℕ) :
    (pottsE5FlowReadoutProgram q P).run
      ((width, source), (output, answers)) =
      (pottsChromaticFlowCoefficientFromSourceProgram q P).run
        (pottsE5DegreeMarkersProgram.run (width, source),
          (output, answers)) := by
  simp [pottsE5FlowReadoutProgram]

/-- Exact readout at the E5 target degree for genuine chromatic
series-query answers. -/
theorem pottsE5FlowReadoutProgram_correct
    (q : ℕ) (hq : 4 ≤ q) (P : Presentation q)
    (k : ℕ) (source output : PlanarPottsInput) :
    (pottsE5FlowReadoutProgram q P).run
      ((List.replicate k (), source),
        (output,
          (seriesSampleQueryListProgram.run output).map
            (planarQColouringCount q))) =
      ((flowSupportPolynomial (q : ℤ)
        (planarPottsEdgeRepresentatives output.val)
        (planarPottsSubsetGraphicRank output)).coeff
          (pottsE5FlowTargetDegree k source.val.edgeCount) : ℚ) := by
  rw [pottsE5FlowReadoutProgram_run,
    pottsE5DegreeMarkersProgram_run]
  simp only [List.length_replicate]
  exact pottsChromaticFlowCoefficientFromSourceProgram_correct
    q hq P output
      (pottsE5FlowTargetDegree k source.val.edgeCount)

end Undec.Core.Holant.Bridge
