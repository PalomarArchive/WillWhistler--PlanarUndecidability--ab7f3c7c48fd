module

public import Undec.Core.Holant.Problem.NumberedThreeColouringHuntFullJoinFoldProgram
public import Undec.Core.Holant.Problem.PlanarPottsPublicWordSerializer
public import Undec.Core.Holant.Bridge.PottsTemperatureQueryMachine
public import Undec.Core.Holant.Complexity.Structured.Conditional
public import Undec.Core.Holant.Complexity.Structured.FramedListLength
public import Undec.Core.Holant.Complexity.Structured.FramedListAppend
public import Undec.Core.Holant.Complexity.Structured.UnaryConversion
public import Undec.Core.Holant.Complexity.Structured.Natural
public import Undec.Core.Holant.Complexity.EncodingTransport

/-!
# Conditional public planar Potts query compiler from the Hunt grid

The numeric Hunt grid writer prints an official Potts query word with
a source-paid standard-TM2 machine. A supplied `IsPlane` proof for the
joined map at widths at least two turns those bytes into a typed
`PlanarPottsInput` program. Width zero or one takes a fixed 64-dart
plane crossover as a total default because its cell forest is empty.
The global grid's plane certificate remains an explicit hypothesis.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.NumberedThreeColouringHuntCellTablesProgram

open Undec.Core.Holant.Problem
open Undec.Core.Holant.Problem.Potts
open Undec.Core.Holant.Statement
open Undec.Core.Holant.Bridge
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Source
open NumberedThreeColouringHalfMatrixSchedule

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

local notation "N" => natBitEncoding
private abbrev NL := listBitEncoding N
private abbrev Rows := prodBitEncoding NL NL
local notation "B" => alphabetWordBitEncoding
local notation "G" => numberedThreeColouringBitEncoding

private noncomputable def graphHuntOutputRows :
    Program NumberedThreeColouringGraph
      (List ℕ × List ℕ) G Rows :=
  graphHuntFullJoinFoldProgram

private noncomputable def graphHuntOutputRotation :
    Program NumberedThreeColouringGraph (List ℕ) G NL :=
  (projectFirst NL NL).comp graphHuntOutputRows

private noncomputable def graphHuntOutputDartCount :
    Program NumberedThreeColouringGraph ℕ G N :=
  unaryToBinary.comp
    ((framedListLengthUnary N).comp graphHuntOutputRotation)

private noncomputable def graphHuntOutputWholeTable :
    Program NumberedThreeColouringGraph (List ℕ) G NL :=
  (appendFramedList N).comp graphHuntOutputRows

/-- Source-paid public count and concatenated table word for the
Hunt grid's exact numeric join fold. -/
@[no_expose]
noncomputable def graphHuntGridPublicWordProgram :
    Program NumberedThreeColouringGraph
      (List Alphabet) G B :=
  publicFieldsWord.comp
    (graphHuntOutputDartCount.fanout graphHuntOutputWholeTable)

@[simp] theorem graphHuntGridPublicWordProgram_run
    (graph : NumberedThreeColouringGraph) :
    graphHuntGridPublicWordProgram.run graph =
      let rows := graphHuntFullJoinFoldProgram.run graph
      encodePair encodeNat (encodeList encodeNat)
        (rows.1.length, rows.1 ++ rows.2) := by
  have happend (rows : List ℕ × List ℕ) :
      (appendFramedList N).run rows = rows.1 ++ rows.2 := by
    rcases rows with ⟨first, second⟩
    rfl
  simp [graphHuntGridPublicWordProgram,
    graphHuntOutputDartCount, graphHuntOutputWholeTable,
    graphHuntOutputRotation, graphHuntOutputRows,
    publicFieldsWord_run, happend]

/-- Exact official word, conditional only on a certificate for the
already constructed whole-grid map. -/
theorem graphHuntGridPublicWordProgram_official
    (graph : NumberedThreeColouringGraph)
    (hplane : (graphHuntFullJoinedMap graph).val.IsPlane) :
    graphHuntGridPublicWordProgram.run graph =
      encodePlanarPottsInput
        ⟨(graphHuntFullJoinedMap graph).val, hplane⟩ := by
  rw [graphHuntGridPublicWordProgram_run,
    graphHuntFullJoinFoldProgram_raw]
  simp [rawPottsTables, encodePlanarPottsInput]

private noncomputable def graphHuntWidth :
    Program NumberedThreeColouringGraph ℕ G N :=
  unaryToBinary.comp
    ((projectFirst unaryNatBitEncoding (listBitEncoding N)).comp
      NumberedThreeColouringPublicParser.graphUnaryFieldsProgram)

@[simp] private theorem graphHuntWidth_run
    (graph : NumberedThreeColouringGraph) :
    graphHuntWidth.run graph = graph.vertexCount := by
  simp [graphHuntWidth]

/-- The physical lower-triangular schedule has at least one cell
exactly for graph widths greater than one. -/
private noncomputable def graphHuntHasCells :
    Program NumberedThreeColouringGraph Bool G boolBitEncoding :=
  lessThan.comp
    ((constant G N 1).fanout graphHuntWidth)

@[simp] private theorem graphHuntHasCells_run
    (graph : NumberedThreeColouringGraph) :
    graphHuntHasCells.run graph = decide (1 < graph.vertexCount) := by
  simp [graphHuntHasCells]

/-- An all-input source-paid word printer. It selects the exact joined
grid word when cells exist and a fixed valid plane-map word otherwise. -/
@[no_expose]
noncomputable def graphHuntPlanarizerWordProgram :
    Program NumberedThreeColouringGraph
      (List Alphabet) G B :=
  (selectByBool B).comp
    (graphHuntHasCells.fanout
      (graphHuntGridPublicWordProgram.fanout
        (constant G B (encodePlanarPottsInput huntWeakCrossoverInput))))

@[simp] theorem graphHuntPlanarizerWordProgram_run
    (graph : NumberedThreeColouringGraph) :
    graphHuntPlanarizerWordProgram.run graph =
      if 1 < graph.vertexCount then
        graphHuntGridPublicWordProgram.run graph
      else encodePlanarPottsInput huntWeakCrossoverInput := by
  simp [graphHuntPlanarizerWordProgram]

/-- The exact typed output from a whole-grid planarity certificate for
each nonempty schedule. -/
noncomputable def graphHuntPlanarizerOutput
    (hplane : ∀ graph : NumberedThreeColouringGraph,
      1 < graph.vertexCount →
        (graphHuntFullJoinedMap graph).val.IsPlane)
    (graph : NumberedThreeColouringGraph) :
    PlanarPottsInput :=
  if h : 1 < graph.vertexCount then
    ⟨(graphHuntFullJoinedMap graph).val, hplane graph h⟩
  else huntWeakCrossoverInput

theorem graphHuntPlanarizerWordProgram_official
    (hplane : ∀ graph : NumberedThreeColouringGraph,
      1 < graph.vertexCount →
        (graphHuntFullJoinedMap graph).val.IsPlane)
    (graph : NumberedThreeColouringGraph) :
    graphHuntPlanarizerWordProgram.run graph =
      encodePlanarPottsInput
        (graphHuntPlanarizerOutput hplane graph) := by
  by_cases h : 1 < graph.vertexCount
  · rw [graphHuntPlanarizerWordProgram_run]
    simp only [ite_eq_left h]
    simp only [graphHuntPlanarizerOutput, dite_eq_left h]
    exact graphHuntGridPublicWordProgram_official graph (hplane graph h)
  · simp [graphHuntPlanarizerWordProgram_run,
      graphHuntPlanarizerOutput, h]

/-- A genuine standard-TM2 program into the challenge's typed planar
Potts source. Its implementation is the public word printer above;
the supplied map proof is erased from the output encoding. -/
noncomputable def graphHuntPlanarizerProgram
    (hplane : ∀ graph : NumberedThreeColouringGraph,
      1 < graph.vertexCount →
        (graphHuntFullJoinedMap graph).val.IsPlane) :
    Program NumberedThreeColouringGraph PlanarPottsInput
      G pottsInputBitEncoding := by
  let raw := graphHuntPlanarizerWordProgram
  let output := graphHuntPlanarizerOutput hplane
  have hword (graph : NumberedThreeColouringGraph) :
      (B).encode (raw.run graph) =
        pottsInputBitEncoding.encode (output graph) := by
    change (B).encode (raw.run graph) =
      (B).encode (encodePlanarPottsInput (output graph))
    rw [graphHuntPlanarizerWordProgram_official hplane graph]
  exact {
    run := output
    outputSize := PolynomialOutputSize.transport_encoding
      (inputMap := id) (function := output)
      (raw := raw.outputSize)
      (by intro _; rfl) hword
    polytime := PolytimeComputable.transport_encoding
      (inputMap := id) (function := output)
      (raw := raw.polytime)
      (by intro _; rfl) hword }

@[simp] theorem graphHuntPlanarizerProgram_run
    (hplane : ∀ graph : NumberedThreeColouringGraph,
      1 < graph.vertexCount →
        (graphHuntFullJoinedMap graph).val.IsPlane)
    (graph : NumberedThreeColouringGraph) :
    (graphHuntPlanarizerProgram hplane).run graph =
      graphHuntPlanarizerOutput hplane graph := rfl

end Undec.Core.Holant.Problem.NumberedThreeColouringHuntCellTablesProgram
