module

public import Undec.Core.Holant.Problem.NumberedThreeColouringHalfMatrixSchedule
public import Undec.Core.Holant.Complexity.Structured.GeometricPowerFromFrames
public import Undec.Core.Holant.Complexity.Structured.FramedListMap
public import Undec.Core.Holant.Complexity.Structured.Constant
public import Mathlib.Tactic

/-!
# Source-paid factor for the lower-triangular crossing cells

Each actual schedule entry pays for one doubling. The program first maps
the framed cell list to one fixed natural marker per cell, then reuses the
geometric fold. It accepts arbitrary explicit cell schedules; composing
with the public graph schedule gives the factor for precisely the boxes
printed by the half-matrix compiler. The output has exactly one more bit
than the number of cells, so a binary vertex count alone cannot hide an
exponential output cost.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.NumberedThreeColouringHalfMatrixCellPowerProgram

open Undec.Core.Holant.Complexity.Structured
open NumberedThreeColouringHalfMatrixSchedule

local notation "N" => natBitEncoding
local notation "Cell" => prodBitEncoding N N
local notation "Mark" => prodBitEncoding Cell boolBitEncoding
local notation "Marks" => listBitEncoding Mark
local notation "Markers" => listBitEncoding N
local notation "Graph" => numberedThreeColouringBitEncoding

/-- Replace every printed crossing-cell request by one physical marker. -/
noncomputable def cellMarkers :
    Program (List ((ℕ × ℕ) × Bool)) (List ℕ) Marks Markers :=
  mapFramedList (constant Mark N 0)

@[simp] theorem cellMarkers_run
    (cells : List ((ℕ × ℕ) × Bool)) :
    cellMarkers.run cells = cells.map (fun _ => 0) := by
  rfl

/-- One factor two for each entry in an explicitly supplied cell list. -/
noncomputable def explicitCellPower :
    Program (List ((ℕ × ℕ) × Bool)) ℕ Marks N :=
  geometricPowerFromFramedLength.comp cellMarkers

@[simp] theorem explicitCellPower_run
    (cells : List ((ℕ × ℕ) × Bool)) :
    explicitCellPower.run cells = 2 ^ cells.length := by
  simp [explicitCellPower]

/-- The exact binary output cost is paid by the physical cell frames. -/
theorem explicitCellPower_output_bits
    (cells : List ((ℕ × ℕ) × Bool)) :
    (N).size (explicitCellPower.run cells) = cells.length + 1 := by
  rw [explicitCellPower_run, natBitEncoding_size_eq_natSize]
  exact Nat.size_pow

/-- Compose the physical doubling fold with the already costed public
half-matrix schedule, including its occupied-cell flags. -/
noncomputable def graphCellPower :
    Program NumberedThreeColouringGraph ℕ Graph N :=
  explicitCellPower.comp graphHalfMatrixScheduleProgram

@[simp] theorem graphCellPower_run
    (graph : NumberedThreeColouringGraph) :
    graphCellPower.run graph =
      2 ^ (graphHalfMatrixScheduleProgram.run graph).length := by
  simp [graphCellPower]

theorem graphCellPower_eq_halfMatrixCells
    (graph : NumberedThreeColouringGraph) :
    graphCellPower.run graph =
      2 ^ (halfMatrixCells graph.vertexCount).length := by
  rw [graphCellPower_run, graphHalfMatrixScheduleProgram_run]
  simp [halfMatrixSchedule]

theorem graphCellPower_positive
    (graph : NumberedThreeColouringGraph) :
    0 < graphCellPower.run graph := by
  rw [graphCellPower_run]
  positivity

/-- The exact output length, followed by its public unary-width bound. -/
theorem graphCellPower_output_bits
    (graph : NumberedThreeColouringGraph) :
    (N).size (graphCellPower.run graph) =
      (graphHalfMatrixScheduleProgram.run graph).length + 1 := by
  rw [graphCellPower_run, natBitEncoding_size_eq_natSize]
  exact Nat.size_pow

theorem graphCellPower_output_bits_le_square
    (graph : NumberedThreeColouringGraph) :
    (N).size (graphCellPower.run graph) ≤
      graph.vertexCount * graph.vertexCount + 1 := by
  rw [graphCellPower_output_bits]
  exact Nat.add_le_add_right (graphHalfMatrixSchedule_length_le_square graph) 1

/-- The structured composition supplies the standard-TM2 polynomial
time and polynomial output-size witnesses on the official graph word. -/
theorem graphCellPower_polytime :
    Undec.Core.Holant.Complexity.PolytimeComputable
      Graph N graphCellPower.run :=
  graphCellPower.polytime

theorem graphCellPower_outputSize :
    Undec.Core.Holant.Complexity.PolynomialOutputSize
      Graph N graphCellPower.run :=
  graphCellPower.outputSize

end Undec.Core.Holant.Problem.NumberedThreeColouringHalfMatrixCellPowerProgram
