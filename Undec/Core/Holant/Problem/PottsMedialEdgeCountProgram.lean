module

public import Undec.Core.Holant.Problem.PottsMedialTurnRowsProgram
public import Undec.Core.Holant.Complexity.Structured.NaturalMultiplication

/-!
# Source-paid medial edge count

The public rotation row pays for its dart count. At fixed width `u`,
the medial code has `2*n*u` numbered edges.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.PottsMedial

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Bridge
open Undec.Core.Holant.Complexity.Structured

local notation "N" => natBitEncoding
private abbrev NL := listBitEncoding N
local notation "Source" => pottsInputBitEncoding

private noncomputable def sourceRotationRow :
    Program PlanarPottsInput (List ℕ) Source NL :=
  (projectFirst NL NL).comp pottsBitizedSourceTablesProgram

/-- Standard-TM2 edge-count word for the exact physical medial code. -/
@[no_expose]
noncomputable def numericMedialEdgeCountProgram (u : ℕ) :
    Program PlanarPottsInput ℕ Source N :=
  multiplication.comp
    (((Potts.numericDoubleProgram.comp
      ((lengthFramedList N).comp sourceRotationRow))).fanout
      (constant Source N u))

theorem numericMedialEdgeCountProgram_run
    (u : ℕ) (input : PlanarPottsInput) :
    (numericMedialEdgeCountProgram u).run input =
      2 * input.val.dartCount * u := by
  simp [numericMedialEdgeCountProgram, sourceRotationRow,
    Potts.numericPottsTables]

theorem numericMedialEdgeCountProgram_polytime
    (u : ℕ) :
    Undec.Core.Holant.Complexity.PolytimeComputable Source N
      (numericMedialEdgeCountProgram u).run :=
  (numericMedialEdgeCountProgram u).polytime

end Undec.Core.Holant.Problem.PottsMedial
