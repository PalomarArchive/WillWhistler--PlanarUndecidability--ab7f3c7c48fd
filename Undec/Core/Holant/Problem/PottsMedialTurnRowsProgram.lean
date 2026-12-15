module

public import Undec.Core.Holant.Problem.PottsMedialTurnRowProgram
public import Undec.Core.Holant.Complexity.Structured.FramedListCartesian
public import Undec.Core.Holant.Complexity.Structured.FramedListLength
public import Undec.Core.Holant.Complexity.Structured.UnaryRange
public import Undec.Core.Holant.Complexity.Structured.UnaryBoundedConversion

/-!
# Source-paid list of medial equality turns

The source rotation row pays for the dart range. The fixed width pays
for the strand range. Their physical Cartesian product is traversed
once to print each binary equality turn in dart-major order.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.PottsMedial

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Bridge
open Undec.Core.Holant.Complexity.Structured

private abbrev N := natBitEncoding
private abbrev NL := listBitEncoding N
private abbrev NN := prodBitEncoding N N
local notation "Source" => pottsInputBitEncoding

private noncomputable def turnRotationRow :
    Program PlanarPottsInput (List ℕ) Source NL :=
  (projectFirst NL NL).comp pottsBitizedSourceTablesProgram

private noncomputable def turnDartRange :
    Program PlanarPottsInput (List ℕ) Source NL :=
  unaryRange.comp
    ((framedListLengthUnary N).comp turnRotationRow)

private noncomputable def turnWidthRange (u : ℕ) :
    Program PlanarPottsInput (List ℕ) Source NL :=
  constant Source NL (List.range u)

private noncomputable def turnSites (u : ℕ) :
    Program PlanarPottsInput (List (ℕ × ℕ))
      Source (listBitEncoding NN) :=
  (cartesianFramedList N N).comp
    (turnDartRange.fanout (turnWidthRange u))

/-- Standard-TM2 writer for all width-`u` equality turns. -/
@[no_expose]
noncomputable def numericTurnRowsProgram
    (u turnLabel : ℕ) :
    Program PlanarPottsInput (List NumericRow)
      Source (listBitEncoding numericRowBitEncoding) :=
  (retainedWordRow (numericTurnRowProgram u turnLabel)).comp
    ((Program.identity Source).fanout (turnSites u))

theorem numericTurnRowsProgram_run
    (u turnLabel : ℕ) (input : PlanarPottsInput) :
    (numericTurnRowsProgram u turnLabel).run input =
      (List.range input.val.dartCount).flatMap fun dart =>
        (List.range u).map
          (numericTurnRow (Potts.numericPottsTables input)
            u turnLabel dart) := by
  simp [numericTurnRowsProgram, turnSites, turnDartRange,
    turnRotationRow, turnWidthRange, Potts.numericPottsTables,
    List.map_flatMap, List.map_map, Function.comp_def]

theorem numericTurnRowsProgram_polytime
    (u turnLabel : ℕ) :
    Undec.Core.Holant.Complexity.PolytimeComputable
      Source (listBitEncoding numericRowBitEncoding)
      (numericTurnRowsProgram u turnLabel).run :=
  (numericTurnRowsProgram u turnLabel).polytime

end Undec.Core.Holant.Problem.PottsMedial
