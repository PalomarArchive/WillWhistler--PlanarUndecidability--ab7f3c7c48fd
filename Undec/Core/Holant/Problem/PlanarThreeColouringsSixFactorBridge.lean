module

public import Undec.Core.Holant.Problem.PlanarThreeColouringsConditionalComplete
public import Undec.Core.Holant.Problem.PlanarPottsColourFactorRecovery

/-!
# The precise six-frame obligation for the planar colouring anchor

The geometric construction may give six colourings per satisfying
positive one-in-three assignment, one for each global permutation of
the three colours. A costed compiler to certified planar maps and that
one exact count equation suffice for the already checked completeness
adapter. Division by six is an actual standard-bit polynomial-time
recovery program, including on zero answers.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Bridge
open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Reduction.Exact

local notation "N" => natBitEncoding
local notation "S" =>
  PositiveOneInThreeHardness.targetEncoding
local notation "P" => pottsInputBitEncoding

/-- Recover the positive one-in-three answer from the single planar
three-colouring answer by exact division by six. -/
noncomputable def positiveOneInThreeSixRecoverProgram :
    Program (PositiveOneInThreeCNF × ℕ) ℕ
      (prodBitEncoding S N) N := by
  let Input := prodBitEncoding S N
  let answer : Program _ _ Input N := projectSecond S N
  let markers : Program _ _ Input (listBitEncoding N) :=
    constant Input (listBitEncoding N) []
  exact PlanarPottsColourFactorRecovery.recover.comp
    (markers.fanout answer)

@[simp] theorem positiveOneInThreeSixRecoverProgram_run
    (formula : PositiveOneInThreeCNF) (answer : ℕ) :
    positiveOneInThreeSixRecoverProgram.run
      (formula, answer) = answer / 6 := by
  simp [positiveOneInThreeSixRecoverProgram,
    PlanarPottsColourFactorRecovery.recover_run]

/-- A costed plane-map compiler with the six-frame counting equation
constructs the exact source-to-Potts `ProgramRecovery`. Its output type
already includes connected plane-map certification. -/
noncomputable def positiveOneInThreeSixFactorRecovery
    (compiler : Program PositiveOneInThreeCNF PlanarPottsInput S P)
    (hcount : ∀ formula,
      planarThreeColouringCount (compiler.run formula) =
        6 * PositiveOneInThreeCNF.count formula) :
    ProgramRecovery S P N N
      PositiveOneInThreeCNF.count
      planarThreeColouringCount where
  transformProgram := compiler
  recoverProgram := positiveOneInThreeSixRecoverProgram
  correct formula := by
    rw [positiveOneInThreeSixRecoverProgram_run,
      hcount formula]
    exact Nat.mul_div_cancel_left
      (PositiveOneInThreeCNF.count formula) (by omega)

/-- The same two concrete geometric obligations discharge the named
sharp-#P-complete planar three-colouring anchor. -/
theorem planarThreeColouringsSharpPComplete_of_sixFactorProgram
    (compiler : Program PositiveOneInThreeCNF PlanarPottsInput S P)
    (hcount : ∀ formula,
      planarThreeColouringCount (compiler.run formula) =
        6 * PositiveOneInThreeCNF.count formula) :
    PlanarThreeColouringsSharpPComplete :=
  planarThreeColouringsSharpPComplete_of_positiveOneInThreeRecovery
    (positiveOneInThreeSixFactorRecovery compiler hcount)

end Undec.Core.Holant.Problem
