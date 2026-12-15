module

public import Undec.Core.Holant.Problem.PlanarThreeColouringsConditionalComplete
public import Undec.Core.Holant.Complexity.Structured.NaturalDivision

/-!
# Source-computable normalization for planar three-colouring hardness

A planarizer need only preserve the source count up to a positive factor
computed from the source instance. The checked recovery program divides
the oracle answer by that factor. In particular, a crossover with a
constant local multiplicity can be used once its number of occurrences
is computed by a costed source program.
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

noncomputable def positiveOneInThreeVariableFactorRecoverProgram
    (factor : Program PositiveOneInThreeCNF ℕ S N) :
    Program (PositiveOneInThreeCNF × ℕ) ℕ
      (prodBitEncoding S N) N := by
  let Input := prodBitEncoding S N
  let source : Program _ _ Input S := projectFirst S N
  let answer : Program _ _ Input N := projectSecond S N
  let divisor : Program _ _ Input N := factor.comp source
  let quotient := naturalDivMod.comp (answer.fanout divisor)
  exact (projectFirst N N).comp quotient

@[simp] theorem positiveOneInThreeVariableFactorRecoverProgram_run
    (factor : Program PositiveOneInThreeCNF ℕ S N)
    (formula : PositiveOneInThreeCNF) (answer : ℕ) :
    (positiveOneInThreeVariableFactorRecoverProgram factor).run
      (formula, answer) = answer / factor.run formula := by
  simp [positiveOneInThreeVariableFactorRecoverProgram]

noncomputable def positiveOneInThreeVariableFactorRecovery
    (compiler : Program PositiveOneInThreeCNF PlanarPottsInput S P)
    (factor : Program PositiveOneInThreeCNF ℕ S N)
    (hpositive : ∀ formula, 0 < factor.run formula)
    (hcount : ∀ formula,
      planarThreeColouringCount (compiler.run formula) =
        factor.run formula * PositiveOneInThreeCNF.count formula) :
    ProgramRecovery S P N N
      PositiveOneInThreeCNF.count
      planarThreeColouringCount where
  transformProgram := compiler
  recoverProgram := positiveOneInThreeVariableFactorRecoverProgram factor
  correct formula := by
    rw [positiveOneInThreeVariableFactorRecoverProgram_run,
      hcount formula]
    exact Nat.mul_div_cancel_left
      (PositiveOneInThreeCNF.count formula) (hpositive formula)

theorem planarThreeColouringsSharpPComplete_of_variableFactorProgram
    (compiler : Program PositiveOneInThreeCNF PlanarPottsInput S P)
    (factor : Program PositiveOneInThreeCNF ℕ S N)
    (hpositive : ∀ formula, 0 < factor.run formula)
    (hcount : ∀ formula,
      planarThreeColouringCount (compiler.run formula) =
        factor.run formula * PositiveOneInThreeCNF.count formula) :
    PlanarThreeColouringsSharpPComplete :=
  planarThreeColouringsSharpPComplete_of_positiveOneInThreeRecovery
    (positiveOneInThreeVariableFactorRecovery
      compiler factor hpositive hcount)

end Undec.Core.Holant.Problem
