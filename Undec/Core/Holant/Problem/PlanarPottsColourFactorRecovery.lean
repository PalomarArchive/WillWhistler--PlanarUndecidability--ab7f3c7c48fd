module

public import Undec.Core.Holant.Complexity.Structured.GeometricPowerFromFrames
public import Undec.Core.Holant.Complexity.Structured.NaturalDivision
public import Undec.Core.Holant.Complexity.Structured.Constant

/-!
# Exact costed recovery from standard three-colouring factors

A fixed reference triangle has six colourings. Each independently
free pendant choice contributes two. The exponent here is paid by an
actual framed marker list, so the factor and natural quotient are
computed by standard polynomial-time TM2 programs. The recovery law
also covers a zero source count.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.PlanarPottsColourFactorRecovery

open Undec.Core.Holant.Complexity.Structured

local notation "N" => natBitEncoding
local notation "M" => listBitEncoding N
local notation "I" => prodBitEncoding M N

/-- The source-paid multiplicative colouring factor. -/
noncomputable def factor : Program (List ℕ) ℕ M N :=
  geometricDoubleFoldProgram.comp
    ((constant M N 6).fanout (Program.identity M))

@[simp] theorem factor_run (markers : List ℕ) :
    factor.run markers = 6 * 2 ^ markers.length := by
  simp [factor]

/-- Divide one oracle answer by its source-paid triangle/pendant
factor using the checked binary long-division machine. -/
noncomputable def recover :
    Program (List ℕ × ℕ) ℕ I N := by
  let markers := projectFirst M N
  let answer := projectSecond M N
  let divisor := factor.comp markers
  let quotient := naturalDivMod.comp
    (answer.fanout divisor)
  exact (projectFirst N N).comp quotient

@[simp] theorem recover_run (markers : List ℕ) (answer : ℕ) :
    recover.run (markers, answer) =
      answer / (6 * 2 ^ markers.length) := by
  simp [recover]

/-- Exact count recovery for any output with the stated factor. -/
theorem recover_factor_count
    (markers : List ℕ) (count : ℕ) :
    recover.run
      (markers, (6 * 2 ^ markers.length) * count) =
      count := by
  rw [recover_run]
  exact Nat.mul_div_cancel_left count (by positivity)

end Undec.Core.Holant.Problem.PlanarPottsColourFactorRecovery
