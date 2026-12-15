module

public import Undec.Core.Holant.Bridge.GadgetGuardedFoldBound
public import Undec.Core.Holant.Bridge.GadgetFoldInputMachine

/-!
# The costed complete gadget-substitution fold

The arbitrary-state prefix envelope instantiates the standard threaded
TM2 host. Composing it with the costed positive-host input assembler gives
one program that eliminates every foreign label and retains the ordered
correction factors, including the exact scalar semantics proved for the
semantic fold.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Complexity.TM2ThreadedListFold
open Undec.Core.Holant.Encoding

variable {d : ℕ} (P : Presentation d)
variable (newLeft newRight : List (Statement.Signature P.K d))
variable (family : FixedPaletteSubstitution P newLeft newRight)

/-- Standard polynomial-time TM2 for the complete anchored factor fold. -/
noncomputable def guardedFactorFoldProgram
    (bound : ℕ)
    (hbound : family.StructuralBound P newLeft newRight bound) :
    Program
      (GuardedFactorState P newLeft newRight × List Unit)
      (GuardedFactorState P newLeft newRight)
      (inputEncoding
        (guardedFactorStateBitEncoding P newLeft newRight)
        unitBitEncoding)
      (guardedFactorStateBitEncoding P newLeft newRight) :=
  threadedListFold
    (guardedFactorStateBitEncoding P newLeft newRight)
    unitBitEncoding
    (guardedFactorStepProgram P newLeft newRight family)
    (2 * guardedHostSizeCoefficient
        P newLeft newRight bound * 512 +
      2 * guardedFactorBitBound
        P newLeft newRight family + 10) 9
    (guardedFactorStep_prefixBound
      P newLeft newRight family bound hbound)

@[simp]
theorem guardedFactorFoldProgram_run
    (bound : ℕ)
    (hbound : family.StructuralBound P newLeft newRight bound)
    (input : GuardedFactorState P newLeft newRight × List Unit) :
    (guardedFactorFoldProgram
      P newLeft newRight family bound hbound).run input =
    guardedFactorStateAfter
      P newLeft newRight family input.1 input.2 :=
  rfl

/-- Complete costed fold from one positive closed extended-palette host. -/
noncomputable def positiveFactorFoldProgram :
    Program
      (PositiveClosedPaletteHost P newLeft newRight)
      (GuardedFactorState P newLeft newRight)
      (positiveClosedPaletteHostBitEncoding P newLeft newRight)
      (guardedFactorStateBitEncoding P newLeft newRight) :=
  let h := family.exists_structuralBound P newLeft newRight
  (guardedFactorFoldProgram
    P newLeft newRight family
      (Classical.choose h) (Classical.choose_spec h)).comp
        (positiveFactorFoldInputProgram P newLeft newRight)

/-- The complete costed fold computes the exact semantic elimination
state; the current code has source-palette support and its factor list
has the proved projective correction equation. -/
theorem positiveFactorFoldProgram_run
    (input : PositiveClosedPaletteHost P newLeft newRight) :
    (positiveFactorFoldProgram
      P newLeft newRight family).run input =
      positiveFactorFoldOutput
        P newLeft newRight family input := by
  simp only [positiveFactorFoldProgram, Program.comp_run,
    guardedFactorFoldProgram_run]
  exact positiveFactorFoldInput_semantics
    P newLeft newRight family input

end Undec.Core.Holant.Bridge
