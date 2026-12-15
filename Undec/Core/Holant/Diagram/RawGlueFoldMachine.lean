module

public import Undec.Core.Holant.Diagram.RawGlueFoldMachineBound
public import Undec.Core.Holant.Diagram.RawGlueMachineFields
public import Undec.Core.Holant.Diagram.RawGlueFoldSize

/-!
# Physically driven finite TM2 for bounded interface gluing

This machine scans the original boundary-flag table exactly once.  Its
certified conditional step performs one pair glue while interface arity
remains, then becomes the identity.  The public program is total on all raw
inputs.  It agrees with the specified recursive raw fold when the requested
arity is no greater than the physical boundary-table length, the condition
supplied by valid typed interface codes.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.RawShapeCode

open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Complexity.TM2ThreadedListFold

private abbrev indexPairEncoding : BitEncoding (ℕ × ℕ) :=
  prodBitEncoding natBitEncoding natBitEncoding

private abbrev boundaryRowEncoding : BitEncoding (List ℕ) :=
  listBitEncoding natBitEncoding

private noncomputable def inputCodeProgram :
    Program GlueInterfaceInput RawShapeCode
      glueInterfaceInputBitEncoding bitEncoding :=
  projectFirst bitEncoding indexPairEncoding

private noncomputable def inputCountsProgram :
    Program GlueInterfaceInput (ℕ × ℕ)
      glueInterfaceInputBitEncoding indexPairEncoding :=
  projectSecond bitEncoding indexPairEncoding

private noncomputable def initialStateProgram :
    Program GlueInterfaceInput GlueFoldMachineState
      glueInterfaceInputBitEncoding
      glueFoldMachineStateEncoding :=
  inputCountsProgram.fanout inputCodeProgram

private noncomputable def originalBoundaryRowProgram :
    Program GlueInterfaceInput (List ℕ)
      glueInterfaceInputBitEncoding
      boundaryRowEncoding :=
  (fixedNaturalRowProgram 7).comp inputCodeProgram

/-- The generic threaded host instantiated with the certified pair-glue
step and the cubic bound for every intermediate state. -/
noncomputable def glueFoldThreadedProgram :
    Program (GlueFoldMachineState × List ℕ)
      GlueFoldMachineState
      (inputEncoding glueFoldMachineStateEncoding
        natBitEncoding)
      glueFoldMachineStateEncoding :=
  threadedListFold
    glueFoldMachineStateEncoding natBitEncoding
    glueFoldMachineStepProgram
    100 3
    glueFoldMachineStep_intermediateSizeBound

/-- Total finite machine using the physically present boundary table as
its driver.  On malformed inputs requesting too many glues it stops when
the table ends. -/
@[no_expose]
noncomputable def glueInterfaceBoundedProgram :
    Program GlueInterfaceInput RawShapeCode
      glueInterfaceInputBitEncoding bitEncoding :=
  (projectSecond indexPairEncoding bitEncoding).comp
    (glueFoldThreadedProgram.comp
      (initialStateProgram.fanout
        originalBoundaryRowProgram))

/-- On an input with enough physical boundary rows, the bounded machine
computes the exact specified raw interface fold. -/
theorem glueInterfaceBoundedProgram_run
    (code : RawShapeCode)
    (outer arity : ℕ)
    (henough : arity ≤ code.boundaryFlag.length) :
    glueInterfaceBoundedProgram.run
        (code, (outer, arity)) =
      glueInterface outer arity code := by
  have hfull :=
    glueFoldMachineStep_full
      outer arity code code.boundaryFlag henough
  have hsource :
      (initialStateProgram.fanout
          originalBoundaryRowProgram).run
            (code, (outer, arity)) =
        (((outer, arity), code),
          code.boundaryFlag) := by
    rfl
  change
    (glueFoldThreadedProgram.run
        ((initialStateProgram.fanout
          originalBoundaryRowProgram).run
            (code, (outer, arity)))).2 =
      glueInterface outer arity code
  rw [hsource]
  change
    (foldWords glueFoldMachineStep
        (((outer, arity), code),
          code.boundaryFlag)).2 =
      glueInterface outer arity code
  rw [foldWords_eq_stateAfter]
  exact congrArg Prod.snd hfull

end Undec.Core.Holant.Diagram.RawShapeCode
