module

public import Undec.Core.Holant.Bridge.GadgetFactorProductMachine
public import Undec.Core.Holant.Bridge.ChallengePaletteRawRecoveryOfficialMachine

/-!
# Costed source-palette query after gadget elimination

The complete fold returns a certified extended-palette host with zero
foreign labels. Reinterpreting that same raw-backed word as a source
palette code changes only its proof. The existing official recovery TM2
then emits one valid planar source-palette query. In parallel, the finite
product TM2 emits the exact scalar correction.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Encoding

variable {d : ℕ} (P : Presentation d)
variable (newLeft newRight : List (Statement.Signature P.K d))
variable (family : FixedPaletteSubstitution P newLeft newRight)

/-- The final source-palette certificate in the representation accepted
by the official closed-code recovery machine. -/
noncomputable def positiveFactorSourceCode
    (input : PositiveClosedPaletteHost P newLeft newRight) :
    ClosedPaletteCode P :=
  let final := positiveFactorFoldFinal
    P newLeft newRight family input
  ⟨final.code, final.plane, final.closed⟩

/-- The complete fold and zero-foreign reinterpretation supply a
standard polynomial-time source-palette code with the same bytes. -/
noncomputable def positiveFactorSourceCodeProgram :
    Program
      (PositiveClosedPaletteHost P newLeft newRight)
      (ClosedPaletteCode P)
      (positiveClosedPaletteHostBitEncoding P newLeft newRight)
      (closedPaletteCodeRawBackedBitEncoding P) := by
  let positive := positiveClosedPaletteHostBitEncoding
    P newLeft newRight
  let extended := closedPalettePlaneCodeBitEncoding
    (P.palette.extend newLeft newRight)
  let anchored := prodBitEncoding positive extended
  let factors := listBitEncoding (valueBitEncoding P)
  let raw : Program
      (PositiveClosedPaletteHost P newLeft newRight)
      (ClosedPalettePlaneCode (P.palette.extend newLeft newRight))
      positive extended :=
    (projectSecond positive extended).comp
      ((projectFirst anchored factors).comp
        (positiveFactorFoldProgram P newLeft newRight family))
  let function := positiveFactorSourceCode
    P newLeft newRight family
  have houtput (input : PositiveClosedPaletteHost
      P newLeft newRight) :
      extended.encode (raw.run input) =
        (closedPaletteCodeRawBackedBitEncoding P).encode
          (function input) := by
    have hrun := positiveFactorFoldProgram_run
      P newLeft newRight family input
    change closedLabelledRawBackedBitEncoding.encode
        ((positiveFactorFoldProgram
          P newLeft newRight family).run input).1.2.code = _
    rw [hrun]
    rfl
  refine {
    run := function
    outputSize := ?_
    polytime := ?_
  }
  · exact PolynomialOutputSize.transport_encoding
      id function (fun _ => rfl) houtput raw.outputSize
  · exact PolytimeComputable.transport_encoding
      id function (fun _ => rfl) houtput raw.polytime

/-- Official planar query obtained from the final source-palette code. -/
noncomputable def positiveFactorQueryProgram :
    Program
      (PositiveClosedPaletteHost P newLeft newRight)
      (PlaneInput P)
      (positiveClosedPaletteHostBitEncoding P newLeft newRight)
      (planeInputBitEncoding P) :=
  (recoverClosedPaletteInputOfficialProgram P).comp
    (positiveFactorSourceCodeProgram P newLeft newRight family)

/-- The query program returns the semantic final recovered query. -/
theorem positiveFactorQueryProgram_run
    (input : PositiveClosedPaletteHost P newLeft newRight) :
    (positiveFactorQueryProgram
      P newLeft newRight family).run input =
      (positiveFactorFoldFinal
        P newLeft newRight family input).recoveredInput P :=
  rfl

/-- One costed program emits both the source-palette query and the exact
projective correction scalar. -/
noncomputable def positiveFactorQueryAndScalarProgram :
    Program
      (PositiveClosedPaletteHost P newLeft newRight)
      (PlaneInput P × P.K)
      (positiveClosedPaletteHostBitEncoding P newLeft newRight)
      (prodBitEncoding (planeInputBitEncoding P)
        (valueBitEncoding P)) :=
  (positiveFactorQueryProgram P newLeft newRight family).fanout
    (positiveFactorProductProgram P newLeft newRight family)

/-- The costed pair satisfies the exact closed-diagram substitution
equation, including every projective gadget factor. -/
theorem positiveFactorQueryAndScalarProgram_value
    (input : PositiveClosedPaletteHost P newLeft newRight) :
    input.val.diagramValue =
      ((positiveFactorQueryAndScalarProgram
        P newLeft newRight family).run input).2 *
        (positiveFactorFoldFinal
          P newLeft newRight family input).diagramValue := by
  change input.val.diagramValue =
    (positiveFactorProductProgram
      P newLeft newRight family).run input *
        (positiveFactorFoldFinal
          P newLeft newRight family input).diagramValue
  rw [positiveFactorProductProgram_run]
  exact positiveFactorFoldFinal_value
    P newLeft newRight family input

/-- The actual challenge query equation includes the free-circle
factors on both sides. The costed pair supplies the query and all gadget
scalars; the circle counts remain available in the input and final codes. -/
theorem positiveFactorQueryAndScalarProgram_holant
    (input : PositiveClosedPaletteHost P newLeft newRight) :
    (d : P.K) ^ input.val.code.shape.circles *
        holant (P.palette.extend newLeft newRight)
          (input.val.recoveredInput (P.extend newLeft newRight)).val =
      ((positiveFactorQueryAndScalarProgram
        P newLeft newRight family).run input).2 *
        ((d : P.K) ^
          (positiveFactorFoldFinal
            P newLeft newRight family input).code.shape.circles *
          planarHolantTarget P
            ((positiveFactorQueryAndScalarProgram
              P newLeft newRight family).run input).1) := by
  let final := positiveFactorFoldFinal
    P newLeft newRight family input
  let result := (positiveFactorQueryAndScalarProgram
    P newLeft newRight family).run input
  have hinput := input.val.diagramValue_eq_recoveredInput
    (P.extend newLeft newRight)
  change input.val.diagramValue =
    (d : P.K) ^ input.val.code.shape.circles *
      holant (P.palette.extend newLeft newRight)
        (input.val.recoveredInput (P.extend newLeft newRight)).val
    at hinput
  have hfinal := final.diagramValue_eq_recoveredInput P
  have hvalue := positiveFactorQueryAndScalarProgram_value
    P newLeft newRight family input
  have hquery := positiveFactorQueryProgram_run
    P newLeft newRight family input
  change result.1 = final.recoveredInput P at hquery
  change input.val.diagramValue = result.2 * final.diagramValue
    at hvalue
  change (d : P.K) ^ input.val.code.shape.circles *
      holant (P.palette.extend newLeft newRight)
        (input.val.recoveredInput (P.extend newLeft newRight)).val =
    result.2 * ((d : P.K) ^ final.code.shape.circles *
      planarHolantTarget P result.1)
  calc
    _ = input.val.diagramValue := hinput.symm
    _ = result.2 * final.diagramValue := hvalue
    _ = result.2 * ((d : P.K) ^ final.code.shape.circles *
          planarHolantTarget P result.1) := by
      rw [hfinal, hquery]

end Undec.Core.Holant.Bridge
