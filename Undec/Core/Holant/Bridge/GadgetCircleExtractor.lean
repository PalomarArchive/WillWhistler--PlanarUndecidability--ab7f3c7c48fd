module

public import Undec.Core.Holant.Bridge.GadgetCanonicalHostMachine
public import Undec.Core.Holant.Diagram.CodeLabelledDisjointUnionMachine
public import Undec.Core.Holant.Diagram.RawGlueMachineFields

/-!
# Costed extraction of a code's binary free-circle counter

The raw-backed labelled word is byte-for-byte a shape word followed by
the framed vertex-label table. The raw shape record stores its circle
counter in a fixed outer row. Both projections have existing standard
TM2 machines; this module composes them for the final gadget code.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Diagram
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Encoding

/-- The first component of a constant-label raw-backed code is its shape. -/
noncomputable def closedLabelledShapeProgram :
    Program (LabelledCode (fun _ => Bool × ℕ)) ShapeCode
      closedLabelledRawBackedBitEncoding
      ShapeCode.rawBackedBitEncoding := by
  let labelEncoding := closedVertexLabelEncoding 0
  let raw := projectFirst ShapeCode.rawBackedBitEncoding
    (listBitEncoding labelEncoding)
  let inputMap := LabelledCode.flat (Bool × ℕ)
  let function := fun code : LabelledCode (fun _ => Bool × ℕ) => code.shape
  have hinput (code : LabelledCode (fun _ => Bool × ℕ)) :
      (LabelledCode.flatEncoding labelEncoding).encode
        (inputMap code) =
      closedLabelledRawBackedBitEncoding.encode code := by
    exact LabelledCode.rawBacked_encode_eq_flat
      labelEncoding code
  refine {
    run := function
    outputSize := ?_
    polytime := ?_
  }
  · exact PolynomialOutputSize.transport_encoding
      inputMap function hinput (fun _ => rfl) raw.outputSize
  · exact PolytimeComputable.transport_encoding
      inputMap function hinput (fun _ => rfl) raw.polytime

/-- The raw shape's fourth scalar row is the binary circle count. -/
noncomputable def shapeCirclesProgram :
    Program ShapeCode ℕ
      ShapeCode.rawBackedBitEncoding natBitEncoding := by
  let raw := RawShapeCode.scalarNaturalProgram 3
  let inputMap := RawShapeCode.ofShapeCode
  let function := fun code : ShapeCode => code.circles
  have houtput (code : ShapeCode) :
      natBitEncoding.encode (raw.run (inputMap code)) =
        natBitEncoding.encode (function code) := by
    rw [RawShapeCode.scalarNaturalProgram_three]
    rfl
  refine {
    run := function
    outputSize := ?_
    polytime := ?_
  }
  · exact PolynomialOutputSize.transport_encoding
      inputMap function (fun _ => rfl) houtput raw.outputSize
  · exact PolytimeComputable.transport_encoding
      inputMap function (fun _ => rfl) houtput raw.polytime

/-- Extract the free-circle count from the complete labelled code. -/
noncomputable def closedLabelledCirclesProgram :
    Program (LabelledCode (fun _ => Bool × ℕ)) ℕ
      closedLabelledRawBackedBitEncoding natBitEncoding :=
  (shapeCirclesProgram).comp closedLabelledShapeProgram

@[simp]
theorem closedLabelledCirclesProgram_run
    (code : LabelledCode (fun _ => Bool × ℕ)) :
    closedLabelledCirclesProgram.run code =
      code.shape.circles := rfl

/-- Extract the final circle count after the complete costed gadget fold. -/
noncomputable def positiveFactorFinalCirclesProgram
    {d : ℕ} (P : Presentation d)
    (newLeft newRight : List (Statement.Signature P.K d))
    (family : FixedPaletteSubstitution P newLeft newRight) :
    Program
      (PositiveClosedPaletteHost P newLeft newRight) ℕ
      (positiveClosedPaletteHostBitEncoding P newLeft newRight)
      natBitEncoding := by
  let raw : Program (ClosedPaletteCode P) ℕ
      (closedPaletteCodeRawBackedBitEncoding P)
      natBitEncoding := by
    refine {
      run := fun host => host.val.shape.circles
      outputSize := ?_
      polytime := ?_
    }
    · exact PolynomialOutputSize.transport_encoding
        Subtype.val (fun host : ClosedPaletteCode P => host.val.shape.circles)
        (fun _ => rfl) (fun _ => rfl)
        closedLabelledCirclesProgram.outputSize
    · exact PolytimeComputable.transport_encoding
        Subtype.val (fun host : ClosedPaletteCode P => host.val.shape.circles)
        (fun _ => rfl) (fun _ => rfl)
        closedLabelledCirclesProgram.polytime
  exact raw.comp
    (positiveFactorSourceCodeProgram P newLeft newRight family)

@[simp]
theorem positiveFactorFinalCirclesProgram_run
    {d : ℕ} (P : Presentation d)
    (newLeft newRight : List (Statement.Signature P.K d))
    (family : FixedPaletteSubstitution P newLeft newRight)
    (input : PositiveClosedPaletteHost P newLeft newRight) :
    (positiveFactorFinalCirclesProgram
      P newLeft newRight family).run input =
      (positiveFactorFoldFinal
        P newLeft newRight family input).code.shape.circles :=
  rfl

end Undec.Core.Holant.Bridge
