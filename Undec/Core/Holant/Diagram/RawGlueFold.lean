module

public import Undec.Core.Holant.Diagram.RawGlue

/-!
# Total raw interface gluing

This module iterates the proof-free raw pair-gluing constructor over a flat
boundary layout

`outer boundaries, left interface, right interface`.

At arity `n + 1`, it glues numeric positions

`outer + n` and `outer + (n + 1) + n`,

then recurs at arity `n`.  The constructor is total on malformed tables and
does not inspect validation evidence.  This file proves only unconditional
scalar-count equations.  Literal dependent-code correspondence, parser
preservation, effectivity, encoded size, source preservation, and
bit-machine time are separate modules and audit roots.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.RawShapeCode

/-- Stable proof-free input format for a flat raw interface fold: the code,
outer-boundary count, and interface arity. -/
abbrev GlueInterfaceInput :=
  RawShapeCode × (ℕ × ℕ)

/-- Close two flat equally sized interface blocks by repeated total raw
pair gluing. -/
def glueInterface (outerBoundaryCount : ℕ) :
    (interfaceArity : ℕ) →
      RawShapeCode → RawShapeCode
  | 0, code => code
  | n + 1, code =>
      glueInterface outerBoundaryCount n
        (code.gluePair
          (outerBoundaryCount + n)
          (outerBoundaryCount + (n + 1) + n))

/-- Unary form of total raw interface gluing on its stable external input
type. -/
def glueInterfaceFromInput
    (input : GlueInterfaceInput) :
    RawShapeCode :=
  glueInterface input.2.1 input.2.2 input.1

@[simp]
theorem glueInterfaceFromInput_apply
    (code : RawShapeCode)
    (outerBoundaryCount interfaceArity : ℕ) :
    glueInterfaceFromInput
        (code, (outerBoundaryCount, interfaceArity)) =
      glueInterface outerBoundaryCount interfaceArity code :=
  rfl

@[simp]
theorem glueInterface_zero
    (code : RawShapeCode)
    (outerBoundaryCount : ℕ) :
    glueInterface outerBoundaryCount 0 code = code :=
  rfl

@[simp]
theorem glueInterface_succ
    (code : RawShapeCode)
    (outerBoundaryCount n : ℕ) :
    glueInterface outerBoundaryCount (n + 1) code =
      glueInterface outerBoundaryCount n
        (code.gluePair
          (outerBoundaryCount + n)
          (outerBoundaryCount + (n + 1) + n)) :=
  rfl

/-- The total raw fold removes two from the stored flag count per requested
interface step, with truncated natural subtraction on malformed inputs. -/
theorem glueInterface_flagCount
    (code : RawShapeCode)
    (outerBoundaryCount interfaceArity : ℕ) :
    (glueInterface outerBoundaryCount
      interfaceArity code).flagCount =
      code.flagCount - 2 * interfaceArity := by
  induction interfaceArity generalizing code with
  | zero =>
      simp
  | succ n induction =>
      rw [glueInterface_succ, induction]
      simp only [gluePair_flagCount]
      omega

/-- The total raw fold never changes the stored vertex count. -/
theorem glueInterface_vertexCount
    (code : RawShapeCode)
    (outerBoundaryCount interfaceArity : ℕ) :
    (glueInterface outerBoundaryCount
      interfaceArity code).vertexCount =
      code.vertexCount := by
  induction interfaceArity generalizing code with
  | zero =>
      rfl
  | succ n induction =>
      rw [glueInterface_succ, induction]
      exact gluePair_vertexCount _ _ _

/-- The total raw fold removes two from the stored boundary count per
requested interface step, with truncated natural subtraction on malformed
inputs. -/
theorem glueInterface_boundaryCount
    (code : RawShapeCode)
    (outerBoundaryCount interfaceArity : ℕ) :
    (glueInterface outerBoundaryCount
      interfaceArity code).boundaryCount =
      code.boundaryCount - 2 * interfaceArity := by
  induction interfaceArity generalizing code with
  | zero =>
      simp
  | succ n induction =>
      rw [glueInterface_succ, induction]
      simp only [gluePair_boundaryCount]
      omega

end Undec.Core.Holant.Diagram.RawShapeCode
