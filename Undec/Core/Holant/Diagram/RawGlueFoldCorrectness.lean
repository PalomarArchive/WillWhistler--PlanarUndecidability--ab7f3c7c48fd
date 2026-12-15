module

public import Undec.Core.Holant.Diagram.CodeGlueFold
public import Undec.Core.Holant.Diagram.Encoding
public import Undec.Core.Holant.Diagram.RawGlueCorrectness
public import Undec.Core.Holant.Diagram.RawGlueFold

/-!
# Raw/dependent interface-fold correspondence

This module proves literal raw-record equality between total raw interface
gluing and serialisation of the proof-carrying dependent interface fold.
The induction uses the same final left/right numeric positions at every
step and the independently audited raw/dependent pair-gluing equality.

Parser preservation, effectivity, encoded size, source preservation, and
bit-machine time remain separate modules and audit roots.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.RawShapeCode

open Undec.Core.Holant.Diagram.ShapeCode

/-- On every proof-carrying dependent interface layout, the total raw fold
is literally serialisation of the dependent fold. -/
theorem glueInterface_ofShapeCode
    (outerBoundaryCount interfaceArity : ℕ)
    (input :
      InterfaceCode outerBoundaryCount interfaceArity) :
    glueInterface outerBoundaryCount interfaceArity
        (ofShapeCode input.code) =
      ofShapeCode input.glueInterface := by
  induction interfaceArity with
  | zero =>
      rfl
  | succ n induction =>
      change
        glueInterface outerBoundaryCount n
            ((ofShapeCode input.code).gluePair
              input.leftLastIndex.val
              input.rightLastIndex.val) =
          ofShapeCode input.step.glueInterface
      rw [← ofShapeCode_gluePair
        input.code input.wellFormed
        input.leftLastIndex input.rightLastIndex
        input.leftLastIndex_ne_rightLastIndex]
      exact induction input.step

end Undec.Core.Holant.Diagram.RawShapeCode
