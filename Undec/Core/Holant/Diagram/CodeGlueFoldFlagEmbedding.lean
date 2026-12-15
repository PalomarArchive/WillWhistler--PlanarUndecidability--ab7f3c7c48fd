module

public import Undec.Core.Holant.Diagram.CodeGlueFold

/-!
# Flag origins through canonical interface closure

Every dependent pair-gluing step canonically compresses the surviving flag
subtype to a new `Fin` range.  This module records the inverse map as an
embedding back into the preceding flag carrier and composes those embeddings
through the complete interface fold.

The result gives every final flag a unique initial flag origin.  There is no
pairing, rotation, tensor evaluation, source, genus, or planarity theorem
here.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.ShapeCode.InterfaceCode

open Undec.Core.Holant.Encoding.FinRemoval

/-- Embed a flag of the one-step result back into the preceding flag
carrier. -/
def stepFlagEmbedding
    {outerBoundaryCount n : ℕ}
    (input :
      InterfaceCode
        outerBoundaryCount (n + 1)) :
    Fin input.step.code.flagCount ↪
      Fin input.code.flagCount :=
  ((input.code.survivingFlagEquiv
      input.wellFormed
      input.leftLastIndex
      input.rightLastIndex
      input.leftLastIndex_ne_rightLastIndex).symm.toEmbedding).trans
      (Function.Embedding.subtype
        (fun flag : Fin input.code.flagCount =>
          flag ≠
              input.code.boundaryFlag
                input.leftLastIndex ∧
            flag ≠
              input.code.boundaryFlag
                input.rightLastIndex))

@[simp]
theorem stepFlagEmbedding_apply
    {outerBoundaryCount n : ℕ}
    (input :
      InterfaceCode
        outerBoundaryCount (n + 1))
    (flag : Fin input.step.code.flagCount) :
    input.stepFlagEmbedding flag =
      ((input.code.survivingFlagEquiv
        input.wellFormed
        input.leftLastIndex
        input.rightLastIndex
        input.leftLastIndex_ne_rightLastIndex).symm
          flag).val :=
  rfl

/-- Embed every flag of the completely closed code back into the initial
interface-code flag carrier. -/
def closeFlagEmbedding
    {outerBoundaryCount : ℕ} :
    (interfaceArity : ℕ) →
    (input :
      InterfaceCode
        outerBoundaryCount interfaceArity) →
    Fin (input.close
      interfaceArity).code.flagCount ↪
      Fin input.code.flagCount
  | 0, _input =>
      Function.Embedding.refl _
  | n + 1, input =>
      (closeFlagEmbedding n input.step).trans
        input.stepFlagEmbedding

@[simp]
theorem closeFlagEmbedding_zero
    {outerBoundaryCount : ℕ}
    (input :
      InterfaceCode outerBoundaryCount 0)
    (flag : Fin input.code.flagCount) :
    input.closeFlagEmbedding 0 flag =
      flag :=
  rfl

@[simp]
theorem closeFlagEmbedding_succ
    {outerBoundaryCount n : ℕ}
    (input :
      InterfaceCode
        outerBoundaryCount (n + 1))
    (flag :
      Fin (input.close
        (n + 1)).code.flagCount) :
    input.closeFlagEmbedding
        (n + 1) flag =
      input.stepFlagEmbedding
        (input.step.closeFlagEmbedding
          n flag) :=
  rfl

end Undec.Core.Holant.Diagram.ShapeCode.InterfaceCode
