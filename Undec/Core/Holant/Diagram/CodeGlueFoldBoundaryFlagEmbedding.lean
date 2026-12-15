module

public import Undec.Core.Holant.Diagram.CodeGlueFoldFarPairing

/-!
# Old origins of surviving interface boundary flags

One pair glue retains every other boundary flag. The canonical
flag-origin embedding returns each new boundary flag to its original
old boundary flag, with boundary positions compressed by deleting the
selected pair. This supplies the induction step for every interface
port, beyond the final selected port.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.ShapeCode

open Undec.Core.Holant.Encoding.FinRemoval

theorem gluePair_survivingBoundaryFlag_origin
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (first second : Fin code.boundaryCount)
    (hdistinct : first ≠ second)
    (boundary : Fin (code.boundaryCount - 2)) :
    ((code.survivingFlagEquiv hwellFormed
      first second hdistinct).symm
        ((code.gluePair hwellFormed first second hdistinct).boundaryFlag
          boundary)).val =
      code.boundaryFlag
        ((removeTwoEquivOfDistinct first second hdistinct).symm
          boundary).val := by
  simp [HalfEdge.glueBoundaryFlag]

namespace InterfaceCode

theorem stepFlagEmbedding_boundaryFlag
    {outer n : ℕ}
    (input : InterfaceCode outer (n + 1))
    (boundary : Fin (input.code.boundaryCount - 2)) :
    input.stepFlagEmbedding
        (input.step.code.boundaryFlag boundary) =
      input.code.boundaryFlag
        ((removeTwoEquivOfDistinct input.leftLastIndex
          input.rightLastIndex input.leftLastIndex_ne_rightLastIndex).symm
          boundary).val := by
  exact gluePair_survivingBoundaryFlag_origin input.code input.wellFormed
    input.leftLastIndex input.rightLastIndex
    input.leftLastIndex_ne_rightLastIndex boundary

theorem stepFlagEmbedding_leftBoundaryFlag
    {outer n : ℕ}
    (input : InterfaceCode outer (n + 1))
    (port : Fin n) :
    input.stepFlagEmbedding
        (input.step.code.boundaryFlag
          (Fin.cast input.boundaryCount_sub_two_eq.symm
            (leftInterfaceIndex (outerBoundaryCount := outer) port))) =
      input.code.boundaryFlag (input.leftStepSurvivor port).val := by
  calc
    _ = input.code.boundaryFlag
        ((removeTwoEquivOfDistinct input.leftLastIndex
          input.rightLastIndex input.leftLastIndex_ne_rightLastIndex).symm
          (Fin.cast input.boundaryCount_sub_two_eq.symm
            (leftInterfaceIndex (outerBoundaryCount := outer) port))).val :=
      stepFlagEmbedding_boundaryFlag input _
    _ = input.code.boundaryFlag (input.leftStepSurvivor port).val := by
      rw [← input.removeStep_left port]
      simp

theorem stepFlagEmbedding_rightBoundaryFlag
    {outer n : ℕ}
    (input : InterfaceCode outer (n + 1))
    (port : Fin n) :
    input.stepFlagEmbedding
        (input.step.code.boundaryFlag
          (Fin.cast input.boundaryCount_sub_two_eq.symm
            (rightInterfaceIndex (outerBoundaryCount := outer) port))) =
      input.code.boundaryFlag (input.rightStepSurvivor port).val := by
  calc
    _ = input.code.boundaryFlag
        ((removeTwoEquivOfDistinct input.leftLastIndex
          input.rightLastIndex input.leftLastIndex_ne_rightLastIndex).symm
          (Fin.cast input.boundaryCount_sub_two_eq.symm
            (rightInterfaceIndex (outerBoundaryCount := outer) port))).val :=
      stepFlagEmbedding_boundaryFlag input _
    _ = input.code.boundaryFlag (input.rightStepSurvivor port).val := by
      rw [← input.removeStep_right port]
      simp

end InterfaceCode

end Undec.Core.Holant.Diagram.ShapeCode
