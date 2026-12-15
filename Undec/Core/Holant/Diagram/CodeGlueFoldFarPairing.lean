module

public import Undec.Core.Holant.Diagram.CodeGlueFoldPairingEmbedding

/-!
# The two far ends joined by one interface glue

If the mates of the selected boundary flags both survive deletion,
the canonical pair glue pairs those mates. This is the elementary
rewiring step for proving that a host interface port and an actual
gadget boundary port become one output edge.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.ShapeCode

open Undec.Core.Holant.Diagram.RawShapeCode

theorem gluePair_pairing_boundaryFar
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (first second : Fin code.boundaryCount)
    (hdistinct : first ≠ second)
    (firstFar secondFar : Fin (code.flagCount - 2))
    (hfirstOrigin :
      ((code.survivingFlagEquiv hwellFormed
        first second hdistinct).symm firstFar).val =
        code.pairing (code.boundaryFlag first))
    (hsecondOrigin :
      ((code.survivingFlagEquiv hwellFormed
        first second hdistinct).symm secondFar).val =
        code.pairing (code.boundaryFlag second)) :
    (code.gluePair hwellFormed first second hdistinct).pairing firstFar =
      secondFar := by
  apply Fin.ext
  rw [gluePair_pairing_val]
  have hpairFirst :
      code.pairing
          ((code.survivingFlagEquiv hwellFormed
            first second hdistinct).symm firstFar).val =
        code.boundaryFlag first := by
    rw [hfirstOrigin]
    exact hwellFormed.pairing_involutive _
  rw [hpairFirst]
  have hrewire :
      rewirePartner
          (code.boundaryFlag first).val
          (code.boundaryFlag second).val
          (code.pairing (code.boundaryFlag first)).val
          (code.pairing (code.boundaryFlag second)).val
          (code.boundaryFlag first).val =
        (code.pairing (code.boundaryFlag second)).val := by
    simp [rewirePartner]
  rw [hrewire, ← hsecondOrigin]
  exact code.survivingFlagEquiv_symm_compress
    hwellFormed first second hdistinct secondFar

namespace InterfaceCode

theorem step_pairing_boundaryFar
    {outer n : ℕ}
    (input : InterfaceCode outer (n + 1))
    (firstFar secondFar : Fin input.step.code.flagCount)
    (hfirstOrigin : input.stepFlagEmbedding firstFar =
      input.code.pairing (input.code.boundaryFlag input.leftLastIndex))
    (hsecondOrigin : input.stepFlagEmbedding secondFar =
      input.code.pairing (input.code.boundaryFlag input.rightLastIndex)) :
    input.step.code.pairing firstFar = secondFar := by
  exact gluePair_pairing_boundaryFar input.code input.wellFormed
    input.leftLastIndex input.rightLastIndex
    input.leftLastIndex_ne_rightLastIndex firstFar secondFar
    hfirstOrigin hsecondOrigin

/-- The edge created by the last left/right boundary-pair glue
persists through the remaining interface fold, provided both far
endpoints are vertex-port flags and hence have final origins. -/
theorem close_pairing_boundaryFar_lastStep
    {outer n : ℕ}
    (input : InterfaceCode outer (n + 1))
    (firstFinal secondFinal : Fin
      (input.close (n + 1)).code.flagCount)
    (hfirstOrigin :
      input.closeFlagEmbedding (n + 1) firstFinal =
        input.code.pairing
          (input.code.boundaryFlag input.leftLastIndex))
    (hsecondOrigin :
      input.closeFlagEmbedding (n + 1) secondFinal =
        input.code.pairing
          (input.code.boundaryFlag input.rightLastIndex)) :
    (input.close (n + 1)).code.pairing firstFinal =
      secondFinal := by
  apply close_pairing_of_survivingMate n input.step
    firstFinal secondFinal
  exact step_pairing_boundaryFar input
    (input.step.closeFlagEmbedding n firstFinal)
    (input.step.closeFlagEmbedding n secondFinal)
    hfirstOrigin hsecondOrigin

end InterfaceCode
end Undec.Core.Holant.Diagram.ShapeCode
