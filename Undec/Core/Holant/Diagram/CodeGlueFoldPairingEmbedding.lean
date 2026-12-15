module

public import Undec.Core.Holant.Diagram.CodeGlueFoldFlagEmbedding
public import Undec.Core.Holant.Diagram.RawGlueCorrectness

/-!
# Pairing of untouched flags through interface closure

Gluing rewires the two edges incident to the selected boundary flags.
If an old edge has both flags in the surviving flag set, its pairing
is carried through unchanged. This is the exact geometric fact needed
to pull an assignment on a substituted code back to an old host edge.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.ShapeCode

open Undec.Core.Holant.Diagram.RawShapeCode
open Undec.Core.Holant.Encoding.IndexRemoval

theorem gluePair_pairing_of_survivingMate
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (first second : Fin code.boundaryCount)
    (hdistinct : first ≠ second)
    (flag mate : Fin (code.flagCount - 2))
    (hpair :
      code.pairing
          ((code.survivingFlagEquiv hwellFormed
            first second hdistinct).symm flag).val =
        ((code.survivingFlagEquiv hwellFormed
          first second hdistinct).symm mate).val) :
    (code.gluePair hwellFormed first second hdistinct).pairing flag =
      mate := by
  apply Fin.ext
  rw [gluePair_pairing_val]
  have hnotFirst :=
    ((code.survivingFlagEquiv hwellFormed
      first second hdistinct).symm mate).property.1
  have hnotSecond :=
    ((code.survivingFlagEquiv hwellFormed
      first second hdistinct).symm mate).property.2
  have hnotFirstVal :
      (((code.survivingFlagEquiv hwellFormed
        first second hdistinct).symm mate).val.val) ≠
        (code.boundaryFlag first).val := by
    intro heq
    exact hnotFirst (Fin.ext heq)
  have hnotSecondVal :
      (((code.survivingFlagEquiv hwellFormed
        first second hdistinct).symm mate).val.val) ≠
        (code.boundaryFlag second).val := by
    intro heq
    exact hnotSecond (Fin.ext heq)
  simp only [hpair]
  rw [show rewirePartner
      (code.boundaryFlag first).val
      (code.boundaryFlag second).val
      (code.pairing (code.boundaryFlag first)).val
      (code.pairing (code.boundaryFlag second)).val
      ((code.survivingFlagEquiv hwellFormed
        first second hdistinct).symm mate).val.val =
      ((code.survivingFlagEquiv hwellFormed
        first second hdistinct).symm mate).val.val by
        simp [rewirePartner, hnotFirstVal, hnotSecondVal]]
  exact code.survivingFlagEquiv_symm_compress
    hwellFormed first second hdistinct mate

namespace InterfaceCode

theorem step_pairing_of_survivingMate
    {outer n : ℕ}
    (input : InterfaceCode outer (n + 1))
    (flag mate : Fin input.step.code.flagCount)
    (hpair :
      input.code.pairing (input.stepFlagEmbedding flag) =
        input.stepFlagEmbedding mate) :
    input.step.code.pairing flag = mate := by
  exact gluePair_pairing_of_survivingMate
    input.code input.wellFormed input.leftLastIndex
    input.rightLastIndex input.leftLastIndex_ne_rightLastIndex
    flag mate hpair

/-- Pairing of an edge whose two initial flags both survive every
interface glue. The hypothesis names the old pairing using the fold's
actual flag-origin embedding, rather than a guessed numbering map. -/
theorem close_pairing_of_survivingMate
    {outer : ℕ}
    (arity : ℕ)
    (input : InterfaceCode outer arity)
    (flag mate : Fin (input.close arity).code.flagCount)
    (hpair :
      input.code.pairing
          (input.closeFlagEmbedding arity flag) =
        input.closeFlagEmbedding arity mate) :
    (input.close arity).code.pairing flag = mate := by
  induction arity with
  | zero =>
      exact hpair
  | succ n ih =>
      apply ih input.step flag mate
      exact step_pairing_of_survivingMate input
        (input.step.closeFlagEmbedding n flag)
        (input.step.closeFlagEmbedding n mate) hpair

end InterfaceCode
end Undec.Core.Holant.Diagram.ShapeCode
