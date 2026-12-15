module

public import Undec.Core.Holant.Source.MapVertexCornerJoin
public import Undec.Core.Holant.Source.MapFaceComponentConnected

/-!
# Face access after a cross-face vertex join

When the two chosen rotation targets lie on different old faces, the
vertex-target swap merges precisely those two face cycles.  Every pair
of old darts lying on the respective selected faces can therefore be
accessed on one new face. This gives the local face resource available
after the first attachment of a clause cell.
-/

@[expose] public section

namespace Undec.Core.Holant.Source

namespace MapCode

/-- Merging two old face cycles never separates any pair of darts
already on one old face. This includes faces other than the two
selected cycles. -/
theorem joinVertexCorners_sameFace_of_faceMerge_preserve
    (code : MapCode) (hwell : code.WellFormed)
    (first second leftPort rightPort : Fin code.dartCount)
    (hseparate : ¬ (code.facePermutation hwell).SameCycle
      (code.rotation first) (code.rotation second))
    (hsame : (code.facePermutation hwell).SameCycle
      leftPort rightPort) :
    ((code.joinVertexCorners first second).facePermutation
      (code.joinVertexCorners_wellFormed hwell first second)).SameCycle
        leftPort rightPort := by
  rw [code.joinVertexCorners_facePermutation hwell first second]
  exact Permutation.sameCycle_swap_mul_of_sameCycle_of_not_sameCycle
    hseparate hsame

/-- In particular, a join between different old graph components
cannot split any face relation that was already present. -/
theorem joinVertexCorners_sameFace_of_crossComponent_preserve
    (code : MapCode) (hwell : code.WellFormed)
    (first second leftPort rightPort : Fin code.dartCount)
    (hseparate :
      ¬ (code.componentPermutationSystem hwell).Connected
        (code.rotation first) (code.rotation second))
    (hsame : (code.facePermutation hwell).SameCycle
      leftPort rightPort) :
    ((code.joinVertexCorners first second).facePermutation
      (code.joinVertexCorners_wellFormed hwell first second)).SameCycle
        leftPort rightPort := by
  apply code.joinVertexCorners_sameFace_of_faceMerge_preserve
    hwell first second leftPort rightPort
  · intro hface
    apply hseparate
    exact code.componentConnected_of_faceSameCycle hwell _ _ hface
  · exact hsame

/-- The two selected old face cycles and every pair of their darts
become one new face cycle after the vertex-target swap. -/
theorem joinVertexCorners_sameFace_of_faceMerge
    (code : MapCode) (hwell : code.WellFormed)
    (first second leftPort rightPort : Fin code.dartCount)
    (hseparate : ¬ (code.facePermutation hwell).SameCycle
      (code.rotation first) (code.rotation second))
    (hleft : (code.facePermutation hwell).SameCycle
      leftPort (code.rotation first))
    (hright : (code.facePermutation hwell).SameCycle
      rightPort (code.rotation second)) :
    ((code.joinVertexCorners first second).facePermutation
      (code.joinVertexCorners_wellFormed hwell first second)).SameCycle
        leftPort rightPort := by
  let face := code.facePermutation hwell
  let firstTarget := code.rotation first
  let secondTarget := code.rotation second
  have hleftNew :
      (Equiv.swap firstTarget secondTarget * face).SameCycle
        leftPort firstTarget :=
    Permutation.sameCycle_swap_mul_of_sameCycle_of_not_sameCycle
      hseparate hleft
  have hrightNew :
      (Equiv.swap firstTarget secondTarget * face).SameCycle
        rightPort secondTarget :=
    Permutation.sameCycle_swap_mul_of_sameCycle_of_not_sameCycle
      hseparate hright
  have hjoin :
      (Equiv.swap firstTarget secondTarget * face).SameCycle
        firstTarget secondTarget :=
    Permutation.sameCycle_swap_mul_of_not_sameCycle hseparate
  rw [code.joinVertexCorners_facePermutation hwell first second]
  exact hleftNew.trans (hjoin.trans hrightNew.symm)

end MapCode

end Undec.Core.Holant.Source
