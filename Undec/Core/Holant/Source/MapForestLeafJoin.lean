module

public import Undec.Core.Holant.Source.MapForestUniqueFace
public import Undec.Core.Holant.Source.MapVertexCornerJoinSameFacePlanar
public import Undec.Core.Holant.Source.MapVertexCornerJoinDifferentComponents
public import Undec.Core.Holant.Source.ShapeSplitBoundaryMap

/-!
# Joining two marked leaves of a map forest

Every component of a finite map forest has one face. Thus two distinct
singleton-vertex darts can be joined without creating genus: if they lie
in different components the join merges components, and if they lie in
one component the join splits its unique face. This handles one actual
boundary identification, independently of how later boundary leaves
will be ordered around a common outer vertex.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.MapCode

/-- A corner join of two distinct degree-one vertices in a forest
preserves componentwise planarity. The rotation-fixed hypotheses name
the actual singleton vertices, so no shape presentation is required. -/
theorem joinFixedCorners_isPlanar_of_forest
    (code : MapCode) (hwell : code.WellFormed)
    (hforest : code.vertexCount =
      code.edgeCount + code.componentCount)
    (first second : Fin code.dartCount)
    (hfirst : code.rotation first = first)
    (hsecond : code.rotation second = second)
    (hne : first ≠ second) :
    (code.joinVertexCorners first second).IsPlanar := by
  have hplane : code.IsPlanar :=
    code.isPlanar_of_forestCount hwell hforest
  by_cases hconnected :
      (code.componentPermutationSystem hwell).Connected first second
  · have hseparate :
        ¬ (code.rotationPermutation hwell).SameCycle first second := by
      intro hsame
      exact hne (hsame.eq_of_left hfirst)
    have hface : (code.facePermutation hwell).SameCycle
        (code.rotation first) (code.rotation second) := by
      rw [hfirst, hsecond]
      exact code.faceSameCycle_of_componentConnected_of_forest
        hwell hforest hconnected
    exact code.joinVertexCorners_isPlanar_of_sameFace
      hplane first second hseparate hface
  · have hnotConnected :
        ¬ (code.componentPermutationSystem hwell).Connected
          (code.rotation first) (code.rotation second) := by
      simpa only [hfirst, hsecond] using hconnected
    exact code.joinVertexCorners_isPlanar_of_not_connected
      hplane first second hnotConnected

end Undec.Core.Holant.Source.MapCode

namespace Undec.Core.Holant.Source

open Undec.Core.Holant.Diagram

/-- Any selected pair of distinct exposed flags can be identified as
the first step of an outer-boundary assembly of a leaf-split forest. -/
theorem splitBoundaryMap_joinBoundaryPair_isPlanar_of_forest
    (code : ShapeCode) (hwell : code.WellFormed)
    (hforest :
      (splitBoundaryMap code hwell).vertexCount =
        (splitBoundaryMap code hwell).edgeCount +
          (splitBoundaryMap code hwell).componentCount)
    (first second : Fin code.boundaryCount)
    (hne : first ≠ second) :
    ((splitBoundaryMap code hwell).joinVertexCorners
      (code.boundaryFlag first) (code.boundaryFlag second)).IsPlanar := by
  have hflag : code.boundaryFlag first ≠ code.boundaryFlag second := by
    intro heq
    have hattach := congrArg code.attach heq
    rw [hwell.attach_boundaryFlag,
      hwell.attach_boundaryFlag] at hattach
    exact hne (Sum.inr.inj hattach)
  exact (splitBoundaryMap code hwell).joinFixedCorners_isPlanar_of_forest
    (splitBoundaryMap_wellFormed code hwell) hforest
    (code.boundaryFlag first) (code.boundaryFlag second)
    (splitBoundaryRotation_boundary code hwell first)
    (splitBoundaryRotation_boundary code hwell second)
    hflag

end Undec.Core.Holant.Source
