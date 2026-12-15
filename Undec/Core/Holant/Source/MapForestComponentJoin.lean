module

public import Undec.Core.Holant.Source.MapForestLeafJoin

/-!
# Joining different forest components

A corner join between distinct connected components merges exactly one
vertex cycle and one component, leaving the edge count fixed. Hence a
forest remains a forest. This is the step that permits independent
private trees to be assembled into a single physical forest before
their exposed leaves are ordered around the final outer vertex.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.MapCode

/-- A cross-component corner join merges exactly two components. -/
theorem joinVertexCorners_componentCount_add_one_of_not_connected
    (code : MapCode) (hwell : code.WellFormed)
    (first second : Fin code.dartCount)
    (hseparate :
      ¬ (code.componentPermutationSystem hwell).Connected
        (code.rotation first) (code.rotation second)) :
    (code.joinVertexCorners first second).componentCount + 1 =
      code.componentCount := by
  let system := code.componentPermutationSystem hwell
  have hcount := system.componentCount_swapLeft_add_one_of_not_connected
    hseparate
  have hsystem :
      (code.joinVertexCorners first second).componentPermutationSystem
        (code.joinVertexCorners_wellFormed hwell first second) =
      system.swapLeft (code.rotation first) (code.rotation second) := by
    simpa only [system, componentPermutationSystem,
      rotationPermutation_apply] using
      code.joinVertexCorners_componentSystem hwell first second
  have hjoinedCount :=
    (code.joinVertexCorners first second).componentPermutationSystem_componentCount
      (code.joinVertexCorners_wellFormed hwell first second)
  rw [hsystem] at hjoinedCount
  have holdCount := code.componentPermutationSystem_componentCount hwell
  change system.componentCount = code.componentCount at holdCount
  calc
    (code.joinVertexCorners first second).componentCount + 1 =
        (system.swapLeft (code.rotation first)
          (code.rotation second)).componentCount + 1 :=
      congrArg (· + 1) hjoinedCount.symm
    _ = system.componentCount := hcount
    _ = code.componentCount := holdCount

/-- Joining corners in separate forest components preserves the exact
forest equation. The selected corners need not be degree-one. -/
theorem joinVertexCorners_forestCount_of_not_connected
    (code : MapCode) (hwell : code.WellFormed)
    (hforest : code.vertexCount =
      code.edgeCount + code.componentCount)
    (first second : Fin code.dartCount)
    (hseparate :
      ¬ (code.componentPermutationSystem hwell).Connected
        (code.rotation first) (code.rotation second)) :
    (code.joinVertexCorners first second).vertexCount =
      (code.joinVertexCorners first second).edgeCount +
        (code.joinVertexCorners first second).componentCount := by
  let rotation := code.rotationPermutation hwell
  let system := code.componentPermutationSystem hwell
  have hvertexSeparate : ¬ rotation.SameCycle first second := by
    intro hsame
    have hfirst : rotation.SameCycle first (rotation first) :=
      (Equiv.Perm.sameCycle_apply_right).mpr
        (Equiv.Perm.SameCycle.refl rotation first)
    have hsecond : rotation.SameCycle second (rotation second) :=
      (Equiv.Perm.sameCycle_apply_right).mpr
        (Equiv.Perm.SameCycle.refl rotation second)
    have hnext : rotation.SameCycle
        (rotation first) (rotation second) :=
      (hfirst.symm.trans hsame).trans hsecond
    exact hseparate (system.connected_of_left_sameCycle hnext)
  have hvertex := code.joinVertexCorners_vertexCount_add_one
    hwell first second hvertexSeparate
  have hcomponent :=
    code.joinVertexCorners_componentCount_add_one_of_not_connected
      hwell first second hseparate
  have hedge : (code.joinVertexCorners first second).edgeCount =
      code.edgeCount := rfl
  omega

end Undec.Core.Holant.Source.MapCode
