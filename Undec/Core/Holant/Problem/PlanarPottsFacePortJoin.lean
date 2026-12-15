module

public import Undec.Core.Holant.Problem.PlanarPottsVertexCornerJoin

/-!
# Join vertices by their exposed face darts

An exposed face dart names a vertex without requiring the caller to
choose its predecessor in the rotation table. The predecessor is
supplied by the certified rotation permutation. Distinct-vertex and
same-face hypotheses are phrased directly on the exposed darts; the
resulting certified join has the expected exact colour-equality law.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source

/-- The rotation predecessor of one displayed face dart. -/
noncomputable def predecessorCorner
    (input : PlanarPottsInput)
    (port : Fin input.val.dartCount) : Fin input.val.dartCount :=
  (input.val.rotationPermutation input.property.1).symm port

@[simp] theorem rotation_predecessorCorner
    (input : PlanarPottsInput)
    (port : Fin input.val.dartCount) :
    input.val.rotation (predecessorCorner input port) = port := by
  rw [← input.val.rotationPermutation_apply input.property.1]
  exact Equiv.apply_symm_apply _ _

/-- Distinct vertex orbits at the displayed ports imply distinct
vertex orbits at their rotation predecessors. -/
theorem predecessorCorners_separate
    (input : PlanarPottsInput)
    (leftPort rightPort : Fin input.val.dartCount)
    (hseparate : ¬(input.val.rotationPermutation input.property.1).SameCycle
      leftPort rightPort) :
    ¬(input.val.rotationPermutation input.property.1).SameCycle
      (predecessorCorner input leftPort)
      (predecessorCorner input rightPort) := by
  let rotation := input.val.rotationPermutation input.property.1
  have hleft : rotation.SameCycle
      (predecessorCorner input leftPort) leftPort := by
    have hraw := (Equiv.Perm.sameCycle_apply_right).mpr
      (Equiv.Perm.SameCycle.refl rotation
        (predecessorCorner input leftPort))
    have htarget : rotation (predecessorCorner input leftPort) =
        leftPort := Equiv.apply_symm_apply rotation leftPort
    rw [htarget] at hraw
    exact hraw
  have hright : rotation.SameCycle
      (predecessorCorner input rightPort) rightPort := by
    have hraw := (Equiv.Perm.sameCycle_apply_right).mpr
      (Equiv.Perm.SameCycle.refl rotation
        (predecessorCorner input rightPort))
    have htarget : rotation (predecessorCorner input rightPort) =
        rightPort := Equiv.apply_symm_apply rotation rightPort
    rw [htarget] at hraw
    exact hraw
  intro hpre
  exact hseparate (hleft.symm.trans (hpre.trans hright))

/-- Certified same-face join indexed by the visible darts themselves. -/
noncomputable def joinFacePortsPlanarPottsInput
    (input : PlanarPottsInput)
    (leftPort rightPort : Fin input.val.dartCount)
    (hseparate : ¬(input.val.rotationPermutation input.property.1).SameCycle
      leftPort rightPort)
    (hsame : (input.val.facePermutation input.property.1).SameCycle
      leftPort rightPort) :
    PlanarPottsInput :=
  joinVertexCornersPlanarPottsInput input
    (predecessorCorner input leftPort)
    (predecessorCorner input rightPort)
    (predecessorCorners_separate input leftPort rightPort hseparate)
    (by simpa only [rotation_predecessorCorner] using hsame)

/-- A proper colouring assigns a face port the colour of its rotation
predecessor. -/
theorem colour_predecessorCorner
    (input : PlanarPottsInput)
    (colour : Fin input.val.dartCount → Fin 3)
    (hproper : ProperThreeColouring input.val colour)
    (port : Fin input.val.dartCount) :
    colour (predecessorCorner input port) = colour port := by
  calc
    colour (predecessorCorner input port) =
        colour (input.val.rotation (predecessorCorner input port)) :=
      (hproper.1 _).symm
    _ = colour port := congrArg colour
      (rotation_predecessorCorner input port)

/-- The public plane source value after joining two exposed ports
enforces equality of their colours with factor one. -/
theorem planarThreeColouringCount_joinFacePorts
    (input : PlanarPottsInput)
    (leftPort rightPort : Fin input.val.dartCount)
    (hseparate : ¬(input.val.rotationPermutation input.property.1).SameCycle
      leftPort rightPort)
    (hsame : (input.val.facePermutation input.property.1).SameCycle
      leftPort rightPort) :
    planarThreeColouringCount
        (joinFacePortsPlanarPottsInput input
          leftPort rightPort hseparate hsame) =
      ∑ colour : Fin input.val.dartCount → Fin 3,
        if ProperThreeColouring input.val colour ∧
            colour leftPort = colour rightPort then 1 else 0 := by
  classical
  unfold joinFacePortsPlanarPottsInput
  rw [planarThreeColouringCount_joinVertexCorners]
  apply Finset.sum_congr rfl
  intro colour _
  have hiff :
      (ProperThreeColouring input.val colour ∧
        colour (predecessorCorner input leftPort) =
          colour (predecessorCorner input rightPort)) ↔
      (ProperThreeColouring input.val colour ∧
        colour leftPort = colour rightPort) := by
    constructor <;> rintro ⟨hproper, heq⟩
    · refine ⟨hproper, ?_⟩
      calc
        colour leftPort = colour (predecessorCorner input leftPort) :=
          (colour_predecessorCorner input colour hproper leftPort).symm
        _ = colour (predecessorCorner input rightPort) := heq
        _ = colour rightPort :=
          colour_predecessorCorner input colour hproper rightPort
    · refine ⟨hproper, ?_⟩
      calc
        colour (predecessorCorner input leftPort) = colour leftPort :=
          colour_predecessorCorner input colour hproper leftPort
        _ = colour rightPort := heq
        _ = colour (predecessorCorner input rightPort) :=
          (colour_predecessorCorner input colour hproper rightPort).symm
  by_cases h : ProperThreeColouring input.val colour ∧
      colour (predecessorCorner input leftPort) =
        colour (predecessorCorner input rightPort)
  · simp [h, hiff.mp h]
  · have hnot : ¬(ProperThreeColouring input.val colour ∧
        colour leftPort = colour rightPort) :=
      fun hp => h (hiff.mpr hp)
    simp [h, hnot]

end Undec.Core.Holant.Problem
