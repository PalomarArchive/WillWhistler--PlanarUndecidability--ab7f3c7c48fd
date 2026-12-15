module

public import Undec.Core.Holant.Problem.PlanarPottsFacePortJoin

/-!
# Pointwise colour law for a certified face-port join

The counting theorem is the sum of this pointwise law. The latter is
convenient when several planar joins must be composed without losing
the original dart-colour assignment.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source

theorem properThreeColouring_joinFacePorts_iff
    (input : PlanarPottsInput)
    (leftPort rightPort : Fin input.val.dartCount)
    (hseparate : ¬(input.val.rotationPermutation input.property.1).SameCycle
      leftPort rightPort)
    (hsame : (input.val.facePermutation input.property.1).SameCycle
      leftPort rightPort)
    (colour : Fin input.val.dartCount → Fin 3) :
    ProperThreeColouring
        (joinFacePortsPlanarPottsInput input
          leftPort rightPort hseparate hsame).val colour ↔
      ProperThreeColouring input.val colour ∧
        colour leftPort = colour rightPort := by
  unfold joinFacePortsPlanarPottsInput
  change ProperThreeColouring
      (input.val.joinVertexCorners
        (predecessorCorner input leftPort)
        (predecessorCorner input rightPort)) colour ↔
      ProperThreeColouring input.val colour ∧
        colour leftPort = colour rightPort
  rw [properThreeColouring_joinVertexCorners_iff input.val input.property.1
    (predecessorCorner input leftPort)
    (predecessorCorner input rightPort)
    (predecessorCorners_separate input leftPort rightPort hseparate)
    colour]
  constructor
  · rintro ⟨hproper, heq⟩
    refine ⟨hproper, ?_⟩
    calc
      colour leftPort = colour (predecessorCorner input leftPort) :=
        (colour_predecessorCorner input colour hproper leftPort).symm
      _ = colour (predecessorCorner input rightPort) := heq
      _ = colour rightPort :=
        colour_predecessorCorner input colour hproper rightPort
  · rintro ⟨hproper, heq⟩
    refine ⟨hproper, ?_⟩
    calc
      colour (predecessorCorner input leftPort) = colour leftPort :=
        colour_predecessorCorner input colour hproper leftPort
      _ = colour rightPort := heq
      _ = colour (predecessorCorner input rightPort) :=
        (colour_predecessorCorner input colour hproper rightPort).symm

end Undec.Core.Holant.Problem
