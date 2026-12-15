module

public import Undec.Core.Holant.Problem.PlanarPottsFacePortJoin

/-!
# Rotation target table of a face-port join

The physical map operation at visible ports swaps exactly those two
rotation targets. This computational form avoids evaluating
noncomputable predecessor certificates when checking a fixed map.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.MapCode

def swapRotationTargets (code : MapCode)
    (left right : Fin code.dartCount) : MapCode where
  dartCount := code.dartCount
  rotation := fun dart => Equiv.swap left right (code.rotation dart)
  pairing := code.pairing

end Undec.Core.Holant.Source.MapCode

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source

theorem joinFacePortsPlanarPottsInput_code
    (input : PlanarPottsInput)
    (left right : Fin input.val.dartCount)
    (hseparate : ¬(input.val.rotationPermutation input.property.1).SameCycle
      left right)
    (hsame : (input.val.facePermutation input.property.1).SameCycle
      left right) :
    (joinFacePortsPlanarPottsInput input left right hseparate hsame).val =
      input.val.swapRotationTargets left right := by
  change MapCode.mk input.val.dartCount
      (fun dart => Equiv.swap
      (input.val.rotation (predecessorCorner input left))
      (input.val.rotation (predecessorCorner input right))
      (input.val.rotation dart)) input.val.pairing =
    MapCode.mk input.val.dartCount
      (fun dart => Equiv.swap left right (input.val.rotation dart))
      input.val.pairing
  congr 1
  funext dart
  rw [rotation_predecessorCorner, rotation_predecessorCorner]

end Undec.Core.Holant.Problem
