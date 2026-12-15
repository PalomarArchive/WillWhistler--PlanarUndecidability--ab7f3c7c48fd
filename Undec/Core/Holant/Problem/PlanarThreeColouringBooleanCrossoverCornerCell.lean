module

public import Undec.Core.Holant.Problem.PlanarThreeColouringFacePairDuplicatorColour
public import Undec.Core.Holant.Problem.PlanarPottsTriangleAtEdgeColouring

/-!
# A four-socket corner cell for the physical Boolean crossing

Add a triangle at the first rim edge of the six-rim pair wheel. The
new vertex carries the third colour. The outer face has sockets in the
order white, gray, black, gray, black, gray, black. Four sockets can
therefore identify two neighbouring converter frame pairs while a
fresh ordered gray/black pair remains on the outer face.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source

def booleanCrossCornerInput : PlanarPottsInput :=
  triangleAtEdgePlanarPottsInput facePairDuplicatorInput
    (1 : Fin 24) (11 : Fin 24) (by decide) (by
      change (11 : Fin 24) ≠ (1 : Fin 24)
      decide)

def booleanCrossCornerCode : MapCode :=
  triangleAtEdgeMapCode facePairDuplicatorCode
    (1 : Fin 24) (11 : Fin 24)

theorem booleanCrossCornerCode_isPlane : booleanCrossCornerCode.IsPlane := by
  exact booleanCrossCornerInput.property

theorem booleanCrossCornerCode_dartCount :
    booleanCrossCornerCode.dartCount = 28 := by rfl

/-- The complete physical outer face, including the new white socket. -/
def booleanCrossCornerOuterFaceWalk : Fin 7 → Fin 28 := ![
  25, 2, 4, 6, 8, 10, 27]

theorem booleanCrossCornerOuterFaceWalk_injective :
    Function.Injective booleanCrossCornerOuterFaceWalk := by decide

theorem booleanCrossCornerOuterFaceWalk_step (index : Fin 7) :
    booleanCrossCornerCode.faceRotation
      (booleanCrossCornerOuterFaceWalk index) =
        booleanCrossCornerOuterFaceWalk (index + 1) := by
  fin_cases index <;> rfl

end Undec.Core.Holant.Problem
