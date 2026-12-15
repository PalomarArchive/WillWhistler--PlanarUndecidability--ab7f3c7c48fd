module

public import Undec.Core.Holant.Problem.PlanarThreeColouringPrismPhysicalCoreMap
public import Undec.Core.Holant.Problem.PlanarThreeColouringFacePairDuplicator
public import Undec.Core.Holant.Source.MapDisjointSumJoin
public import Undec.Core.Holant.Source.MapVertexCornerJoin

/-!
# Full physical prism with two dark frame-pair sectors

The 306-dart two-converter core has one dark ordered pair on its outer
face. A 24-dart three-pair wheel is attached at that pair with reversed
wheel port order: core black joins wheel port `2`, and core gray joins
wheel port `0`. The remaining two wheel pairs become two distinct dark
outer-face resources, matching Figure 17's left and bottom sectors.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

def prismFullFirstJoin : MapCode :=
  (prismPhysicalCoreCode.disjointSum facePairDuplicatorCode).joinVertexCorners
    (finSumFinEquiv (Sum.inl (⟨110, by decide⟩ : Fin 306)))
    (finSumFinEquiv (Sum.inr (⟨1, by decide⟩ : Fin 24)))

theorem prismFullFirstJoin_isPlane : prismFullFirstJoin.IsPlane := by
  exact prismPhysicalCoreCode.disjointSum_joinVertexCorners_isPlane
    facePairDuplicatorCode prismPhysicalCoreCode_isPlane
      facePairDuplicatorCode_isPlane
        ⟨110, by decide⟩ ⟨1, by decide⟩

/-- Second, identify the gray vertices at core site `62` and wheel
site `11`; these sites target the same remaining face after the first
attachment. No edge or dart is added. -/
def prismPhysicalFullCode : MapCode :=
  prismFullFirstJoin.joinVertexCorners
    ⟨62, by decide⟩ ⟨317, by decide⟩

theorem prismPhysicalFullSecond_sites_separate :
    ¬(prismFullFirstJoin.rotationPermutation
      prismFullFirstJoin_isPlane.1).SameCycle
        (⟨62, by decide⟩ : Fin prismFullFirstJoin.dartCount)
          ⟨317, by decide⟩ := by
  decide

theorem prismPhysicalFullCode_dartCount :
    prismPhysicalFullCode.dartCount = 330 := by rfl

theorem prismPhysicalFullCode_isPlane :
    prismPhysicalFullCode.IsPlane := by
  apply prismFullFirstJoin.joinVertexCorners_isPlane
    prismFullFirstJoin_isPlane
      ⟨62, by decide⟩ ⟨317, by decide⟩
  · exact prismPhysicalFullSecond_sites_separate
  · decide

/-- The actual 19-dart outer-face cycle after both joins. -/
def prismPhysicalFullOuterFaceWalk : Fin 19 → Fin 330 := ![
  2, 21, 304, 172, 155, 156, 214, 209, 210, 262,
  257, 104, 111, 308, 310, 312, 314, 316, 5]

theorem prismPhysicalFullOuterFaceWalk_injective :
    Function.Injective prismPhysicalFullOuterFaceWalk := by decide

theorem prismPhysicalFullOuterFaceWalk_step (index : Fin 19) :
    prismPhysicalFullCode.faceRotation
      (prismPhysicalFullOuterFaceWalk index) =
        prismPhysicalFullOuterFaceWalk (index + 1) := by
  fin_cases index <;> rfl

/-- The full nine-terminal outer-face order: high, low, light gray,
light white, full, then the two dark `(gray,black)` pairs. -/
def prismPhysicalFullOuterPort : Fin 9 → Fin 330 := ![
  2, 156, 214, 262, 104, 310, 312, 314, 316]

def prismPhysicalFullOuterPosition : Fin 9 → Fin 19 := ![
  0, 5, 6, 9, 11, 14, 15, 16, 17]

theorem prismPhysicalFullOuterPosition_strictMono :
    StrictMono prismPhysicalFullOuterPosition := by decide

theorem prismPhysicalFullOuterPort_at (port : Fin 9) :
    prismPhysicalFullOuterPort port =
      prismPhysicalFullOuterFaceWalk
        (prismPhysicalFullOuterPosition port) := by
  fin_cases port <;> rfl

end Undec.Core.Holant.Problem
