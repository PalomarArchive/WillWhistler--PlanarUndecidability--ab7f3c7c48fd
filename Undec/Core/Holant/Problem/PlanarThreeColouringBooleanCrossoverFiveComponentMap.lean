module

public import Undec.Core.Holant.Problem.PlanarThreeColouringPaperOneWayConverterMap
public import Undec.Core.Holant.Problem.PlanarThreeColouringExclusiveCrossover
public import Undec.Core.Holant.Source.MapDisjointSumJoin

/-!
# Physical five-component Boolean crossing skeleton

Four literal 152-dart Figure 14 converters meet the four rim vertices
of the 16-dart exclusive crossing. Each attachment identifies one
signal vertex across previously disconnected plane maps. The resulting
624-dart plane map has one 48-dart outer face containing the four
primary binary signals in cyclic order, and both frame pairs of every
converter. Corner reference routing and the white guard are further
physical operations; they are not included in this skeleton.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

/-- West converter output joins the first exclusive rim vertex. -/
def booleanCrossWest : MapCode :=
  (exclusiveCrossoverCode.disjointSum paperOneWayConverterCode).joinVertexCorners
    (finSumFinEquiv (Sum.inl (⟨7, by decide⟩ : Fin 16)))
    (finSumFinEquiv (Sum.inr (⟨106, by decide⟩ : Fin 152)))

theorem booleanCrossWest_isPlane : booleanCrossWest.IsPlane :=
  exclusiveCrossoverCode.disjointSum_joinVertexCorners_isPlane
    paperOneWayConverterCode exclusiveCrossoverCode_isPlane
      paperOneWayConverterCode_isPlane
        ⟨7, by decide⟩ ⟨106, by decide⟩

/-- North converter output joins the second rim vertex. -/
def booleanCrossNorth : MapCode :=
  (booleanCrossWest.disjointSum paperOneWayConverterCode).joinVertexCorners
    (finSumFinEquiv (Sum.inl (⟨1, by decide⟩ : Fin 168)))
    (finSumFinEquiv (Sum.inr (⟨106, by decide⟩ : Fin 152)))

theorem booleanCrossNorth_isPlane : booleanCrossNorth.IsPlane :=
  booleanCrossWest.disjointSum_joinVertexCorners_isPlane
    paperOneWayConverterCode booleanCrossWest_isPlane
      paperOneWayConverterCode_isPlane
        ⟨1, by decide⟩ ⟨106, by decide⟩

/-- East converter output joins the third rim vertex. -/
def booleanCrossEast : MapCode :=
  (booleanCrossNorth.disjointSum paperOneWayConverterCode).joinVertexCorners
    (finSumFinEquiv (Sum.inl (⟨3, by decide⟩ : Fin 320)))
    (finSumFinEquiv (Sum.inr (⟨106, by decide⟩ : Fin 152)))

theorem booleanCrossEast_isPlane : booleanCrossEast.IsPlane :=
  booleanCrossNorth.disjointSum_joinVertexCorners_isPlane
    paperOneWayConverterCode booleanCrossNorth_isPlane
      paperOneWayConverterCode_isPlane
        ⟨3, by decide⟩ ⟨106, by decide⟩

/-- South converter output joins the fourth rim vertex. -/
def booleanCrossFiveComponentCode : MapCode :=
  (booleanCrossEast.disjointSum paperOneWayConverterCode).joinVertexCorners
    (finSumFinEquiv (Sum.inl (⟨5, by decide⟩ : Fin 472)))
    (finSumFinEquiv (Sum.inr (⟨106, by decide⟩ : Fin 152)))

theorem booleanCrossFiveComponentCode_isPlane :
    booleanCrossFiveComponentCode.IsPlane :=
  booleanCrossEast.disjointSum_joinVertexCorners_isPlane
    paperOneWayConverterCode booleanCrossEast_isPlane
      paperOneWayConverterCode_isPlane
        ⟨5, by decide⟩ ⟨106, by decide⟩

theorem booleanCrossFiveComponentCode_dartCount :
    booleanCrossFiveComponentCode.dartCount = 624 := by rfl

/-- The physical outer-face cycle with all four signals and all eight
ordered converter frame pairs. -/
def booleanCrossFiveComponentOuterFaceWalk : Fin 48 → Fin 624 := ![
  18, 37, 40, 132, 123, 0, 272, 279,
  227, 224, 231, 173, 170, 189, 192, 284,
  275, 2, 424, 431, 379, 376, 383, 325,
  322, 341, 344, 436, 427, 4, 576, 583,
  531, 528, 535, 477, 474, 493, 496, 588,
  579, 6, 120, 127, 75, 72, 79, 21]

theorem booleanCrossFiveComponentOuterFaceWalk_injective :
    Function.Injective booleanCrossFiveComponentOuterFaceWalk := by decide

theorem booleanCrossFiveComponentOuterFaceWalk_step (index : Fin 48) :
    booleanCrossFiveComponentCode.faceRotation
      (booleanCrossFiveComponentOuterFaceWalk index) =
        booleanCrossFiveComponentOuterFaceWalk (index + 1) := by
  fin_cases index <;> rfl

/-- The four binary signal vertices appear west, north, east, south. -/
def booleanCrossFiveComponentSignalPort : Fin 4 → Fin 624 := ![
  18, 170, 322, 474]

def booleanCrossFiveComponentSignalPosition : Fin 4 → Fin 48 := ![
  0, 12, 24, 36]

theorem booleanCrossFiveComponentSignalPosition_strictMono :
    StrictMono booleanCrossFiveComponentSignalPosition := by decide

theorem booleanCrossFiveComponentSignalPort_at (port : Fin 4) :
    booleanCrossFiveComponentSignalPort port =
      booleanCrossFiveComponentOuterFaceWalk
        (booleanCrossFiveComponentSignalPosition port) := by
  fin_cases port <;> rfl

/-- Outer-face ports in exact cyclic order: four signals separated by
the two neighbouring converters' frame pairs in each sector. -/
def booleanCrossFiveComponentAllPorts : Fin 20 → Fin 624 := ![
  18, 40, 132, 227, 173,
  170, 192, 284, 379, 325,
  322, 344, 436, 531, 477,
  474, 496, 588, 75, 21]

def booleanCrossFiveComponentAllPositions : Fin 20 → Fin 48 := ![
  0, 2, 3, 8, 11,
  12, 14, 15, 20, 23,
  24, 26, 27, 32, 35,
  36, 38, 39, 44, 47]

theorem booleanCrossFiveComponentAllPositions_strictMono :
    StrictMono booleanCrossFiveComponentAllPositions := by decide

theorem booleanCrossFiveComponentAllPorts_at (port : Fin 20) :
    booleanCrossFiveComponentAllPorts port =
      booleanCrossFiveComponentOuterFaceWalk
        (booleanCrossFiveComponentAllPositions port) := by
  fin_cases port <;> rfl

end Undec.Core.Holant.Problem
