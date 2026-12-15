module

public import Undec.Core.Holant.Problem.PlanarPottsAnchor
public import Undec.Core.Holant.Source.MapRootedSpanningCertificate

/-!
# Hunt's weakly parsimonious 3-colour crossover

This 17-vertex, 32-edge rotation system transcribes Barbanchon,
"On Unique Graph 3-Colorability and Parsimonious Reductions in the Plane",
Figure 8 (2004, p. 464). Barbanchon attributes the box to Hunt,
Stearns, and Marathe's unpublished 2001 work. The four terminal vertices
are `x, y, x', y'` in clockwise exterior order.

Each edge has two consecutive darts. In the edge list below, dart `2*i`
points from the first endpoint to the second; dart `2*i+1` points back.
The rotation table is clockwise around vertices in the printed drawing.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

/-- Vertex IDs: `0=x`, `1=y`, `2=x'`, `3=y'`; the thirteen
internal vertices are `4` through `16`, left-to-right in Figure 8. -/
def huntWeakCrossoverEdge : Fin 32 → Fin 17 × Fin 17 := ![
  (0,4),(0,5),(0,6), (1,4),(1,7),(1,16),
  (2,11),(2,13),(2,14),(2,15),(2,16),
  (3,6),(3,9),(3,15), (4,7),
  (5,6),(5,7),(5,8),(5,9),
  (7,8),(7,10),(7,14), (8,9),(8,14),
  (9,14),(9,15), (10,11),(10,12),
  (11,13),(11,16), (12,13), (13,14)]

/-- The source vertex of each numbered dart, matching the edge table. -/
def huntWeakCrossoverDartVertex : Fin 64 → Fin 17 := ![
  0,4, 0,5, 0,6, 1,4, 1,7, 1,16, 2,11, 2,13, 2,14, 2,15, 2,16,
  3,6, 3,9, 3,15, 4,7, 5,6, 5,7, 5,8, 5,9, 7,8, 7,10, 7,14,
  8,9, 8,14, 9,14, 9,15, 10,11, 10,12, 11,13, 11,16, 12,13, 13,14]

/-- Exact numbered rotation system; pairing exchanges darts `2*i` and `2*i+1`. -/
def huntWeakCrossoverCode : MapCode where
  dartCount := 64
  rotation := ![
    2,7,4,32,0,31,10,28,6,40,8,21,20,56,12,62,
    14,49,16,27,18,59,24,5,26,37,22,51,1,9,3,23,
    34,29,36,39,30,45,33,46,42,52,38,63,35,48,44,43,
    50,47,25,19,54,58,41,60,53,15,13,11,55,57,61,17]
  pairing := ![
    1,0,3,2,5,4,7,6,9,8,11,10,13,12,15,14,
    17,16,19,18,21,20,23,22,25,24,27,26,29,28,31,30,
    33,32,35,34,37,36,39,38,41,40,43,42,45,44,47,46,
    49,48,51,50,53,52,55,54,57,56,59,58,61,60,63,62]

private theorem huntWeakCrossoverCode_wellFormed :
    huntWeakCrossoverCode.WellFormed := by decide

private theorem huntWeakCrossoverCode_vertexCount :
    huntWeakCrossoverCode.vertexCount = 17 := by decide

private theorem huntWeakCrossoverCode_faceCount :
    huntWeakCrossoverCode.faceCount = 17 := by decide

/-- A rank-decreasing spanning certificate on the 64 actual darts. -/
private def huntWeakCrossoverParent : Fin 64 → Fin 64 := ![
  0,0,0,2,2,4,7,1,10,29,6,10,13,58,16,14,
  18,63,20,18,21,11,23,31,22,24,24,26,7,28,31,5,
  3,32,32,34,34,36,39,35,9,40,40,42,45,37,39,46,
  45,48,48,27,41,52,52,54,13,56,59,21,55,62,63,43]

private def huntWeakCrossoverRank : Fin 64 → ℕ := ![
  0,1,1,2,2,3,3,2,5,5,4,5,10,9,10,11,
  9,10,8,9,7,6,6,5,7,8,8,9,3,4,5,4,
  3,4,4,5,5,6,7,6,6,7,7,8,8,7,7,8,
  8,9,9,10,8,9,9,10,10,11,8,7,11,11,10,9]

private theorem huntWeakCrossoverCode_connected :
    huntWeakCrossoverCode.Connected := by
  apply huntWeakCrossoverCode.connected_of_parent_rank
    huntWeakCrossoverCode_wellFormed (0 : Fin 64)
      huntWeakCrossoverParent huntWeakCrossoverRank
  · intro dart
    change dart = (0 : Fin 64) ∨
      huntWeakCrossoverCode.rotation (huntWeakCrossoverParent dart) = dart ∨
        huntWeakCrossoverCode.pairing (huntWeakCrossoverParent dart) = dart
    fin_cases dart <;>
      first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
        exact Or.inr (Or.inr rfl)
  · intro dart
    by_cases hroot : dart = (0 : Fin 64)
    · exact Or.inl hroot
    · right
      fin_cases dart <;>
        first | exact False.elim (hroot rfl) | decide

/-- The printed embedding is connected and has Euler characteristic two. -/
theorem huntWeakCrossoverCode_isPlane : huntWeakCrossoverCode.IsPlane := by
  refine ⟨huntWeakCrossoverCode_wellFormed, by decide,
    huntWeakCrossoverCode_connected, ?_⟩
  change (huntWeakCrossoverCode.vertexCount : ℤ) +
    (huntWeakCrossoverCode.faceCount : ℤ) -
    (huntWeakCrossoverCode.edgeCount : ℤ) = 2
  rw [huntWeakCrossoverCode_vertexCount, huntWeakCrossoverCode_faceCount]
  rfl

def huntWeakCrossoverInput : PlanarPottsInput :=
  ⟨huntWeakCrossoverCode, huntWeakCrossoverCode_isPlane⟩

/-- Exact exterior face walk, starting at the west input dart. -/
def huntWeakCrossoverOuterFaceWalk : Fin 8 → Fin 64 := ![
  0,7,10,21,18,27,22,5]

theorem huntWeakCrossoverOuterFaceWalk_injective :
    Function.Injective huntWeakCrossoverOuterFaceWalk := by decide

theorem huntWeakCrossoverOuterFaceWalk_step (index : Fin 8) :
    huntWeakCrossoverCode.faceRotation
      (huntWeakCrossoverOuterFaceWalk index) =
        huntWeakCrossoverOuterFaceWalk (index + 1) := by
  fin_cases index <;> rfl

/-- Boundary ports in exterior cyclic order `x, y, x', y'`. -/
def huntWeakCrossoverPort : Fin 4 → Fin 64 := ![0,10,18,22]

def huntWeakCrossoverPortPosition : Fin 4 → Fin 8 := ![0,2,4,6]

theorem huntWeakCrossoverPortPosition_strictMono :
    StrictMono huntWeakCrossoverPortPosition := by decide

theorem huntWeakCrossoverPort_at (index : Fin 4) :
    huntWeakCrossoverPort index =
      huntWeakCrossoverOuterFaceWalk (huntWeakCrossoverPortPosition index) := by
  fin_cases index <;> rfl

end Undec.Core.Holant.Problem
