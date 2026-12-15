module

public import Undec.Core.Holant.Problem.PlanarThreeColouringSectorClauseComponents

/-!
# Literal plane map of Barbanchon's two-way colour converter

Figure 13 consists of two exclusive-crossing diamonds and ten
ordinary edges. The four public terminals `x,b,x',g` occur in that
cyclic order on one certified outer face. This file records the exact
52-dart rotation/pairing tables and their planar embedding. Its
complete terminal-colouring law is proved separately.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

/-- Directed edges are paired consecutively; the underlying graph has
14 vertices and 26 edges. Vertex labels 0,1,2,3 denote `x,x',b,g`.
The two five-vertex diamonds use centres 10 and 13. -/
def twoWayConverterCode : MapCode where
  dartCount := 52
  rotation := ![
    2, 9, 0, 24, 6, 37, 4, 17, 10, 22,
    12, 5, 8, 45, 18, 3, 14, 48, 16, 31,
    1, 42, 20, 13, 26, 32, 28, 36, 30, 39,
    15, 51, 34, 21, 25, 41, 38, 35, 27, 47,
    33, 44, 40, 23, 11, 43, 7, 50, 46, 19,
    29, 49]
  pairing := ![
    1, 0, 3, 2, 5, 4, 7, 6, 9, 8,
    11, 10, 13, 12, 15, 14, 17, 16, 19, 18,
    21, 20, 23, 22, 25, 24, 27, 26, 29, 28,
    31, 30, 33, 32, 35, 34, 37, 36, 39, 38,
    41, 40, 43, 42, 45, 44, 47, 46, 49, 48,
    51, 50]

theorem twoWayConverterCode_wellFormed :
    twoWayConverterCode.WellFormed := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem twoWayConverterCode_counts :
    twoWayConverterCode.vertexCount = 14 ∧
    twoWayConverterCode.edgeCount = 26 ∧
    twoWayConverterCode.faceCount = 14 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

private def twoWayParent : Fin 52 → Fin 52 := ![
  0, 0, 0, 2, 5, 11, 4, 6, 9, 1,
  8, 10, 10, 23, 15, 30, 18, 7, 14, 18,
  22, 20, 9, 22, 3, 24, 24, 26, 26, 28,
  28, 30, 25, 32, 32, 34, 27, 36, 36, 29,
  42, 35, 21, 42, 45, 13, 47, 39, 49, 51,
  51, 31]
private def twoWayRank : Fin 52 → ℕ := ![
  0, 1, 1, 2, 7, 6, 8, 9, 3, 2,
  4, 5, 5, 5, 8, 7, 10, 10, 9, 10,
  4, 5, 3, 4, 3, 4, 4, 5, 5, 6,
  6, 7, 5, 6, 6, 7, 6, 7, 7, 7,
  7, 8, 6, 7, 7, 6, 9, 8, 10, 9,
  9, 8]

private def twoWayRotation : Fin 52 → Fin 52 :=
  twoWayConverterCode.rotation

private def twoWayPairing : Fin 52 → Fin 52 :=
  twoWayConverterCode.pairing

private theorem twoWayParent_step :
    ∀ dart : Fin 52, dart = 0 ∨
      twoWayRotation (twoWayParent dart) = dart ∨
      twoWayPairing (twoWayParent dart) = dart := by
  intro dart
  fin_cases dart <;> decide

private theorem twoWayParent_rank :
    ∀ dart : Fin 52, dart = 0 ∨
      twoWayRank (twoWayParent dart) < twoWayRank dart := by
  intro dart
  fin_cases dart <;> decide

private theorem twoWayRoot_to_all (dart : Fin 52) :
    Relation.EqvGen twoWayConverterCode.ComponentStep
      (0 : Fin 52) dart := by
  suffices h : ∀ rank : ℕ, ∀ dart : Fin 52,
      twoWayRank dart = rank →
        Relation.EqvGen twoWayConverterCode.ComponentStep
          (0 : Fin 52) dart from h (twoWayRank dart) dart rfl
  intro rank
  induction rank using Nat.strong_induction_on with
  | h rank ih =>
    intro dart hrank
    by_cases hroot : dart = 0
    · subst dart
      exact Relation.EqvGen.refl
        (r := twoWayConverterCode.ComponentStep) (0 : Fin 52)
    · have hlt : twoWayRank (twoWayParent dart) < rank := by
        rw [← hrank]
        exact (twoWayParent_rank dart).resolve_left hroot
      have hstep : twoWayConverterCode.ComponentStep
          (twoWayParent dart) dart := by
        rcases twoWayParent_step dart with hzero | hrotation | hpairing
        · exact (hroot hzero).elim
        · exact Or.inl hrotation
        · exact Or.inr hpairing
      exact Relation.EqvGen.trans (0 : Fin 52)
        (twoWayParent dart) dart
        (ih (twoWayRank (twoWayParent dart)) hlt
          (twoWayParent dart) rfl)
        (Relation.EqvGen.rel (twoWayParent dart) dart hstep)

theorem twoWayConverterCode_connected :
    twoWayConverterCode.Connected := by
  intro start target
  apply (twoWayConverterCode.mem_reachableFrom_iff_eqvGen
    twoWayConverterCode_wellFormed start target).2
  exact Relation.EqvGen.trans start (0 : Fin 52) target
    (twoWayRoot_to_all start).symm
    (twoWayRoot_to_all target)

theorem twoWayConverterCode_isPlane :
    twoWayConverterCode.IsPlane := by
  obtain ⟨hv, he, hf⟩ := twoWayConverterCode_counts
  refine ⟨twoWayConverterCode_wellFormed, by decide,
    twoWayConverterCode_connected, ?_⟩
  change (twoWayConverterCode.vertexCount : ℤ) +
    twoWayConverterCode.faceCount - twoWayConverterCode.edgeCount = 2
  rw [hv, he, hf]
  norm_num

/-- One complete face cycle has the terminal order
`x = 0`, `b = 10`, `x' = 6`, `g = 14`. -/
def twoWayConverterOuterWalk : Fin 8 → Fin 52 :=
  ![0, 9, 10, 5, 6, 17, 14, 3]

/-- The four public terminals occur at positions 0, 2, 4, 6
of the same physical face walk. -/
def twoWayConverterOuterTerminal : Fin 4 → Fin 52 :=
  ![0, 10, 6, 14]

theorem twoWayConverterOuterTerminal_at (port : Fin 4) :
    twoWayConverterOuterTerminal port =
      twoWayConverterOuterWalk
        ⟨2 * port.val, by omega⟩ := by
  fin_cases port <;> rfl

theorem twoWayConverterOuterWalk_injective :
    Function.Injective twoWayConverterOuterWalk := by decide

theorem twoWayConverterOuterWalk_step (index : Fin 8) :
    twoWayConverterCode.faceRotation
      (twoWayConverterOuterWalk index) =
    twoWayConverterOuterWalk (index + 1) := by
  fin_cases index <;> rfl

/-- The standalone converter is an official planar Potts input. -/
def twoWayConverterInput : PlanarPottsInput :=
  ⟨twoWayConverterCode, twoWayConverterCode_isPlane⟩

end Undec.Core.Holant.Problem
