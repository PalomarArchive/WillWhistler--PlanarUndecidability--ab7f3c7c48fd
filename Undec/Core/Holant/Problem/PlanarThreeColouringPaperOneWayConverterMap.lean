module

public import Undec.Core.Holant.Problem.PlanarThreeColouringPaperOneWayReducedFibre

/-!
# Literal plane map of the paper's sector-propagating one-way converter

Barbanchon Figure 14 glues three exclusive-crossing diamonds and two
Figure 13 two-way converters at their named public vertices. The
resulting simple graph has 34 vertices and 76 edges. This module gives
its exact 152-dart rotation/pairing tables, a plane-map certificate, and
one outer face walk exhibiting `x,b_top,g_top,x',b_bottom,g_bottom` in
cyclic order. The complete proper-colouring fibre is a separate proof.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

/-- The physical graph has two reference-pair outputs on opposite
sides of the signal line. All directed edges are paired consecutively. -/
def paperOneWayConverterCode : MapCode where
  dartCount := 152
  rotation := ![
  4, 6, 0, 21, 2, 11, 8, 3, 10, 45,
  1, 49, 16, 30, 12, 58, 18, 39, 14, 99,
  24, 42, 20, 46, 22, 116, 28, 44, 40, 43,
  34, 15, 26, 68, 36, 55, 32, 91, 13, 102,
  38, 47, 27, 23, 7, 50, 29, 25, 9, 60,
  52, 33, 48, 70, 31, 83, 54, 63, 56, 19,
  64, 53, 5, 94, 62, 77, 51, 88, 66, 37,
  72, 78, 74, 82, 76, 85, 61, 97, 80, 67,
  71, 87, 84, 81, 73, 93, 79, 90, 86, 69,
  35, 89, 57, 96, 92, 65, 75, 95, 17, 108,
  98, 120, 100, 115, 106, 111, 104, 146, 112, 101,
  59, 144, 110, 123, 41, 130, 118, 107, 114, 149,
  122, 133, 109, 143, 103, 134, 124, 138, 126, 150,
  128, 119, 125, 140, 132, 137, 127, 105, 136, 129,
  142, 135, 121, 145, 141, 113, 148, 139, 117, 151,
  147, 131]
  pairing := ![
  1, 0, 3, 2, 5, 4, 7, 6, 9, 8,
  11, 10, 13, 12, 15, 14, 17, 16, 19, 18,
  21, 20, 23, 22, 25, 24, 27, 26, 29, 28,
  31, 30, 33, 32, 35, 34, 37, 36, 39, 38,
  41, 40, 43, 42, 45, 44, 47, 46, 49, 48,
  51, 50, 53, 52, 55, 54, 57, 56, 59, 58,
  61, 60, 63, 62, 65, 64, 67, 66, 69, 68,
  71, 70, 73, 72, 75, 74, 77, 76, 79, 78,
  81, 80, 83, 82, 85, 84, 87, 86, 89, 88,
  91, 90, 93, 92, 95, 94, 97, 96, 99, 98,
  101, 100, 103, 102, 105, 104, 107, 106, 109, 108,
  111, 110, 113, 112, 115, 114, 117, 116, 119, 118,
  121, 120, 123, 122, 125, 124, 127, 126, 129, 128,
  131, 130, 133, 132, 135, 134, 137, 136, 139, 138,
  141, 140, 143, 142, 145, 144, 147, 146, 149, 148,
  151, 150]

theorem paperOneWayConverterCode_wellFormed :
    paperOneWayConverterCode.WellFormed := by decide

set_option maxHeartbeats 10000000 in
theorem paperOneWayConverterCode_counts :
    paperOneWayConverterCode.vertexCount = 34 ∧
    paperOneWayConverterCode.edgeCount = 76 ∧
    paperOneWayConverterCode.faceCount = 44 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

private def paperOneWayParent : Fin 152 → Fin 152 := ![
  0, 0, 4, 2, 0, 4, 1, 6, 6, 8,
  11, 5, 13, 38, 15, 31, 12, 16, 16, 18,
  21, 3, 24, 43, 20, 24, 27, 42, 26, 28,
  13, 30, 33, 51, 30, 34, 37, 69, 40, 38,
  28, 40, 21, 42, 45, 9, 23, 46, 49, 11,
  45, 50, 50, 61, 56, 54, 57, 92, 15, 58,
  49, 60, 64, 62, 60, 64, 68, 66, 33, 68,
  53, 70, 70, 72, 72, 96, 77, 65, 71, 78,
  78, 80, 73, 82, 82, 75, 88, 81, 67, 88,
  91, 37, 94, 92, 63, 94, 97, 77, 100, 98,
  102, 100, 39, 102, 106, 104, 107, 117, 99, 108,
  111, 105, 108, 145, 118, 114, 25, 116, 116, 118,
  101, 120, 120, 122, 126, 124, 128, 126, 130, 128,
  115, 130, 133, 121, 125, 141, 138, 136, 139, 147,
  141, 144, 140, 123, 111, 144, 107, 146, 149, 119,
  151, 149]
private def paperOneWayRank : Fin 152 → ℕ := ![
  0, 1, 2, 3, 1, 2, 2, 3, 3, 4,
  4, 3, 12, 11, 15, 14, 13, 14, 14, 15,
  5, 4, 7, 7, 6, 7, 7, 6, 8, 9,
  12, 13, 9, 8, 13, 14, 12, 11, 10, 11,
  9, 10, 5, 6, 6, 5, 8, 9, 5, 4,
  6, 7, 7, 7, 13, 14, 12, 11, 15, 16,
  5, 6, 7, 8, 6, 7, 10, 11, 9, 10,
  8, 9, 9, 10, 10, 11, 9, 8, 10, 11,
  11, 12, 11, 12, 12, 12, 13, 13, 12, 13,
  13, 12, 10, 11, 9, 10, 10, 9, 14, 15,
  13, 14, 12, 13, 12, 13, 11, 10, 16, 17,
  15, 14, 17, 17, 10, 11, 8, 9, 9, 10,
  15, 16, 16, 17, 15, 16, 14, 15, 13, 14,
  12, 13, 18, 17, 17, 17, 15, 16, 14, 13,
  17, 16, 18, 18, 15, 16, 11, 12, 12, 11,
  13, 12]
private def paperOneWayRotation : Fin 152 → Fin 152 :=
  paperOneWayConverterCode.rotation
private def paperOneWayPairing : Fin 152 → Fin 152 :=
  paperOneWayConverterCode.pairing

private theorem paperOneWayParent_step :
    ∀ dart : Fin 152, dart = 0 ∨
      paperOneWayRotation (paperOneWayParent dart) = dart ∨
      paperOneWayPairing (paperOneWayParent dart) = dart := by
  intro dart
  fin_cases dart <;> decide

private theorem paperOneWayParent_rank :
    ∀ dart : Fin 152, dart = 0 ∨
      paperOneWayRank (paperOneWayParent dart) <
        paperOneWayRank dart := by
  intro dart
  fin_cases dart <;> decide

private theorem paperOneWayRoot_to_all (dart : Fin 152) :
    Relation.EqvGen paperOneWayConverterCode.ComponentStep
      (0 : Fin 152) dart := by
  suffices h : ∀ rank : ℕ, ∀ dart : Fin 152,
      paperOneWayRank dart = rank →
        Relation.EqvGen paperOneWayConverterCode.ComponentStep
          (0 : Fin 152) dart from h (paperOneWayRank dart) dart rfl
  intro rank
  induction rank using Nat.strong_induction_on with
  | h rank ih =>
    intro dart hrank
    by_cases hroot : dart = 0
    · subst dart
      exact Relation.EqvGen.refl
        (r := paperOneWayConverterCode.ComponentStep) (0 : Fin 152)
    · have hlt : paperOneWayRank (paperOneWayParent dart) < rank := by
        rw [← hrank]
        exact (paperOneWayParent_rank dart).resolve_left hroot
      have hstep : paperOneWayConverterCode.ComponentStep
          (paperOneWayParent dart) dart := by
        rcases paperOneWayParent_step dart with hzero | hrotation | hpairing
        · exact (hroot hzero).elim
        · exact Or.inl hrotation
        · exact Or.inr hpairing
      exact Relation.EqvGen.trans (0 : Fin 152)
        (paperOneWayParent dart) dart
        (ih (paperOneWayRank (paperOneWayParent dart)) hlt
          (paperOneWayParent dart) rfl)
        (Relation.EqvGen.rel (paperOneWayParent dart) dart hstep)

theorem paperOneWayConverterCode_connected :
    paperOneWayConverterCode.Connected := by
  intro start target
  apply (paperOneWayConverterCode.mem_reachableFrom_iff_eqvGen
    paperOneWayConverterCode_wellFormed start target).2
  exact Relation.EqvGen.trans start (0 : Fin 152) target
    (paperOneWayRoot_to_all start).symm
    (paperOneWayRoot_to_all target)

theorem paperOneWayConverterCode_isPlane :
    paperOneWayConverterCode.IsPlane := by
  obtain ⟨hv, he, hf⟩ := paperOneWayConverterCode_counts
  refine ⟨paperOneWayConverterCode_wellFormed, by decide,
    paperOneWayConverterCode_connected, ?_⟩
  change (paperOneWayConverterCode.vertexCount : ℤ) +
    paperOneWayConverterCode.faceCount -
    paperOneWayConverterCode.edgeCount = 2
  rw [hv, he, hf]
  norm_num

/-- The complete eleven-dart outer face cycle. -/
def paperOneWayOuterWalk : Fin 11 → Fin 152 := ![
  2, 21, 24, 116, 107, 104, 111, 59, 56, 63,
  5]

/-- Strictly separated physical terminals in the cyclic order
`x,b_top,g_top,x',b_bottom,g_bottom`. -/
def paperOneWayOuterTerminal : Fin 6 → Fin 152 := ![
  2, 24, 116, 104, 59, 5]

def paperOneWayOuterPosition : Fin 6 → Fin 11 :=
  ![0, 2, 3, 5, 7, 10]

theorem paperOneWayOuterPosition_strictMono :
    StrictMono paperOneWayOuterPosition := by decide

theorem paperOneWayOuterWalk_injective :
    Function.Injective paperOneWayOuterWalk := by decide

theorem paperOneWayOuterWalk_step (index : Fin 11) :
    paperOneWayConverterCode.faceRotation
      (paperOneWayOuterWalk index) =
    paperOneWayOuterWalk (index + 1) := by
  fin_cases index <;> rfl

theorem paperOneWayOuterTerminal_at (port : Fin 6) :
    paperOneWayOuterTerminal port =
      paperOneWayOuterWalk (paperOneWayOuterPosition port) := by
  fin_cases port <;> rfl

def paperOneWayConverterInput : PlanarPottsInput :=
  ⟨paperOneWayConverterCode, paperOneWayConverterCode_isPlane⟩

end Undec.Core.Holant.Problem
