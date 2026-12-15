module

public import Undec.Core.Holant.Problem.CountingOneInThreeCrossoverFormula
public import Undec.Core.Holant.Source.MapComponentReachability
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# A certified plane incidence map for the one-in-three crossover

The 36 clause occurrences of `oneInThreeCrossoverFormula` give 72
numbered darts. Edge `3c+k` joins clause `c` to its `k`-th variable
occurrence; its even dart points from the clause to the variable and its
odd dart points back. The explicit rotation follows a plane embedding
with the four boundary variable ports in cyclic order `x,y,x',y'`.

This certificate addresses the fixed local crossover. Replacing a
crossing in an arbitrary plane formula still requires a costed splice
operation and a global count-preserving substitution theorem.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source

set_option maxRecDepth 4096

/-- Rotation and pairing tables for the 17-variable, 12-clause incidence
graph. Vertex rotations have 29 cycles; the face rotation has nine. -/
def oneInThreeCrossoverIncidenceCode : MapCode where
  dartCount := 72
  rotation := ![
    4, 61, 0, 15, 2, 11, 8, 19, 10, 17, 6, 5,
    14, 31, 16, 3, 12, 9, 22, 7, 18, 33, 20, 29,
    26, 37, 28, 35, 24, 23, 32, 49, 34, 21, 30, 27,
    40, 25, 36, 51, 38, 47, 44, 55, 46, 53, 42, 41,
    50, 67, 52, 39, 48, 45, 58, 43, 54, 69, 56, 65,
    62, 1, 64, 71, 60, 59, 68, 13, 70, 57, 66, 63]
  pairing := ![
    1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10,
    13, 12, 15, 14, 17, 16, 19, 18, 21, 20, 23, 22,
    25, 24, 27, 26, 29, 28, 31, 30, 33, 32, 35, 34,
    37, 36, 39, 38, 41, 40, 43, 42, 45, 44, 47, 46,
    49, 48, 51, 50, 53, 52, 55, 54, 57, 56, 59, 58,
    61, 60, 63, 62, 65, 64, 67, 66, 69, 68, 71, 70]

/-- Table-local well-formedness is checked separately from connectivity
to keep the finite certificate small. -/
theorem oneInThreeCrossoverIncidenceCode_wellFormed :
    oneInThreeCrossoverIncidenceCode.WellFormed := by
  decide

/-- The displayed rotation has exactly the intended 29 vertices and
nine faces: `29 − 36 + 9 = 2`. -/
theorem oneInThreeCrossoverIncidenceCode_counts :
    oneInThreeCrossoverIncidenceCode.vertexCount = 29 ∧
    oneInThreeCrossoverIncidenceCode.edgeCount = 36 ∧
    oneInThreeCrossoverIncidenceCode.faceCount = 9 := by
  refine ⟨?_, ?_, ?_⟩
  · decide
  · decide
  · decide

/-- Parent pointers form a directed spanning tree from dart zero;
each pointer is one forward rotation or pairing step. -/
private def crossoverParent : Fin 72 → Fin 72 := ![
  0, 0, 4, 2, 0, 4, 10, 6, 6, 8, 11, 5,
  16, 12, 15, 3, 14, 16, 19, 7, 22, 20, 18, 22,
  28, 24, 24, 35, 29, 23, 31, 13, 30, 32, 32, 34,
  38, 25, 39, 51, 36, 47, 43, 55, 42, 53, 44, 46,
  49, 31, 48, 50, 50, 52, 56, 54, 58, 56, 59, 65,
  61, 1, 60, 62, 62, 64, 70, 66, 66, 68, 71, 63]

private def crossoverRank : Fin 72 → ℕ := ![
  0, 1, 2, 3, 1, 2, 5, 6, 6, 7, 4, 3,
  7, 8, 5, 4, 6, 7, 8, 7, 10, 11, 9, 10,
  13, 14, 14, 14, 12, 11, 10, 9, 11, 12, 12, 13,
  16, 15, 15, 14, 17, 17, 13, 12, 14, 15, 15, 16,
  11, 10, 12, 13, 13, 14, 10, 11, 9, 10, 8, 7,
  3, 2, 4, 5, 5, 6, 8, 9, 9, 10, 7, 6]

private def crossoverRotation : Fin 72 → Fin 72 :=
  oneInThreeCrossoverIncidenceCode.rotation

private def crossoverPairing : Fin 72 → Fin 72 :=
  oneInThreeCrossoverIncidenceCode.pairing

private theorem crossoverParent_step_raw :
    ∀ dart : Fin 72, dart = 0 ∨
      crossoverRotation (crossoverParent dart) = dart ∨
      crossoverPairing (crossoverParent dart) = dart := by
  decide

private theorem crossoverParent_step (dart : Fin 72) (hne : dart ≠ 0) :
    oneInThreeCrossoverIncidenceCode.ComponentStep
      (crossoverParent dart) dart := by
  rcases crossoverParent_step_raw dart with hzero | hrotation | hpairing
  · exact (hne hzero).elim
  · exact Or.inl hrotation
  · exact Or.inr hpairing

private theorem crossoverParent_rank_raw :
    ∀ dart : Fin 72, dart = 0 ∨
      crossoverRank (crossoverParent dart) < crossoverRank dart := by
  decide

private theorem crossoverParent_rank (dart : Fin 72) (hne : dart ≠ 0) :
    crossoverRank (crossoverParent dart) < crossoverRank dart :=
  (crossoverParent_rank_raw dart).resolve_left hne

private theorem crossoverRoot_to_all (dart : Fin 72) :
    Relation.EqvGen oneInThreeCrossoverIncidenceCode.ComponentStep
      (0 : Fin 72) dart := by
  suffices h : ∀ rank : ℕ, ∀ dart : Fin 72,
      crossoverRank dart = rank →
        Relation.EqvGen oneInThreeCrossoverIncidenceCode.ComponentStep
          (0 : Fin 72) dart from h (crossoverRank dart) dart rfl
  intro rank
  induction rank using Nat.strong_induction_on with
  | h rank ih =>
    intro dart hrank
    by_cases hroot : dart = 0
    · subst dart
      exact Relation.EqvGen.refl
        (r := oneInThreeCrossoverIncidenceCode.ComponentStep) (0 : Fin 72)
    · have hlt : crossoverRank (crossoverParent dart) < rank := by
        rw [← hrank]
        exact crossoverParent_rank dart hroot
      exact Relation.EqvGen.trans (0 : Fin 72)
        (crossoverParent dart) dart
        (ih (crossoverRank (crossoverParent dart)) hlt
          (crossoverParent dart) rfl)
        (Relation.EqvGen.rel (crossoverParent dart) dart
          (crossoverParent_step dart hroot))

/-- The spanning tree proves all-pairs connectedness through the
existing equivalence between component walks and bounded closure. -/
theorem oneInThreeCrossoverIncidenceCode_connected :
    oneInThreeCrossoverIncidenceCode.Connected := by
  intro start target
  apply (oneInThreeCrossoverIncidenceCode.mem_reachableFrom_iff_eqvGen
    oneInThreeCrossoverIncidenceCode_wellFormed start target).2
  exact Relation.EqvGen.trans start (0 : Fin 72) target
    (crossoverRoot_to_all start).symm
    (crossoverRoot_to_all target)

/-- The explicit incidence rotation is connected, well formed, and
genus zero. -/
theorem oneInThreeCrossoverIncidenceCode_isPlane :
    oneInThreeCrossoverIncidenceCode.IsPlane := by
  obtain ⟨hvertices, hedges, hfaces⟩ :=
    oneInThreeCrossoverIncidenceCode_counts
  refine ⟨oneInThreeCrossoverIncidenceCode_wellFormed,
    by decide, oneInThreeCrossoverIncidenceCode_connected, ?_⟩
  change (oneInThreeCrossoverIncidenceCode.vertexCount : ℤ) +
    oneInThreeCrossoverIncidenceCode.faceCount -
    oneInThreeCrossoverIncidenceCode.edgeCount = 2
  rw [hvertices, hedges, hfaces]
  norm_num

def oneInThreeCrossoverFace : Fin 72 → Fin 72 :=
  oneInThreeCrossoverIncidenceCode.faceRotation

/-- The chosen outer face meets the four variable ports at darts
`1,19,37,55`, in that cyclic order, separated by four face steps. -/
theorem oneInThreeCrossover_outerPortOrder :
    (oneInThreeCrossoverFace^[4]) 1 = 19 ∧
    (oneInThreeCrossoverFace^[4]) 19 = 37 ∧
    (oneInThreeCrossoverFace^[4]) 37 = 55 ∧
    (oneInThreeCrossoverFace^[4]) 55 = 1 := by
  decide

end Undec.Core.Holant.Problem
