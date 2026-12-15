module

public import Undec.Core.Holant.Problem.PlanarThreeColouringHuntWeakCrossoverCode
public import Undec.Core.Holant.Source.PermutationInvariantColouring

/-!
# Audit bridge for the printed Hunt graph

The edge table, dart endpoint labels, and rotation cycles all describe
one and the same 17-vertex graph. These checks prevent the finite
colour calculation from silently using a different graph than the
64-dart plane map.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open Undec.Core.Holant.Source.Permutation

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

/-- The dart at the source of a listed edge of the weak crossover. -/
def huntOutDart (edge : Fin 32) : Fin 64 :=
  ⟨2 * edge.val, by omega⟩

/-- The dart at the target of a listed edge of the weak crossover. -/
def huntInDart (edge : Fin 32) : Fin 64 :=
  ⟨2 * edge.val + 1, by omega⟩

/-- The two darts of each literal edge have its listed endpoints. -/
theorem huntWeakCrossoverEdge_endpoints (edge : Fin 32) :
    huntWeakCrossoverDartVertex (huntOutDart edge) =
      (huntWeakCrossoverEdge edge).1 ∧
    huntWeakCrossoverDartVertex (huntInDart edge) =
      (huntWeakCrossoverEdge edge).2 := by
  fin_cases edge <;> constructor <;> rfl

/-- The pairing table interchanges exactly the darts of each listed edge. -/
theorem huntWeakCrossoverEdge_pairing (edge : Fin 32) :
    huntWeakCrossoverCode.pairing (huntOutDart edge) =
      huntInDart edge := by
  fin_cases edge <;> rfl

/-- A rotation step never changes the printed vertex label. -/
theorem huntWeakCrossoverDartVertex_rotation (dart : Fin 64) :
    huntWeakCrossoverDartVertex (huntWeakCrossoverCode.rotation dart) =
      huntWeakCrossoverDartVertex dart := by
  fin_cases dart <;> rfl

/-- A representative dart of each vertex of the weak crossover. -/
def huntWeakVertexRepresentative : Fin 17 → Fin 64 := ![
  0,6,12,22,1,3,5,9,35,25,41,13,55,15,17,19,11]

/-- Rotation steps from each vertex representative to its darts. -/
def huntWeakDartDistance : Fin 64 → ℕ := ![
  0,0,1,0,2,0,0,1,2,0,1,0,0,0,4,0,
  3,0,2,0,1,1,0,2,1,0,2,1,2,5,4,1,
  1,4,2,0,3,1,3,1,1,0,2,3,3,2,2,2,
  3,1,4,2,1,2,2,0,1,3,3,2,1,2,1,4]

/-- Every dart is reached from the chosen representative of its printed
vertex by its certified short rotation path. -/
theorem huntWeakCrossoverDart_rotationWitness (dart : Fin 64) :
    (huntWeakCrossoverCode.rotation^[huntWeakDartDistance dart])
      (huntWeakVertexRepresentative (huntWeakCrossoverDartVertex dart)) = dart := by
  fin_cases dart <;> rfl

/-- Vertex labels are exactly the physical rotation orbits. -/
theorem huntWeakCrossover_sameVertex_iff (first second : Fin 64) :
    (huntWeakCrossoverCode.rotationPermutation
      huntWeakCrossoverCode_isPlane.1).SameCycle first second ↔
      huntWeakCrossoverDartVertex first = huntWeakCrossoverDartVertex second := by
  let permutation := huntWeakCrossoverCode.rotationPermutation
    huntWeakCrossoverCode_isPlane.1
  have hlabel : ∀ dart : Fin 64,
      huntWeakCrossoverDartVertex (permutation dart) =
        huntWeakCrossoverDartVertex dart :=
    huntWeakCrossoverDartVertex_rotation
  have hrep (dart : Fin 64) :
      permutation.SameCycle
        (huntWeakVertexRepresentative (huntWeakCrossoverDartVertex dart)) dart := by
    refine ⟨(huntWeakDartDistance dart : ℤ), ?_⟩
    rw [zpow_natCast]
    change (huntWeakCrossoverCode.rotation^[huntWeakDartDistance dart])
      (huntWeakVertexRepresentative (huntWeakCrossoverDartVertex dart)) = dart
    exact huntWeakCrossoverDart_rotationWitness dart
  constructor
  · intro hsame
    exact colouring_eq_of_sameCycle permutation
      huntWeakCrossoverDartVertex hlabel hsame
  · intro heq
    have hsecond : permutation.SameCycle
        (huntWeakVertexRepresentative (huntWeakCrossoverDartVertex first))
          second := by
      rw [heq]
      exact hrep second
    exact (hrep first).symm.trans hsecond

end Undec.Core.Holant.Problem
