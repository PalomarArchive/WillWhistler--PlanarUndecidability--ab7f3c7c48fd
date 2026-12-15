module

public import Undec.Core.Holant.Problem.PlanarPottsCycleMapCode
public import Undec.Core.Holant.Source.PermutationInvariantColouring

/-!
# Vertex orbits of the direct cycle map

The dart `(e,0)` is at vertex `e`; dart `(e,1)` is at vertex
`next e`. Each vertex therefore has exactly two incident darts,
and the rotation swaps them. The quotient of rotation orbits is
equivalent to `Fin n`.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open Undec.Core.Holant.Source.Permutation

def cycleMapVertexLabel {n : ℕ} (next : Equiv.Perm (Fin n))
    (dart : Fin (n * 2)) : Fin n :=
  let (edge, side) := (cycleMapDartEquiv n).symm dart
  if side.val = 0 then edge else next edge

@[simp] theorem cycleMapVertexLabel_encode_zero {n : ℕ}
    (next : Equiv.Perm (Fin n)) (edge : Fin n) :
    cycleMapVertexLabel next (cycleMapDartEquiv n (edge, 0)) = edge := by
  simp [cycleMapVertexLabel]

@[simp] theorem cycleMapVertexLabel_encode_one {n : ℕ}
    (next : Equiv.Perm (Fin n)) (edge : Fin n) :
    cycleMapVertexLabel next (cycleMapDartEquiv n (edge, 1)) = next edge := by
  simp [cycleMapVertexLabel]

theorem cycleMapVertexLabel_rotation {n : ℕ}
    (next : Equiv.Perm (Fin n)) (dart : Fin (n * 2)) :
    cycleMapVertexLabel next ((cycleMapCode next).rotation dart) =
      cycleMapVertexLabel next dart := by
  obtain ⟨⟨edge, side⟩, rfl⟩ :=
    (cycleMapDartEquiv n).surjective dart
  fin_cases side <;>
    simp [cycleMapRotationTyped]

/-- Rotation orbits are indexed by their unique graph vertex. -/
noncomputable def cycleMapRotationOrbitEquiv {n : ℕ}
    (next : Equiv.Perm (Fin n)) :
    OrbitQuotient
      ((cycleMapCode next).rotationPermutation
        (cycleMapCode_wellFormed next)) ≃ Fin n where
  toFun := Quotient.lift (cycleMapVertexLabel next)
    (by
      intro first second hsame
      exact colouring_eq_of_sameCycle
        ((cycleMapCode next).rotationPermutation
          (cycleMapCode_wellFormed next))
        (cycleMapVertexLabel next)
        (by intro dart; exact cycleMapVertexLabel_rotation next dart)
        hsame)
  invFun := fun vertex => ⟦cycleMapDartEquiv n (vertex, 0)⟧
  left_inv := by
    intro orbit
    refine Quotient.inductionOn orbit ?_
    intro dart
    obtain ⟨⟨edge, side⟩, rfl⟩ :=
      (cycleMapDartEquiv n).surjective dart
    fin_cases side
    · change (⟦cycleMapDartEquiv n
          (cycleMapVertexLabel next
            (cycleMapDartEquiv n (edge, 0)), 0)⟧ :
          OrbitQuotient ((cycleMapCode next).rotationPermutation
            (cycleMapCode_wellFormed next))) =
        ⟦cycleMapDartEquiv n (edge, 0)⟧
      rw [cycleMapVertexLabel_encode_zero]
      rfl
    · apply Quotient.sound
      refine ⟨1, ?_⟩
      change (cycleMapCode next).rotation
          (cycleMapDartEquiv n
            (cycleMapVertexLabel next
              (cycleMapDartEquiv n (edge, 1)), 0)) =
        cycleMapDartEquiv n (edge, 1)
      simp [cycleMapRotationTyped]
      rfl
  right_inv := by
    intro vertex
    change cycleMapVertexLabel next
      (cycleMapDartEquiv n (vertex, 0)) = vertex
    exact cycleMapVertexLabel_encode_zero next vertex

/-- There is one two-dart rotation orbit per vertex. -/
theorem cycleMapCode_vertexCount {n : ℕ}
    (next : Equiv.Perm (Fin n)) :
    (cycleMapCode next).vertexCount = n := by
  classical
  rw [(cycleMapCode next).vertexCount_eq_orbitCount
      (cycleMapCode_wellFormed next),
    ← card_orbitQuotient, Nat.card_eq_fintype_card]
  simpa using Fintype.card_congr (cycleMapRotationOrbitEquiv next)

end Undec.Core.Holant.Problem
