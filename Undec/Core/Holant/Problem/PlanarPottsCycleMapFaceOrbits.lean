module

public import Undec.Core.Holant.Problem.PlanarPottsCycleMapVertexOrbits

/-!
# Face orbits of a direct cycle map

The face successor preserves the dart side. On side zero it follows
`next`; on side one it follows `next⁻¹`. If `next` is one cycle,
these are exactly the two faces of the cycle embedding.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open Undec.Core.Holant.Source.Permutation
open Equiv.Perm

@[simp] theorem cycleMapCode_faceRotation_zero {n : ℕ}
    (next : Equiv.Perm (Fin n)) (edge : Fin n) :
    (cycleMapCode next).faceRotation
        (cycleMapDartEquiv n (edge, 0)) =
      cycleMapDartEquiv n (next edge, 0) := by
  simp [MapCode.faceRotation,
    cycleMapPairingTyped, cycleMapRotationTyped]
  rfl

@[simp] theorem cycleMapCode_faceRotation_one {n : ℕ}
    (next : Equiv.Perm (Fin n)) (edge : Fin n) :
    (cycleMapCode next).faceRotation
        (cycleMapDartEquiv n (edge, 1)) =
      cycleMapDartEquiv n (next.symm edge, 1) := by
  simp [MapCode.faceRotation,
    cycleMapPairingTyped, cycleMapRotationTyped]
  rfl

/-- The face permutation of the map made from a cycle permutation. -/
noncomputable def cycleMapFacePerm {n : ℕ}
    (next : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n * 2)) :=
  (cycleMapCode next).facePermutation (cycleMapCode_wellFormed next)

@[simp] private theorem cycleMapFacePerm_apply {n : ℕ}
    (next : Equiv.Perm (Fin n)) (dart : Fin (n * 2)) :
    cycleMapFacePerm next dart = (cycleMapCode next).faceRotation dart := rfl

private theorem cycleMapFacePow_zero {n : ℕ}
    (next : Equiv.Perm (Fin n)) (edge : Fin n) (power : ℕ) :
    ((cycleMapFacePerm next) ^ power)
        (cycleMapDartEquiv n (edge, 0)) =
      cycleMapDartEquiv n ((next ^ power) edge, 0) := by
  induction power with
  | zero => rfl
  | succ power ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih,
        pow_succ', Equiv.Perm.mul_apply]
      exact cycleMapCode_faceRotation_zero next _

private theorem cycleMapFacePow_one {n : ℕ}
    (next : Equiv.Perm (Fin n)) (edge : Fin n) (power : ℕ) :
    ((cycleMapFacePerm next) ^ power)
        (cycleMapDartEquiv n (edge, 1)) =
      cycleMapDartEquiv n ((next.symm ^ power) edge, 1) := by
  induction power with
  | zero => rfl
  | succ power ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih,
        pow_succ', Equiv.Perm.mul_apply]
      exact cycleMapCode_faceRotation_one next _

theorem cycleMapFace_sameCycle_zero {n : ℕ}
    (next : Equiv.Perm (Fin n)) (first second : Fin n)
    (hsame : next.SameCycle first second) :
    (cycleMapFacePerm next).SameCycle
        (cycleMapDartEquiv n (first, 0))
        (cycleMapDartEquiv n (second, 0)) := by
  obtain ⟨power, hpower⟩ := hsame.exists_nat_pow_eq
  refine ⟨(power : ℤ), ?_⟩
  rw [zpow_natCast, cycleMapFacePow_zero, hpower]

private theorem cycleMapFace_sameCycle_one {n : ℕ}
    (next : Equiv.Perm (Fin n)) (first second : Fin n)
    (hsame : next.SameCycle first second) :
    (cycleMapFacePerm next).SameCycle
        (cycleMapDartEquiv n (first, 1))
        (cycleMapDartEquiv n (second, 1)) := by
  obtain ⟨power, hpower⟩ := hsame.inv.exists_nat_pow_eq
  refine ⟨(power : ℤ), ?_⟩
  rw [zpow_natCast, cycleMapFacePow_one]
  have hpow : (next.symm ^ power) first = second := by
    simpa only [Equiv.Perm.inv_def] using hpower
  rw [hpow]

private theorem cycleMapFaceSide_invariant {n : ℕ}
    (next : Equiv.Perm (Fin n)) (dart : Fin (n * 2)) :
    ((cycleMapDartEquiv n).symm
      ((cycleMapCode next).faceRotation dart)).2 =
      ((cycleMapDartEquiv n).symm dart).2 := by
  obtain ⟨⟨edge, side⟩, rfl⟩ :=
    (cycleMapDartEquiv n).surjective dart
  fin_cases side <;> simp

/-- Under a transitive successor, the two face orbits are indexed
exactly by the two dart sides. -/
noncomputable def cycleMapFaceOrbitEquiv {n : ℕ}
    (next : Equiv.Perm (Fin n)) (base : Fin n)
    (htrans : ∀ edge : Fin n, next.SameCycle base edge) :
    OrbitQuotient (cycleMapFacePerm next) ≃ Fin 2 where
  toFun := Quotient.lift
    (fun dart => ((cycleMapDartEquiv n).symm dart).2)
    (by
      intro first second hsame
      exact colouring_eq_of_sameCycle
        (cycleMapFacePerm next)
        (fun dart => ((cycleMapDartEquiv n).symm dart).2)
        (by intro dart; exact cycleMapFaceSide_invariant next dart)
        hsame)
  invFun := fun side => ⟦cycleMapDartEquiv n (base, side)⟧
  left_inv := by
    intro orbit
    refine Quotient.inductionOn orbit ?_
    intro dart
    obtain ⟨⟨edge, side⟩, rfl⟩ :=
      (cycleMapDartEquiv n).surjective dart
    fin_cases side
    · change (⟦cycleMapDartEquiv n
          (base, ((cycleMapDartEquiv n).symm
            (cycleMapDartEquiv n (edge, 0))).2)⟧ :
          OrbitQuotient (cycleMapFacePerm next)) =
          ⟦cycleMapDartEquiv n (edge, 0)⟧
      simp only [Equiv.symm_apply_apply]
      apply Quotient.sound
      exact cycleMapFace_sameCycle_zero next base edge (htrans edge)
    · change (⟦cycleMapDartEquiv n
          (base, ((cycleMapDartEquiv n).symm
            (cycleMapDartEquiv n (edge, 1))).2)⟧ :
          OrbitQuotient (cycleMapFacePerm next)) =
          ⟦cycleMapDartEquiv n (edge, 1)⟧
      simp only [Equiv.symm_apply_apply]
      apply Quotient.sound
      exact cycleMapFace_sameCycle_one next base edge (htrans edge)
  right_inv := by
    intro side
    change ((cycleMapDartEquiv n).symm
      (cycleMapDartEquiv n (base, side))).2 = side
    simp

/-- A one-cycle successor gives exactly two faces. -/
theorem cycleMapCode_faceCount_two {n : ℕ}
    (next : Equiv.Perm (Fin n)) (base : Fin n)
    (htrans : ∀ edge : Fin n, next.SameCycle base edge) :
    (cycleMapCode next).faceCount = 2 := by
  classical
  rw [(cycleMapCode next).faceCount_eq_orbitCount
      (cycleMapCode_wellFormed next),
    ← card_orbitQuotient, Nat.card_eq_fintype_card]
  change Fintype.card (OrbitQuotient (cycleMapFacePerm next)) = 2
  simpa using Fintype.card_congr
    (cycleMapFaceOrbitEquiv next base htrans)

end Undec.Core.Holant.Problem
