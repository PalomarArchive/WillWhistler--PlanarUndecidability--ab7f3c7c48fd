module

public import Undec.Core.Holant.Source.MapPermutations
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Numbered plane-map code of a single abstract cycle

For a permutation `next` on `Fin n`, edge `e` runs from vertex `e`
to vertex `next e`. Its two darts are numbered by `finProdFinEquiv`
from `(e,0)` and `(e,1)`. Pairing flips the second coordinate;
rotation pairs the outgoing dart at a vertex with the incoming dart
from its predecessor.

The construction is a finite numeric table, suitable for the radial
blue tile once its slot index equivalence is supplied. This file
first checks the exact table equations and well-formedness; orbit
counts and planarity are separate theorems.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source

def cycleMapDartEquiv (n : ℕ) :
    Fin n × Fin 2 ≃ Fin (n * 2) := finProdFinEquiv

def cycleMapRotationTyped {n : ℕ} (next : Equiv.Perm (Fin n)) :
    Fin n × Fin 2 → Fin n × Fin 2
  | (edge, side) =>
      if side.val = 0 then (next.symm edge, 1) else (next edge, 0)

def cycleMapPairingTyped {n : ℕ} :
    Fin n × Fin 2 → Fin n × Fin 2
  | (edge, side) => (edge, if side.val = 0 then 1 else 0)

/-- The direct two-dart-per-edge numbered map code. -/
def cycleMapCode {n : ℕ} (next : Equiv.Perm (Fin n)) : MapCode where
  dartCount := n * 2
  rotation := fun dart =>
    cycleMapDartEquiv n
      (cycleMapRotationTyped next ((cycleMapDartEquiv n).symm dart))
  pairing := fun dart =>
    cycleMapDartEquiv n
      (cycleMapPairingTyped ((cycleMapDartEquiv n).symm dart))

@[simp] theorem cycleMapCode_rotation_encode {n : ℕ}
    (next : Equiv.Perm (Fin n)) (edge : Fin n) (side : Fin 2) :
    (cycleMapCode next).rotation (cycleMapDartEquiv n (edge, side)) =
      cycleMapDartEquiv n (cycleMapRotationTyped next (edge, side)) := by
  simp [cycleMapCode]

@[simp] theorem cycleMapCode_pairing_encode {n : ℕ}
    (next : Equiv.Perm (Fin n)) (edge : Fin n) (side : Fin 2) :
    (cycleMapCode next).pairing (cycleMapDartEquiv n (edge, side)) =
      cycleMapDartEquiv n (cycleMapPairingTyped (edge, side)) := by
  simp [cycleMapCode]

theorem cycleMapRotationTyped_involutive {n : ℕ}
    (next : Equiv.Perm (Fin n)) :
    Function.Involutive (cycleMapRotationTyped next) := by
  rintro ⟨edge, side⟩
  fin_cases side <;>
    simp [cycleMapRotationTyped]

theorem cycleMapPairingTyped_involutive {n : ℕ} :
    Function.Involutive
      (cycleMapPairingTyped : Fin n × Fin 2 → Fin n × Fin 2) := by
  rintro ⟨edge, side⟩
  fin_cases side <;>
    simp [cycleMapPairingTyped]

theorem cycleMapPairingTyped_fixedPointFree {n : ℕ}
    (point : Fin n × Fin 2) :
    cycleMapPairingTyped point ≠ point := by
  rcases point with ⟨edge, side⟩
  fin_cases side <;>
    simp [cycleMapPairingTyped]

/-- The direct cycle code has a permutation rotation and a
fixed-point-free involutive pairing for every `next`. -/
theorem cycleMapCode_wellFormed {n : ℕ}
    (next : Equiv.Perm (Fin n)) :
    (cycleMapCode next).WellFormed := by
  constructor
  · have hrot : Function.Involutive (cycleMapCode next).rotation := by
      intro dart
      obtain ⟨⟨edge, side⟩, rfl⟩ :=
        (cycleMapDartEquiv n).surjective dart
      rw [cycleMapCode_rotation_encode,
        cycleMapCode_rotation_encode]
      exact congrArg (cycleMapDartEquiv n)
        (cycleMapRotationTyped_involutive next (edge, side))
    exact hrot.bijective
  constructor
  · intro dart
    obtain ⟨⟨edge, side⟩, rfl⟩ :=
      (cycleMapDartEquiv n).surjective dart
    rw [cycleMapCode_pairing_encode,
      cycleMapCode_pairing_encode]
    exact congrArg (cycleMapDartEquiv n)
      (cycleMapPairingTyped_involutive (edge, side))
  · intro dart hfixed
    obtain ⟨⟨edge, side⟩, rfl⟩ :=
      (cycleMapDartEquiv n).surjective dart
    change (cycleMapCode next).pairing
      (cycleMapDartEquiv n (edge, side)) =
      cycleMapDartEquiv n (edge, side) at hfixed
    rw [cycleMapCode_pairing_encode] at hfixed
    have h := (cycleMapDartEquiv n).injective hfixed
    exact cycleMapPairingTyped_fixedPointFree (edge, side) h

end Undec.Core.Holant.Problem
