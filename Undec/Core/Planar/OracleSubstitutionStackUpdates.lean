module

public import Undec.Core.Planar.OracleSubstitutionCore

/-!
# Stack-bank updates

Updating one caller, callee, or temporary stack commutes with the typed-bank
representation. The statements come from the source oracle compiler; the proofs
use explicit dependent function updates for the pinned Mathlib version.

Licensed under the Apache License, Version 2.0.
See `LICENSE`.
-/

@[expose] public section

namespace Undec.Core.Planar.OracleSubstitution

open Turing

theorem store_update_left (a b : FinTM2) (A B T) (k : a.K) (xs : List (a.Γ k)) :
    Function.update (store a b A B T) (.inl k) xs =
      store a b (Function.update A k xs) B T := by
  funext j
  cases j with
  | inl j =>
    by_cases h : j = k
    · subst j
      simp [store, Function.update]
    · simp [store, Function.update, h]
  | inr j =>
    cases j <;> simp [store, Function.update]

theorem store_update_right (a b : FinTM2) (A B T) (k : b.K) (xs : List (b.Γ k)) :
    Function.update (store a b A B T) (.inr (.inl k)) xs =
      store a b A (Function.update B k xs) T := by
  funext j
  cases j with
  | inl j =>
    simp [store, Function.update]
  | inr j =>
    cases j with
    | inl j =>
      by_cases h : j = k
      · subst j
        simp [store, Function.update]
      · simp [store, Function.update, h]
    | inr u =>
      simp [store, Function.update]

theorem store_update_temp (a b : FinTM2) (A B T) (xs : List Bool) :
    Function.update (store a b A B T) temp xs = store a b A B xs := by
  funext j
  cases j with
  | inl j =>
    simp [store, temp, Function.update]
  | inr j =>
    cases j with
    | inl j =>
      simp [store, temp, Function.update]
    | inr u =>
      cases u
      simp [store, temp, Function.update]

@[simp] theorem store_empty (a b : FinTM2) :
    store a b (fun _ => []) (fun _ => []) [] = (fun _ => []) := by
  funext j
  cases j with
  | inl _ => rfl
  | inr j => cases j <;> rfl

end Undec.Core.Planar.OracleSubstitution
