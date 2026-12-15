module

public import Undec.Core.Holant.Source.DartExpansionSystem

/-!
# Components of the trivalent dart expansion

The expanded flags have the same generated components as the source
rotation/pairing system. Every flag lies in the component of its tail
flag, and each source generator step has a short expanded path.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.DartExpansion

open Undec.Core.Holant.Source

def originalSystem {n : ℕ}
    (rotation pairing : Equiv.Perm (Fin n)) :
    PermutationSystem (Fin n) where
  left := rotation
  right := pairing

def sourceDart {n : ℕ} : Flag n → Fin n
  | .inl dart => dart
  | .inr (.inl dart) => dart
  | .inr (.inr dart) => dart

private theorem expanded_tail_interaction
    {n : ℕ} (rotation pairing : Equiv.Perm (Fin n))
    (hinvolutive : Function.Involutive pairing)
    (dart : Fin n) :
    (system rotation pairing hinvolutive).Connected
      (tail dart) (interaction dart) := by
  apply Relation.EqvGen.rel
  exact Or.inl rfl

private theorem expanded_tail_head
    {n : ℕ} (rotation pairing : Equiv.Perm (Fin n))
    (hinvolutive : Function.Involutive pairing)
    (dart : Fin n) :
    (system rotation pairing hinvolutive).Connected
      (tail dart) (head dart) := by
  apply Relation.EqvGen.rel
  exact Or.inr rfl

private theorem expanded_tail_rotation
    {n : ℕ} (rotation pairing : Equiv.Perm (Fin n))
    (hinvolutive : Function.Involutive pairing)
    (dart : Fin n) :
    (system rotation pairing hinvolutive).Connected
      (tail dart) (tail (rotation dart)) := by
  apply Relation.EqvGen.trans _ (head dart) _
  · exact expanded_tail_head rotation pairing hinvolutive dart
  · apply Relation.EqvGen.rel
    exact Or.inl rfl

private theorem expanded_tail_pairing
    {n : ℕ} (rotation pairing : Equiv.Perm (Fin n))
    (hinvolutive : Function.Involutive pairing)
    (dart : Fin n) :
    (system rotation pairing hinvolutive).Connected
      (tail dart) (tail (pairing dart)) := by
  apply Relation.EqvGen.trans _ (interaction dart) _
  · exact expanded_tail_interaction rotation pairing hinvolutive dart
  apply Relation.EqvGen.trans _ (interaction (pairing dart)) _
  · apply Relation.EqvGen.rel
    exact Or.inr rfl
  · apply Relation.EqvGen.symm
    exact expanded_tail_interaction rotation pairing
      hinvolutive (pairing dart)

theorem originalConnected_to_expanded
    {n : ℕ} (rotation pairing : Equiv.Perm (Fin n))
    (hinvolutive : Function.Involutive pairing)
    {first second : Fin n}
    (hconnected : (originalSystem rotation pairing).Connected
      first second) :
    (system rotation pairing hinvolutive).Connected
      (tail first) (tail second) := by
  induction hconnected with
  | rel first second hstep =>
      rcases hstep with hrotation | hpairing
      · subst second
        exact expanded_tail_rotation rotation pairing hinvolutive first
      · subst second
        exact expanded_tail_pairing rotation pairing hinvolutive first
  | refl point => exact Relation.EqvGen.refl _
  | symm first second _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans first middle second _ _ ihfirst ihsecond =>
      exact Relation.EqvGen.trans _ _ _ ihfirst ihsecond

private theorem expandedStep_sourceConnected
    {n : ℕ} (rotation pairing : Equiv.Perm (Fin n))
    (hinvolutive : Function.Involutive pairing)
    {first second : Flag n}
    (hstep : (system rotation pairing hinvolutive).Step
      first second) :
    (originalSystem rotation pairing).Connected
      (sourceDart first) (sourceDart second) := by
  rcases hstep with hrotation | hpairing
  · cases first with
    | inl dart =>
        subst second
        exact Relation.EqvGen.refl _
    | inr slot =>
        cases slot with
        | inl dart =>
            subst second
            apply Relation.EqvGen.symm
            apply Relation.EqvGen.rel
            exact Or.inl (rotation.apply_symm_apply dart)
        | inr dart =>
            subst second
            apply Relation.EqvGen.rel
            exact Or.inl rfl
  · cases first with
    | inl dart =>
        subst second
        exact Relation.EqvGen.refl _
    | inr slot =>
        cases slot with
        | inl dart =>
            subst second
            apply Relation.EqvGen.rel
            exact Or.inr rfl
        | inr dart =>
            subst second
            exact Relation.EqvGen.refl _

theorem expandedConnected_to_original
    {n : ℕ} (rotation pairing : Equiv.Perm (Fin n))
    (hinvolutive : Function.Involutive pairing)
    {first second : Flag n}
    (hconnected : (system rotation pairing hinvolutive).Connected
      first second) :
    (originalSystem rotation pairing).Connected
      (sourceDart first) (sourceDart second) := by
  induction hconnected with
  | rel first second hstep =>
      exact expandedStep_sourceConnected rotation pairing
        hinvolutive hstep
  | refl point => exact Relation.EqvGen.refl _
  | symm first second _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans first middle second _ _ ihfirst ihsecond =>
      exact Relation.EqvGen.trans _ _ _ ihfirst ihsecond

theorem expanded_connected_tail_iff
    {n : ℕ} (rotation pairing : Equiv.Perm (Fin n))
    (hinvolutive : Function.Involutive pairing)
    (first second : Fin n) :
    (system rotation pairing hinvolutive).Connected
      (tail first) (tail second) ↔
    (originalSystem rotation pairing).Connected first second := by
  constructor
  · exact expandedConnected_to_original rotation pairing hinvolutive
  · exact originalConnected_to_expanded rotation pairing hinvolutive

theorem expanded_flag_connected_tail
    {n : ℕ} (rotation pairing : Equiv.Perm (Fin n))
    (hinvolutive : Function.Involutive pairing)
    (flag : Flag n) :
    (system rotation pairing hinvolutive).Connected
      flag (tail (sourceDart flag)) := by
  rcases flag with dart | dart | dart
  · exact Relation.EqvGen.refl _
  · exact Relation.EqvGen.symm _ _
      (expanded_tail_interaction rotation pairing hinvolutive dart)
  · exact Relation.EqvGen.symm _ _
      (expanded_tail_head rotation pairing hinvolutive dart)

/-- Projection to the source dart and inclusion of tail flags induce
inverse maps on generated component quotients. -/
noncomputable def componentQuotientEquiv
    {n : ℕ} (rotation pairing : Equiv.Perm (Fin n))
    (hinvolutive : Function.Involutive pairing) :
    (system rotation pairing hinvolutive).ComponentQuotient ≃
      (originalSystem rotation pairing).ComponentQuotient where
  toFun := Quotient.lift
    (fun flag => ⟦sourceDart flag⟧)
    (by
      intro first second hconnected
      exact Quotient.sound
        (expandedConnected_to_original rotation pairing
          hinvolutive hconnected))
  invFun := Quotient.lift
    (fun dart => ⟦tail dart⟧)
    (by
      intro first second hconnected
      exact Quotient.sound
        (originalConnected_to_expanded rotation pairing
          hinvolutive hconnected))
  left_inv := by
    intro quotient
    refine Quotient.inductionOn quotient ?_
    intro flag
    apply Quotient.sound
    exact Relation.EqvGen.symm _ _
      (expanded_flag_connected_tail rotation pairing
        hinvolutive flag)
  right_inv := by
    intro quotient
    refine Quotient.inductionOn quotient ?_
    intro dart
    rfl

theorem componentCount_eq
    {n : ℕ} (rotation pairing : Equiv.Perm (Fin n))
    (hinvolutive : Function.Involutive pairing) :
    (system rotation pairing hinvolutive).componentCount =
      (originalSystem rotation pairing).componentCount := by
  unfold PermutationSystem.componentCount
  exact Nat.card_congr
    (componentQuotientEquiv rotation pairing hinvolutive)

end Undec.Core.Holant.Source.DartExpansion
