module

public import Undec.Core.Holant.Diagram.OrderedGadget
public import Undec.Core.Holant.Source.BoundaryRotation

/-!
# Cyclic rotation of typed external ports

Rotation changes the chosen first port of an ordered boundary by one step.
The tensor inputs rotate, while the canonical boundary-closed map is exactly
unchanged. In particular, this operation preserves componentwise
outer-planarity and the structural table size.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.OrderedGadget

universe u

variable {R : Type u} {domainCardinality : ℕ}

/-- Move the distinguished first external port one place around the cyclic
boundary. -/
def rotateExternal {n : ℕ}
    (gadget : OrderedGadget R domainCardinality n) :
    OrderedGadget R domainCardinality n :=
  gadget.relabel (finRotate n)

/-- The typed operation is the same numeric cyclic shift used by the source
planarity theorem. -/
theorem rotateExternal_shape {n : ℕ}
    (gadget : OrderedGadget R domainCardinality n) :
    gadget.rotateExternal.shape = gadget.shape.rotateBoundary := by
  rcases gadget with ⟨shape, hcount, hwell, signature⟩
  cases hcount
  rfl

/-- Rotation acts contravariantly on ordered tensor inputs. -/
theorem evaluate_rotateExternal [CommSemiring R] {n : ℕ}
    (gadget : OrderedGadget R domainCardinality n)
    (assignment : Fin n → Domain domainCardinality) :
    gadget.rotateExternal.evaluate assignment =
      gadget.evaluate (assignment ∘ finRotate n) :=
  gadget.evaluate_relabel (finRotate n) assignment

@[simp]
theorem itemCount_rotateExternal {n : ℕ}
    (gadget : OrderedGadget R domainCardinality n) :
    gadget.rotateExternal.itemCount = gadget.itemCount :=
  gadget.itemCount_relabel (finRotate n)

/-- Cyclically rotating the external boundary preserves componentwise
outer-planarity. -/
theorem rotateExternal_isComponentwiseOuterPlane {n : ℕ}
    (gadget : OrderedGadget R domainCardinality n)
    (hplanar : gadget.IsComponentwiseOuterPlane) :
    gadget.rotateExternal.IsComponentwiseOuterPlane := by
  unfold IsComponentwiseOuterPlane at hplanar ⊢
  rcases gadget with ⟨shape, hcount, hwell, signature⟩
  cases hcount
  exact Source.rotateBoundary_isPlanar
    shape hwell hplanar

/-- Repeat the one-step external boundary rotation. -/
def rotateExternalN {n : ℕ}
    (steps : ℕ) (gadget : OrderedGadget R domainCardinality n) :
    OrderedGadget R domainCardinality n :=
  match steps with
  | 0 => gadget
  | steps + 1 => rotateExternalN steps gadget.rotateExternal

/-- The corresponding repeated action on ordered boundary assignments. -/
def rotateAssignmentN {n : ℕ}
    (steps : ℕ) (assignment : Fin n → Domain domainCardinality) :
    Fin n → Domain domainCardinality :=
  match steps with
  | 0 => assignment
  | steps + 1 => rotateAssignmentN steps assignment ∘ finRotate n

@[simp]
theorem rotateExternalN_zero {n : ℕ}
    (gadget : OrderedGadget R domainCardinality n) :
    rotateExternalN 0 gadget = gadget := rfl

@[simp]
theorem rotateExternalN_succ {n steps : ℕ}
    (gadget : OrderedGadget R domainCardinality n) :
    rotateExternalN (steps + 1) gadget =
      rotateExternalN steps gadget.rotateExternal := rfl

@[simp]
theorem rotateAssignmentN_zero {n : ℕ}
    (assignment : Fin n → Domain domainCardinality) :
    rotateAssignmentN 0 assignment = assignment := rfl

@[simp]
theorem rotateAssignmentN_succ {n steps : ℕ}
    (assignment : Fin n → Domain domainCardinality) :
    rotateAssignmentN (steps + 1) assignment =
      rotateAssignmentN steps assignment ∘ finRotate n := rfl

/-- Iterated assignment rotation is composition with the corresponding
power of the finite cyclic permutation. -/
theorem rotateAssignmentN_eq_iterate {n : ℕ}
    (steps : ℕ)
    (assignment : Fin n → Domain domainCardinality) :
    rotateAssignmentN steps assignment =
      assignment ∘ (finRotate n)^[steps] := by
  induction steps with
  | zero => rfl
  | succ steps induction =>
      rw [rotateAssignmentN_succ, induction,
        Function.iterate_succ, Function.comp_assoc]

/-- A bounded number of steps is the finite cyclic shift by that amount. -/
theorem rotateAssignmentN_eq_finCycle {n : ℕ}
    (steps : Fin n)
    (assignment : Fin n → Domain domainCardinality) :
    rotateAssignmentN steps.val assignment =
      assignment ∘ finCycle steps := by
  rw [rotateAssignmentN_eq_iterate,
    finCycle_eq_finRotate_iterate]

/-- On each nonempty finite boundary, repeated rotation adds the step
count modulo the boundary size. -/
theorem rotateAssignmentN_apply {n : ℕ} [NeZero n]
    (steps : ℕ)
    (assignment : Fin n → Domain domainCardinality)
    (index : Fin n) :
    rotateAssignmentN steps assignment index =
      assignment (index + Fin.ofNat n steps) := by
  induction steps generalizing index with
  | zero => simp
  | succ steps induction =>
      rw [rotateAssignmentN_succ]
      change rotateAssignmentN steps assignment
        ((finRotate n) index) = _
      rw [induction, finRotate_apply]
      have hsucc : Fin.ofNat n (steps + 1) =
          Fin.ofNat n steps + 1 := by
        apply Fin.ext
        simp [Fin.coe_ofNat_eq_mod, Fin.val_add,
          Nat.add_mod]
      rw [hsucc]
      ac_rfl

/-- Repeated boundary rotation has the corresponding exact tensor input
permutation. -/
theorem evaluate_rotateExternalN [CommSemiring R] {n : ℕ}
    (steps : ℕ)
    (gadget : OrderedGadget R domainCardinality n)
    (assignment : Fin n → Domain domainCardinality) :
    (rotateExternalN steps gadget).evaluate assignment =
      gadget.evaluate (rotateAssignmentN steps assignment) := by
  induction steps generalizing gadget with
  | zero => rfl
  | succ steps induction =>
      rw [rotateExternalN_succ,
        induction gadget.rotateExternal,
        evaluate_rotateExternal, rotateAssignmentN_succ]

/-- Repeated external rotation leaves the structural table size unchanged. -/
theorem itemCount_rotateExternalN {n : ℕ}
    (steps : ℕ) (gadget : OrderedGadget R domainCardinality n) :
    (rotateExternalN steps gadget).itemCount = gadget.itemCount := by
  induction steps generalizing gadget with
  | zero => rfl
  | succ steps induction =>
      rw [rotateExternalN_succ,
        induction gadget.rotateExternal,
        itemCount_rotateExternal]

/-- Every number of cyclic boundary rotations preserves componentwise
outer-planarity. -/
theorem rotateExternalN_isComponentwiseOuterPlane {n : ℕ}
    (steps : ℕ) (gadget : OrderedGadget R domainCardinality n)
    (hplanar : gadget.IsComponentwiseOuterPlane) :
    (rotateExternalN steps gadget).IsComponentwiseOuterPlane := by
  induction steps generalizing gadget with
  | zero => exact hplanar
  | succ steps induction =>
      exact induction gadget.rotateExternal
        (gadget.rotateExternal_isComponentwiseOuterPlane hplanar)

end Undec.Core.Holant.Diagram.OrderedGadget
