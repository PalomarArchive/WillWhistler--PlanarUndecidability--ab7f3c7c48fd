module

public import Undec.Medial.LoopReading
public import Undec.Network.StandardSwitch

/-! The pairing of a letter with its dual and its inverse-wire loop tensor. -/

@[expose] public section

namespace Undec.FirstFamily

open scoped BigOperators

variable {q : ℕ}

/-- Each letter is paired with exactly its dual. -/
def wireEntry (K : Type) [Zero K] [One K] (dual : Fin q → Fin q) (x y : Fin q) : K :=
  if y = dual x then 1 else 0

/-- The structural tensor of the first family. -/
def pairing (K : Type) [Zero K] [One K] (dual : Fin q → Fin q) : Signature K q :=
  ⟨2, fun a => wireEntry K dual (a 0) (a 1)⟩

/-- The loop payload of the pairing, which equals its own inverse matrix. -/
def payload (K : Type) [Semiring K] (dual : Fin q → Fin q) : Signature K q :=
  Medial.loopTensor (wireEntry K dual)

@[simp] theorem pairing_arity (K : Type) [Zero K] [One K] (dual : Fin q → Fin q) :
    (pairing K dual).arity = 2 := rfl

@[simp] theorem payload_arity (K : Type) [Semiring K] (dual : Fin q → Fin q) :
    (payload K dual).arity = 4 := rfl

theorem payload_table (K : Type) [Semiring K] (dual : Fin q → Fin q) (a : Fin 4 → Fin q) :
    (payload K dual).table a = wireEntry K dual (a 0) (a 1) * wireEntry K dual (a 2) (a 3) +
      wireEntry K dual (a 0) (a 3) * wireEntry K dual (a 1) (a 2) := rfl

/-- The pairing matrix is its own inverse for an involutive duality. -/
theorem wireEntry_inverse (K : Type) [Semiring K] (dual : Fin q → Fin q)
    (involutive : Function.Involutive dual) (x y : Fin q) :
    (∑ z, wireEntry K dual x z * wireEntry K dual z y) = if x = y then 1 else 0 := by
  rw [Finset.sum_eq_single (dual x)]
  · simp [wireEntry, involutive x, eq_comm]
  · intro z _ hz
    simp [wireEntry, hz]
  · simp

/-- Applying the duality to the second port turns the paired wire into equality. -/
theorem wireEntry_flip_second (K : Type) [Zero K] [One K] (dual : Fin q → Fin q)
    (involutive : Function.Involutive dual) (x y : Fin q) :
    wireEntry K dual x (dual y) = if x = y then 1 else 0 := by
  simp [wireEntry, involutive.injective.eq_iff, eq_comm]

/-- Flipping the odd ports converts the paired payload to the equality loop payload. -/
theorem payload_flip_odd (K : Type) [Semiring K] (dual : Fin q → Fin q)
    (involutive : Function.Involutive dual) (a : Fin 4 → Fin q) :
    (payload K dual).table ![a 0, dual (a 1), a 2, dual (a 3)] =
      (Medial.loopTensor (K := K) (fun i j => if i = j then 1 else 0)).table a := by
  change wireEntry K dual (a 0) (dual (a 1)) * wireEntry K dual (a 2) (dual (a 3)) +
    wireEntry K dual (a 0) (dual (a 3)) * wireEntry K dual (dual (a 1)) (a 2) = _
  simp [Medial.loopTensor, wireEntry, involutive.injective.eq_iff, involutive (a 1), eq_comm]

theorem payload_entry_two (K : Type) [Semiring K] (dual : Fin q → Fin q)
    (involutive : Function.Involutive dual) (x : Fin q) :
    (payload K dual).table ![x, dual x, x, dual x] = 2 := by
  change wireEntry K dual x (dual x) * wireEntry K dual x (dual x) +
    wireEntry K dual x (dual x) * wireEntry K dual (dual x) x = 2
  simp [wireEntry, involutive x, one_add_one_eq_two]

variable {Γ : Type} (degree : Fin q → Γ) (dual : Fin q → Fin q)

theorem pairing_on_standard (a : Fin 2 → Fin q) :
    (pairing Qbar dual).onLetters (fun j => (Lettering.standard q degree).letter (a j)) =
      wireEntry Qbar dual (a 0) (a 1) :=
  Lettering.standard_onLetters degree (pairing Qbar dual) a

variable [Group Γ]

theorem pairing_readsTrivially (inverse : ∀ x, degree (dual x) = (degree x)⁻¹) :
    (Lettering.standard q degree).ReadsTrivially (pairing Qbar dual) := by
  intro a support
  change Fin 2 → Fin q at a
  have equal : a 1 = dual (a 0) := by
    by_contra no
    exact support ((pairing_on_standard degree dual a).trans (ite_eq_right no))
  change (List.ofFn fun i : Fin 2 => (degree (a i))⁻¹).prod = 1
  simp [List.ofFn_succ, equal, inverse]

theorem payload_readsTrivially (inverse : ∀ x, degree (dual x) = (degree x)⁻¹) :
    (Lettering.standard q degree).ConstraintReadsTrivially (payload Qbar dual) := by
  intro a support
  change Fin 4 → Fin q at a
  have coefficient := (Lettering.standard_coefficient degree (payload Qbar dual) a).trans (payload_table Qbar dual a)
  have nonzero : wireEntry Qbar dual (a 0) (a 1) * wireEntry Qbar dual (a 2) (a 3) +
      wireEntry Qbar dual (a 0) (a 3) * wireEntry Qbar dual (a 1) (a 2) ≠ 0 :=
    coefficient ▸ support
  have one {x y : Fin q} (nonzero : wireEntry Qbar dual x y ≠ 0) : degree x * degree y = 1 := by
    have eq : y = dual x := by
      by_contra no
      exact nonzero (ite_eq_right no)
    rw [eq, inverse, mul_inv_cancel]
  change degree (a 0) * (degree (a 1) * (degree (a 2) * (degree (a 3) * 1))) = 1
  rw [mul_one]
  by_cases straight : wireEntry Qbar dual (a 0) (a 1) * wireEntry Qbar dual (a 2) (a 3) = 0
  · rw [straight, zero_add] at nonzero
    obtain ⟨outside, inside⟩ := mul_ne_zero_iff.mp nonzero
    rw [← mul_assoc (degree (a 1)), one inside, one_mul, one outside]
  · obtain ⟨first, second⟩ := mul_ne_zero_iff.mp straight
    rw [one second, mul_one, one first]

end Undec.FirstFamily
