module

public import Undec.Network.Lettering

/-! Fourier functions on a cyclic block. -/

@[expose] public section

namespace Undec.Fourier

variable {n : ℕ}

theorem pow_mod_eq {M : Type*} [Monoid M] (root : M) (h : root ^ n = 1) (exponent : ℕ) :
    root ^ (exponent % n) = root ^ exponent := by
  conv_rhs => rw [← Nat.mod_add_div exponent n]
  rw [pow_add, pow_mul, h, one_pow, mul_one]

/-- The character indexed by a residue, evaluated at another residue. -/
noncomputable def cyclic (root : Qbar) (index point : ZMod n) : Qbar :=
  root ^ (index * point).val

variable [NeZero n]

theorem cyclic_add_index (root : Qbar) (h : root ^ n = 1) (a b x : ZMod n) :
    cyclic root (a + b) x = cyclic root a x * cyclic root b x := by
  simp only [cyclic, add_mul, ZMod.val_add, pow_mod_eq root h, pow_add]

theorem cyclic_add_point (root : Qbar) (h : root ^ n = 1) (a x y : ZMod n) :
    cyclic root a (x + y) = cyclic root a x * cyclic root a y := by
  simp only [cyclic, mul_add, ZMod.val_add, pow_mod_eq root h, pow_add]

omit [NeZero n] in
@[simp] theorem cyclic_zero (root : Qbar) (x : ZMod n) : cyclic root 0 x = 1 := by
  simp [cyclic]

theorem cyclic_sum (root : Qbar) (h : IsPrimitiveRoot root n) (a : ZMod n) :
    (∑ x : ZMod n, cyclic root a x) = if a = 0 then (n : Qbar) else 0 := by
  classical
  by_cases hz : a = 0
  · simp [hz, ZMod.card]
  have shifted : (∑ x : ZMod n, cyclic root a (x + 1)) = ∑ x : ZMod n, cyclic root a x :=
    Equiv.sum_comp (Equiv.addRight 1) _
  simp only [cyclic_add_point root h.pow_eq_one, ← Finset.sum_mul] at shifted
  have neOne : cyclic root a 1 ≠ 1 := by
    simpa [cyclic] using h.pow_ne_one_of_pos_of_lt
      (fun eq => hz ((ZMod.val_eq_zero a).mp eq)) (ZMod.val_lt a)
  have hzero : (∑ x : ZMod n, cyclic root a x) * (cyclic root a 1 - 1) = 0 := by
    rw [mul_sub, mul_one, shifted, sub_self]
  rw [ite_eq_right hz]
  exact (mul_eq_zero.mp hzero).resolve_right (sub_ne_zero.mpr neOne)

theorem cyclic_orthogonality (root : Qbar) (h : IsPrimitiveRoot root n) (a b : ZMod n) :
    (∑ x : ZMod n, cyclic root a x * cyclic root b x) = if a + b = 0 then (n : Qbar) else 0 := by
  simp_rw [← cyclic_add_index root h.pow_eq_one, cyclic_sum root h]

/-- The product of any list of cyclic characters is the character indexed by the sum. -/
theorem cyclic_list_prod (root : Qbar) (h : root ^ n = 1) (word : List (ZMod n)) (x : ZMod n) :
    (word.map (fun a => cyclic root a x)).prod = cyclic root word.sum x := by
  induction word with
  | nil => simp
  | cons a word ih => simp only [List.map_cons,List.prod_cons, List.sum_cons, ih, cyclic_add_index root h]

/-- Exponentiation by residues gives the homomorphism from a cyclic factor. -/
def cyclicDegree {Γ : Type*} [Group Γ] (g : Γ) (h : g ^ n = 1) :
    Multiplicative (ZMod n) →* Γ where
  toFun a := g ^ a.toAdd.val
  map_one' := by simp
  map_mul' a b := by
    change g ^ (a.toAdd + b.toAdd).val = g ^ a.toAdd.val * g ^ b.toAdd.val
    rw [ZMod.val_add, pow_mod_eq g h, pow_add]

end Undec.Fourier
