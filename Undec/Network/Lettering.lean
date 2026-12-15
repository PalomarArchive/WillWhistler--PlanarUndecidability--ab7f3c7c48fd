module

public import Undec.Statement.Defs

/-! Tensor coefficients, tiles, and the standard lettering. -/

@[expose] public section

namespace Undec

namespace Lettering

variable {q n : ℕ} {Γ : Type} (L : Lettering q Γ)

/-- A lettering has as many independent letters as the dimension of the function space. -/
noncomputable def basis : Module.Basis (Fin q) Qbar (Fin q → Qbar) :=
  Module.Basis.mk L.independent (L.independent.span_eq_top_of_card_eq_finrank' (by simp)).ge

@[simp] theorem basis_apply (i : Fin q) : L.basis i = L.letter i :=
  Module.Basis.mk_apply _ _ _

/-- The coordinates of a point indicator in the lettering, viewed as functions of the point. -/
noncomputable def dualLetter (i : Fin q) (x : Fin q) : Qbar :=
  L.basis.repr (Pi.single x 1) i

theorem sum_dualLetter_mul_letter (x y : Fin q) :
    (∑ i : Fin q, L.dualLetter i x * L.letter i y) = if x = y then 1 else 0 := by
  have h := congrFun (L.basis.sum_repr (Pi.single x (1 : Qbar))) y
  simpa [dualLetter, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, eq_comm] using h

theorem sum_letter_mul_dualLetter (i j : Fin q) :
    (∑ x : Fin q, L.letter i x * L.dualLetter j x) = if i = j then 1 else 0 := by
  let coordinate := (Finsupp.lapply j).comp L.basis.repr.toLinearMap
  have decompose : (∑ x : Fin q, L.letter i x • Pi.single x (1 : Qbar)) = L.letter i := by
    funext y
    simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite]
  have h := congrArg coordinate decompose
  have hright : coordinate (L.letter i) = if i = j then 1 else 0 := by
    change L.basis.repr (L.letter i) j = _
    rw [← L.basis_apply i, Module.Basis.repr_self_apply]
  simp only [map_sum, map_smul, hright] at h
  exact h

/-- The orthogonality equations with the letters determine a dual function. -/
theorem dualLetter_eq {i : Fin q} (f : Fin q → Qbar)
    (h : ∀ j, (∑ x : Fin q, f x * L.letter j x) = if j = i then 1 else 0) :
    L.dualLetter i = f := by
  classical
  funext x
  symm
  calc
    f x = ∑ y : Fin q, f y * (if x = y then 1 else 0) := by simp
    _ = ∑ y : Fin q, f y * ∑ j : Fin q, L.dualLetter j x * L.letter j y := by
      simp_rw [L.sum_dualLetter_mul_letter]
    _ = ∑ j : Fin q, L.dualLetter j x * ∑ y : Fin q, f y * L.letter j y := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by simp [h, mul_ite]

/-- The tile of an ordered tuple of letters. -/
noncomputable def tile (letters : Fin n → Fin q) : Signature Qbar q where
  arity := n
  table := fun states => ∏ i, L.letter (letters i) (states i)

/-- The coefficient of the indicated tuple of letters in a constraint tensor. -/
noncomputable def coefficient (S : Signature Qbar q) (letters : Fin S.arity → Fin q) : Qbar :=
  S.onLetters (fun i => L.dualLetter (letters i))

private theorem prod_coordinate_deltas (a b : Fin n → Fin q) :
    (∏ i, (if a i = b i then 1 else 0) : Qbar) = if a = b then 1 else 0 := by
  classical
  by_cases h : a = b
  · subst b
    simp
  · obtain ⟨i, hi⟩ := not_forall.mp (fun eq => h (funext eq))
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem coefficient_tile (a b : Fin n → Fin q) :
    L.coefficient (L.tile a) b = if a = b then 1 else 0 := by
  unfold coefficient Signature.onLetters
  change (∑ x : Fin n → Fin q, (∏ i, L.letter (a i) (x i)) *
    (∏ i, L.dualLetter (b i) (x i))) = _
  calc
    _ = ∑ x : Fin n → Fin q, ∏ i, L.letter (a i) (x i) * L.dualLetter (b i) (x i) := by
      simp only [Finset.prod_mul_distrib]
    _ = ∏ i, ∑ x, L.letter (a i) x * L.dualLetter (b i) x :=
      (Fintype.prod_sum (fun (i : Fin n) (x : Fin q) =>
        L.letter (a i) x * L.dualLetter (b i) x)).symm
    _ = _ := by simp only [L.sum_letter_mul_dualLetter, prod_coordinate_deltas]

/-- Pointwise expansion of a tensor in the products of letters. -/
theorem tensor_expansion (S : Signature Qbar q) (x : Fin S.arity → Fin q) :
    S.table x =
      ∑ a : Fin S.arity → Fin q, L.coefficient S a * (∏ i, L.letter (a i) (x i)) := by
  classical
  calc
    S.table x = ∑ y : Fin S.arity → Fin q, S.table y * (if y = x then 1 else 0) := by simp
    _ = ∑ y : Fin S.arity → Fin q, S.table y *
        (∏ i, ∑ j, L.dualLetter j (y i) * L.letter j (x i)) := by
      simp_rw [L.sum_dualLetter_mul_letter, prod_coordinate_deltas]
    _ = ∑ y : Fin S.arity → Fin q, ∑ a : Fin S.arity → Fin q, S.table y *
        (∏ i, L.dualLetter (a i) (y i)) * (∏ i, L.letter (a i) (x i)) := by
      simp_rw [Fintype.prod_sum, Finset.prod_mul_distrib, Finset.mul_sum, mul_assoc]
    _ = _ := by
      rw [Finset.sum_comm]
      simp_rw [coefficient, Signature.onLetters, Finset.sum_mul]

/-- The value of an equality of positive arity on a tuple of functions. -/
theorem equality_onLetters {k : ℕ} (hk : 0 < k) (letters : Fin k → Fin q → Qbar) :
    (equality Qbar q k).onLetters letters = ∑ x : Fin q, ∏ i, letters i x := by
  classical
  let constant : Fin q → (Fin k → Fin q) := fun x _ => x
  have constant_injective : Function.Injective constant :=
    fun _ _ h => congrFun h ⟨0, hk⟩
  have constant_iff (state : Fin k → Fin q) :
      (∀ i j, state i = state j) ↔ state ∈ Finset.univ.image constant := by
    constructor
    · intro h
      exact Finset.mem_image.mpr ⟨state ⟨0, hk⟩, Finset.mem_univ _, funext fun i => h _ i⟩
    · rintro hm
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hm
      exact fun _ _ => rfl
  unfold Signature.onLetters
  change (∑ state : Fin k → Fin q, (if ∀ i j, state i = state j then 1 else 0) *
    (∏ i, letters i (state i))) = _
  simp_rw [constant_iff, ite_mul, one_mul, zero_mul]
  have filtered : (Finset.univ.filter (· ∈ Finset.univ.image constant)) =
      Finset.univ.image constant := by ext state; simp
  rw [← Finset.sum_filter, filtered, Finset.sum_image
    (fun _ _ _ _ h => constant_injective h)]

variable (q)

/-- The point indicators give the standard lettering for any choice of degrees. -/
noncomputable def standard (deg : Fin q → Γ) : Lettering q Γ where
  letter := Pi.basisFun Qbar (Fin q)
  independent := (Pi.basisFun Qbar (Fin q)).linearIndependent
  deg := deg

@[simp] theorem standard_letter (deg : Fin q → Γ) (i x : Fin q) :
    (standard q deg).letter i x = if i = x then 1 else 0 := by
  simp [standard, Pi.basisFun_apply, Pi.single_apply, eq_comm]

end Lettering

end Undec
