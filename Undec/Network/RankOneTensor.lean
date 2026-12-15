module

public import Undec.Network.EntriesAndDegrees

/-! Products of unary functions, with a tensor on subsequent ports. -/

@[expose] public section

namespace Undec

open scoped BigOperators

namespace Signature

variable {n q : ℕ}

/-- The tensor obtained from an ordered tuple of unary functions. -/
noncomputable def rankOneTensor (f : Fin n → Fin q → Qbar) : Signature Qbar q :=
  ⟨n, fun x => ∏ i, f i (x i)⟩

/-- Transporting the index count does not change the ordered tensor. -/
theorem rankOneTensor_cast_factors {m : ℕ} (h : m = n) (f : Fin n → Fin q → Qbar) :
    rankOneTensor (f ∘ Fin.cast h) = rankOneTensor f := by
  subst m
  rfl

/-- A scaled rank-one tensor on the first ports, followed by `P`. -/
noncomputable def rankOneTensorProduct (c : Qbar) (f : Fin n → Fin q → Qbar)
    (P : Signature Qbar q) : Signature Qbar q :=
  ⟨n + P.arity, fun x => (c * ∏ i, f i (x (Fin.castAdd P.arity i))) * P.table (x ∘ Fin.natAdd n)⟩

theorem rankOneTensorProduct_table_append (c : Qbar) (f : Fin n → Fin q → Qbar)
    (P : Signature Qbar q) (x : Fin n → Fin q) (y : Fin P.arity → Fin q) :
    (rankOneTensorProduct c f P).table (Fin.append x y) = (c * ∏ i, f i (x i)) * P.table y := by
  change (c * ∏ i, f i (Fin.append x y (Fin.castAdd P.arity i))) *
    P.table (Fin.append x y ∘ Fin.natAdd n) = _
  simp only [Fin.append_left]
  exact congrArg ((c * ∏ i, f i (x i)) * ·) (congrArg P.table (funext (Fin.append_right x y)))

end Signature

namespace Lettering

variable {n q : ℕ} {Γ : Type} (L : Lettering q Γ)

private theorem repr_eq_sum_dualLetter (f : Fin q → Qbar) (a : Fin q) :
    L.basis.repr f a = ∑ x, f x * L.dualLetter a x := by
  have expand : (∑ x : Fin q, f x • Pi.single x (1 : Qbar)) = f := by
    funext y
    simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite]
  have h := congrArg ((Finsupp.lapply a).comp L.basis.repr.toLinearMap) expand
  simpa only [map_sum, map_smul, LinearMap.comp_apply, Finsupp.lapply_apply,
    LinearEquiv.coe_coe, smul_eq_mul, dualLetter] using h.symm

/-- The rank-one factors and payload have independent lettering coefficients. -/
theorem coefficient_rankOneTensorProduct (c : Qbar) (f : Fin n → Fin q → Qbar)
    (P : Signature Qbar q) (a : Fin n → Fin q) (b : Fin P.arity → Fin q) :
    L.coefficient (Signature.rankOneTensorProduct c f P) (Fin.append a b) =
      c * (∏ i, L.basis.repr (f i) (a i)) * L.coefficient P b := by
  let front (x : Fin n → Fin q) := ∏ i, f i (x i) * L.dualLetter (a i) (x i)
  let rear (y : Fin P.arity → Fin q) := P.table y * ∏ i, L.dualLetter (b i) (y i)
  let split : (Fin (n + P.arity) → Fin q) ≃ ((Fin n → Fin q) × (Fin P.arity → Fin q)) :=
    (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl _)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  change (∑ x : Fin (n + P.arity) → Fin q,
    ((c * ∏ i, f i (x (Fin.castAdd P.arity i))) * P.table (x ∘ Fin.natAdd n)) *
      ∏ i, L.dualLetter (Fin.append a b i) (x i)) = _
  calc
    _ = ∑ state : (Fin n → Fin q) × (Fin P.arity → Fin q), c * front state.1 * rear state.2 := by
      refine Fintype.sum_equiv split _ _ fun x => ?_
      rw [Fin.prod_univ_add]
      change _ = c * front (x ∘ Fin.castAdd P.arity) * rear (x ∘ Fin.natAdd n)
      simp only [front, rear, Function.comp_apply, Fin.append_left, Fin.append_right, Finset.prod_mul_distrib]
      ac_rfl
    _ = c * (∑ x, front x) * (∑ y, rear y) := by
      rw [Fintype.sum_prod_type]
      simp only [← Finset.mul_sum, ← Finset.sum_mul]
    _ = _ := by
      congr 2
      exact (Fintype.prod_sum (fun i x => f i x * L.dualLetter (a i) x)).symm.trans
        (Finset.prod_congr rfl fun i _ => (L.repr_eq_sum_dualLetter (f i) (a i)).symm)

variable [Group Γ]

/-- Real entries of a nonzero product supply an inverse pair of supported
degrees on each rank-one port. -/
theorem exists_rankOne_real_inversePairs (emb : Qbar →ₐ[ℚ] ℂ)
    (graded : L.ReadsTrivially (equality Qbar q 2))
    (c : Qbar) (f : Fin n → Fin q → Qbar) (P : Signature Qbar q)
    (nonzero : ∃ x, (Signature.rankOneTensorProduct c f P).table x ≠ 0)
    (hreal : ∀ x, (emb ((Signature.rankOneTensorProduct c f P).table x)).im = 0) :
    c ≠ 0 ∧ ∃ a b : Fin n → Fin q,
      ∀ i, L.basis.repr (f i) (a i) ≠ 0 ∧ L.basis.repr (f i) (b i) ≠ 0 ∧
        L.deg (b i) = (L.deg (a i))⁻¹ := by
  classical
  obtain ⟨state, value⟩ := nonzero
  let tail := state ∘ Fin.natAdd n
  change (c * ∏ i, f i (state (Fin.castAdd P.arity i))) * P.table tail ≠ 0 at value
  obtain ⟨left, right⟩ := mul_ne_zero_iff.mp value
  obtain ⟨scalar, factors⟩ := mul_ne_zero_iff.mp left
  have nonzeroFactor (i : Fin n) : f i ≠ 0 := by
    intro zero
    exact (Finset.prod_ne_zero_iff.mp factors i (Finset.mem_univ _)) (congrFun zero (state (Fin.castAdd _ i)))
  have realSlice (x : Fin n → Fin q) : (emb ((c * P.table tail) * ∏ i, f i (x i))).im = 0 := by
    have h := hreal (Fin.append x tail)
    rw [Signature.rankOneTensorProduct_table_append] at h
    simpa only [mul_assoc, mul_comm (P.table tail)] using h
  have pair (i : Fin n) : ∃ a b : Fin q,
      L.basis.repr (f i) a ≠ 0 ∧ L.basis.repr (f i) b ≠ 0 ∧ L.deg b = (L.deg a)⁻¹ := by
    obtain ⟨scale, scale_ne, realFactor⟩ :=
      exists_nonzero_scalar_factor f nonzeroFactor (mul_ne_zero scalar right)
        (P := fun z => (emb z).im = 0) realSlice i
    exact L.exists_inverse_degree_coefficients_of_real_smul emb graded (f i) (nonzeroFactor i) scale_ne realFactor
  choose a b inverseDegrees using pair
  exact ⟨scalar, a, b, inverseDegrees⟩

end Lettering

end Undec
