module

public import Undec.Statement.Defs

/-! The total degree of a symmetric polynomial in elementary generators. -/

@[expose] public section

namespace Undec.SingleConstraint

open MvPolynomial AddMonoidAlgebra
open scoped BigOperators

variable {K : Type} [Field K]

private theorem accumulate_first {n : ℕ} (hn : 0 < n) (e : Fin n →₀ ℕ) :
    Fin.accumulate n n e ⟨0, hn⟩ = e.degree := by
  rw [Fin.accumulate_apply, Finsupp.degree_eq_sum]
  simp

/-- A symmetric polynomial whose degree in each variable is at most d
is a polynomial of total degree at most d in the elementary symmetric
polynomials. -/
theorem exists_boundedElementaryRepresentation {n d : ℕ} (hn : 0 < n)
    (p : MvPolynomial (Fin n) K) (symmetric : p.IsSymmetric) (degree : ∀ i, p.degreeOf i ≤ d) :
    ∃ q : MvPolynomial (Fin n) K, q.totalDegree ≤ d ∧
      aeval (fun i : Fin n => esymm (Fin n) K (i + 1)) q = p := by
  classical
  obtain ⟨q, same⟩ := (esymmAlgHom_fin_bijective K n).surjective ⟨p, symmetric⟩
  have reads : aeval (fun i : Fin n => esymm (Fin n) K (i + 1)) q = p :=
    (esymmAlgHom_apply q).symm.trans (congrArg Subtype.val same)
  refine ⟨q, ?_, reads⟩
  have expanded : p = ∑ e ∈ q.support, esymmAlgHomMonomial (Fin n) e (q.coeff e) := by
    have eq := congrArg (esymmAlgHom (Fin n) K n) q.as_sum
    rw [map_sum] at eq
    have coe := congrArg Subtype.val eq
    rw [AddSubmonoidClass.coe_finsetSum, same] at coe
    exact coe
  rw [totalDegree, Finset.sup_le_iff]
  intro e he
  let top (a : Fin n →₀ ℕ) : Lex (Fin n →₀ ℕ) :=
    toLex (Finsupp.equivFunOnFinite.symm (Fin.accumulate n n a))
  have top_read (a : Fin n →₀ ℕ) (ha : a ∈ q.support) :
      (esymmAlgHomMonomial (Fin n) a (q.coeff a)).supDegree toLex = top a := by
    rw [← ofLex_inj]
    apply DFunLike.ext'
    exact supDegree_esymmAlgHomMonomial (mem_support_iff.mp ha) a le_rfl
  have topInjective : Function.Injective top := by
    intro a b h
    apply DFunLike.ext'
    apply Fin.accumulate_injective le_rfl
    exact Finsupp.equivFunOnFinite.symm.injective (toLex.injective h)
  obtain ⟨b, hb, largest⟩ := q.support.exists_max_image top ⟨e, he⟩
  have strict (a : Fin n →₀ ℕ) (ha : a ∈ q.support) (different : a ≠ b) :
      (esymmAlgHomMonomial (Fin n) a (q.coeff a)).supDegree toLex <
        (esymmAlgHomMonomial (Fin n) b (q.coeff b)).supDegree toLex := by
    rw [top_read a ha, top_read b hb]
    exact lt_of_le_of_ne (largest a ha) (fun eq => different (topInjective eq))
  have lead := supDegree_leadingCoeff_sum_eq (D := toLex) hb strict
  rw [← expanded] at lead
  have leadNe : p ≠ 0 := by
    rw [← leadingCoeff_ne_zero toLex.injective, lead.2, leadingCoeff_esymmAlgHomMonomial b le_rfl]
    exact mem_support_iff.mp hb
  obtain ⟨v, hv, htop⟩ := exists_supDegree_mem_support toLex leadNe
  have v_eq : toLex v = top b := htop.symm.trans (lead.1.trans (top_read b hb))
  let first : Fin n := ⟨0, hn⟩
  have topBound : (ofLex (top e)) first ≤ v first := by
    by_contra! fail
    have lt : toLex v < top e := by
      refine ⟨first, ?_, fail⟩
      intro j hj
      exact False.elim (Nat.not_lt_zero _ hj)
    exact (not_lt_of_ge (largest e he)) (v_eq ▸ lt)
  have begins : (ofLex (top e)) first = e.degree := accumulate_first hn e
  rw [begins, Finsupp.degree_apply] at topBound
  exact topBound.trans ((monomial_le_degreeOf first hv).trans (degree first))

end Undec.SingleConstraint
