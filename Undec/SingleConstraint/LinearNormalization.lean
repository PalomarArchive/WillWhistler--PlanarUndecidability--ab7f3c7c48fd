module

public import TauCeti.RingTheory.NoetherNormalization
public import Mathlib.RingTheory.AlgebraicIndependent.Basic

/-! Linear Noether normalization by repeated generic shears. -/

public section

namespace Undec.SingleConstraint

open MvPolynomial
open scoped Cardinal

variable {K A : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A]

/-- A finite family over which an algebra is integral can be replaced by
linear combinations indexed by any upper bound on transcendence degree that
does not exceed the original number of generators. -/
theorem exists_linearNormalization {n r : ℕ} (x : Fin n → A) (hr : r ≤ n)
    (degree : Algebra.trdeg K A ≤ r) (integral : (aeval (R := K) x).toRingHom.IsIntegral) :
    ∃ y : Fin r → A, (∀ i, y i ∈ Submodule.span K (Set.range x)) ∧
      (aeval (R := K) y).toRingHom.IsIntegral := by
  classical
  by_cases equal : n = r
  · subst n
    exact ⟨x, fun i => Submodule.subset_span ⟨i, rfl⟩, integral⟩
  · have large : r < n := lt_of_le_of_ne hr (fun h => equal h.symm)
    have relation : ¬ Function.Injective (aeval (R := K) x) := by
      intro injective
      have free := algebraicIndependent_iff_injective_aeval.mpr injective
      have tooMany := free.cardinalMk_le_trdeg.trans degree
      have intLe : n ≤ r := by
        simpa using tooMany
      exact (not_le_of_gt large) intLe
    obtain ⟨p, p', same, different⟩ := Function.not_injective_iff.mp relation
    let F := p - p'
    have nonzero : F ≠ 0 := sub_ne_zero.mpr different
    have vanishes : aeval x F = 0 := by rw [map_sub, same, sub_self]
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨parameter, unit⟩ := TauCeti.exists_eval_insertNth_homogeneousComponent_ne_zero nonzero 0
      let shear (j : Fin n) := x ((0 : Fin (n + 1)).succAbove j) - parameter j • x 0
      have newIntegral : (aeval (R := K) shear).toRingHom.IsIntegral :=
        TauCeti.isIntegral_aeval_shear vanishes (isUnit_iff_ne_zero.mpr unit) integral
      obtain ⟨y, spanY, integralY⟩ :=
        exists_linearNormalization shear (by omega) degree newIntegral
      refine ⟨y, fun i => (Submodule.span_le.mpr ?_) (spanY i), integralY⟩
      rintro _ ⟨j, rfl⟩
      change x ((0 : Fin (n + 1)).succAbove j) - parameter j • x 0 ∈
        Submodule.span K (Set.range x)
      exact Submodule.sub_mem _ (Submodule.subset_span (Set.mem_range_self _))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self 0)))
termination_by n

end Undec.SingleConstraint
