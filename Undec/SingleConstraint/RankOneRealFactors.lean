module

public import Undec.SingleConstraint.RankOneSubstitution
public import Undec.Network.RankOneTensor

/-! A nonzero real product table has a real factorization up to a nonzero scalar. -/

@[expose] public section

namespace Undec.SingleConstraint.RankOneClosure

open Signature
open scoped BigOperators

variable {q k : ℕ}

/-- Each factor of a nonzero real rank-one tensor has a nonzero real multiple.
The product of the rescalings can be absorbed into the overall scalar. -/
theorem exists_real_factors (emb : Qbar →ₐ[ℚ] ℂ) (F : Signature Qbar q)
    (rankOne : ∃ (c : Qbar) (g : Fin F.arity → Fin q → Qbar), ∀ a,
      F.table a = c * ∏ i, g i (a i))
    (nonzero : F.table ≠ 0) (real : ∀ a, (emb (F.table a)).im = 0) :
    ∃ (c : Qbar) (f : Fin F.arity → Fin q → Qbar), c ≠ 0 ∧
      (∀ i, f i ≠ 0 ∧ ∀ x, (emb (f i x)).im = 0) ∧
      ∀ a, F.table a = c * (rankOneTensor f).table a := by
  classical
  obtain ⟨c, g, tensor⟩ := rankOne
  obtain ⟨a, ha⟩ := Function.ne_iff.mp nonzero
  rw [tensor a] at ha
  obtain ⟨hc, nonzeroProd⟩ := mul_ne_zero_iff.mp ha
  have hg (i : Fin F.arity) : g i ≠ 0 := by
    intro zero
    exact (Finset.prod_ne_zero_iff.mp nonzeroProd i (Finset.mem_univ _)) (congrFun zero (a i))
  have realProd (x : Fin F.arity → Fin q) : (emb (c * ∏ j, g j (x j))).im = 0 := by
    rw [← tensor]
    exact real x
  choose scale scale_ne scale_real using
    exists_nonzero_scalar_factor g hg hc (P := fun z => (emb z).im = 0) realProd
  let denom := ∏ i, scale i
  have denom_ne : denom ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => scale_ne i
  let f (i : Fin F.arity) := scale i • g i
  refine ⟨c / denom, f, div_ne_zero hc denom_ne,
    fun i => ⟨smul_ne_zero (scale_ne i) (hg i), scale_real i⟩, ?_⟩
  intro x
  change F.table x = c / denom * ∏ i, scale i * g i (x i)
  rw [tensor, Finset.prod_mul_distrib]
  change c * (∏ i, g i (x i)) = c / denom * (denom * ∏ i, g i (x i))
  rw [← mul_assoc, div_mul_cancel₀ c denom_ne]

/-- Replacing a rank-one tensor by any nonzero scalar multiple preserves its
closed planar witnesses with the same copy count. -/
theorem Closed.of_scaled_rankOne {F : Signature Qbar q} {f : Fin F.arity → Fin q → Qbar}
    (closed : Closed (rankOneTensor f) k) (c : Qbar) (hc : c ≠ 0)
    (tensor : ∀ x, F.table x = c * (rankOneTensor f).table x) : Closed F k := by
  have realizes : Realization F (rankOneTensor f) 1 := by
    refine ⟨vertexCorolla F, vertexCorolla_planar F, HasCopies.corolla F, c, hc, ?_⟩
    intro x
    exact (evaluate_vertexCorolla F x).trans (tensor (x ∘ Fin.revPerm))
  simpa only [Nat.mul_one] using closed.substitute realizes

end Undec.SingleConstraint.RankOneClosure
