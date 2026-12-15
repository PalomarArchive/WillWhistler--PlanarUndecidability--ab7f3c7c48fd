module

public import Undec.Core.Holant.Problem.PlanarPottsFixedScalarExpansionAlgebra
public import Mathlib.Algebra.Polynomial.Roots

/-!
# The fixed-`q` Potts curve requires only one sample per coefficient

This is the exact interpolation uniqueness interface for the
fixed-scalar JVW route. It assumes semantic values at specified
nodes; expanded-graph value identities and TM2 interpolation remain
separate obligations.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Polynomial

variable {K : Type*} [Field K]

/-- The integer Potts polynomial viewed in an arbitrary coefficient
field. Its degree is bounded by the number of edge occurrences. -/
noncomputable def pottsScalarCurvePolynomial
    (q : ℕ) (input : PlanarPottsInput) : Polynomial K :=
  (planarPottsQPolynomial q input).map (Int.castRingHom K)

theorem pottsScalarCurvePolynomial_natDegree_le
    (q : ℕ) (input : PlanarPottsInput) :
    (pottsScalarCurvePolynomial (K := K) q input).natDegree ≤
      (planarPottsEdgeRepresentatives input.val).card := by
  exact (Polynomial.natDegree_map_le).trans
    (planarPottsQPolynomial_natDegree_le q input)

theorem pottsScalarCurvePolynomial_eval
    (q : ℕ) (input : PlanarPottsInput) (w : K) :
    (pottsScalarCurvePolynomial q input).eval w =
      planarPottsQPointValue K q w input := by
  exact Polynomial.eval_map (Int.castRingHom K) w

/-- Any polynomial of the prescribed degree which agrees at `m+1`
distinct field nodes is the exact fixed-`q` Potts polynomial. -/
theorem pottsScalarCurve_unique_from_samples
    (q : ℕ) (input : PlanarPottsInput)
    (nodes : Fin ((planarPottsEdgeRepresentatives input.val).card + 1) → K)
    (hnodes : Function.Injective nodes)
    (candidate : Polynomial K)
    (hdegree : candidate.natDegree ≤
      (planarPottsEdgeRepresentatives input.val).card)
    (hsamples : ∀ i, candidate.eval (nodes i) =
      planarPottsQPointValue K q (nodes i) input) :
    candidate = pottsScalarCurvePolynomial q input := by
  apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq
    candidate (pottsScalarCurvePolynomial q input) hnodes
  · intro i
    rw [pottsScalarCurvePolynomial_eval]
    exact hsamples i
  · have htarget :=
      pottsScalarCurvePolynomial_natDegree_le (K := K) q input
    simp only [Fintype.card_fin]
    omega

/-- The generic thickening branch provides distinct nodes for this
`m+1`-sample interface. -/
theorem pottsScalarCurve_unique_from_thickening_nodes
    (q : ℕ) (input : PlanarPottsInput) (v : K)
    (hy0 : 1 + v ≠ 0) (hy : ¬ IsOfFinOrder (1 + v))
    (candidate : Polynomial K)
    (hdegree : candidate.natDegree ≤
      (planarPottsEdgeRepresentatives input.val).card)
    (hsamples : ∀ i : Fin
      ((planarPottsEdgeRepresentatives input.val).card + 1),
      candidate.eval ((1 + v) ^ ((i : ℕ) + 1) - 1) =
        planarPottsQPointValue K q
          ((1 + v) ^ ((i : ℕ) + 1) - 1) input) :
    candidate = pottsScalarCurvePolynomial q input := by
  apply pottsScalarCurve_unique_from_samples q input
    (fun i => (1 + v) ^ ((i : ℕ) + 1) - 1)
  · intro i j hij
    apply Fin.ext
    have h := pottsScalarThickeningNodes_injective v hy0 hy hij
    omega
  · exact hdegree
  · exact hsamples

/-- The generic series branch provides distinct nodes for the same
`m+1`-sample interface. The nonzero denominator is established by
`pottsScalarSeriesFactor_ne_zero_of_not_finite`. -/
theorem pottsScalarCurve_unique_from_series_nodes
    (q : ℕ) (input : PlanarPottsInput) (v : K)
    (hq : (q : K) ≠ 0) (hv : v ≠ 0)
    (hx0 : 1 + (q : K) / v ≠ 0)
    (hx : ¬ IsOfFinOrder (1 + (q : K) / v))
    (candidate : Polynomial K)
    (hdegree : candidate.natDegree ≤
      (planarPottsEdgeRepresentatives input.val).card)
    (hsamples : ∀ i : Fin
      ((planarPottsEdgeRepresentatives input.val).card + 1),
      candidate.eval
        (pottsScalarSeriesWeight (q : K) v ((i : ℕ) + 1)) =
        planarPottsQPointValue K q
          (pottsScalarSeriesWeight (q : K) v ((i : ℕ) + 1)) input) :
    candidate = pottsScalarCurvePolynomial q input := by
  apply pottsScalarCurve_unique_from_samples q input
    (fun i => pottsScalarSeriesWeight (q : K) v ((i : ℕ) + 1))
  · intro i j hij
    apply Fin.ext
    have h := pottsScalarSeriesNodes_injective
      (q : K) v hq hv hx0 hx hij
    omega
  · exact hdegree
  · exact hsamples

end Undec.Core.Holant.Problem
