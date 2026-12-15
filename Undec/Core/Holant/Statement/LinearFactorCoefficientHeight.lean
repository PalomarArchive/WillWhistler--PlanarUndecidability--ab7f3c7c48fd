module

public import Undec.Core.Holant.Statement.CoordinateBoundArithmetic
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Tactic

/-!
# Shared height bounds for a product of linear field polynomials

Lagrange interpolation forms products of `X - C x` for input-dependent
nodes `x`. Every coefficient of every prefix product uses the same
positive coordinate denominator. The numerator bound grows by one
input-dependent factor per node, so its binary length is additive over
the node list.
-/

@[expose] public section

namespace Undec.Core.Holant.Statement

open scoped Classical
open Polynomial

/-- The factor by which one input node enlarges the shared coordinate
denominator of every polynomial coefficient. -/
noncomputable def Presentation.linearFactorDenominator {d : ℕ}
    (P : Presentation d) (x : P.K) : ℕ :=
  commonDenominator (P.coordinateValues x) *
    commonDenominator P.structureValues

/-- The corresponding numerator-growth factor. Its first term pays for
shifting an old coefficient; the second pays for multiplication by the
new node. -/
noncomputable def Presentation.linearFactorNumerator {d : ℕ}
    (P : Presentation d) (x : P.K) : ℕ :=
  P.linearFactorDenominator x +
    P.dimension * P.dimension *
      commonNumeratorBound (P.coordinateValues x) *
      commonNumeratorBound P.structureValues

theorem Presentation.linearFactorDenominator_pos {d : ℕ}
    (P : Presentation d) (x : P.K) :
    0 < P.linearFactorDenominator x := by
  unfold Presentation.linearFactorDenominator
  exact Nat.mul_pos
    (commonDenominator_pos (P.coordinateValues x))
    (commonDenominator_pos P.structureValues)

theorem Presentation.linearFactorNumerator_pos {d : ℕ}
    (P : Presentation d) (x : P.K) :
    0 < P.linearFactorNumerator x := by
  unfold Presentation.linearFactorNumerator
  exact lt_of_lt_of_le
    (P.linearFactorDenominator_pos x) (Nat.le_add_right _ _)

/-- One multiplication by `X - C x` updates the common coefficient
denominator and numerator bound uniformly over all degrees. -/
theorem Presentation.coordinateBound_linearFactorStep {d : ℕ}
    (P : Presentation d) (x : P.K) (p : P.K[X])
    {D B : ℕ}
    (hcoeff : ∀ k : ℕ, P.CoordinateBound D B (p.coeff k)) :
    ∀ k : ℕ,
      P.CoordinateBound
        (D * P.linearFactorDenominator x)
        (B * P.linearFactorNumerator x)
        (((X - C x) * p).coeff k) := by
  let Dx := commonDenominator (P.coordinateValues x)
  let Bx := commonNumeratorBound (P.coordinateValues x)
  let Cden := commonDenominator P.structureValues
  let Cnum := commonNumeratorBound P.structureValues
  let F := P.linearFactorDenominator x
  have hF : 0 < F := P.linearFactorDenominator_pos x
  have hshift (k : ℕ) :
      P.CoordinateBound (D * F) (B * F) (p.coeff k) :=
    (hcoeff k).scaleDenominator P F hF
  have hproduct (k : ℕ) :
      P.CoordinateBound
        (D * F)
        (P.dimension * P.dimension * Bx * B * Cnum)
        (x * p.coeff k) := by
    have h := (P.coordinateBound_self x).mul P (hcoeff k)
    simpa [F, Dx, Bx, Cden, Cnum,
      Presentation.linearFactorDenominator,
      mul_assoc, mul_comm, mul_left_comm] using h
  intro k
  cases k with
  | zero =>
      have hzero := P.coordinateBound_zero
        (D * F) (B * F)
        (Nat.mul_pos (hcoeff 0).denominator_pos hF)
      have hresult := hzero.subSameDenominator P (hproduct 0)
      simpa [F, Bx, Cnum,
        Presentation.linearFactorNumerator,
        Polynomial.coeff_X_mul_zero,
        sub_mul, mul_add,
        mul_assoc, mul_comm, mul_left_comm]
        using hresult
  | succ k =>
      rw [Polynomial.coeff_X_sub_C_mul]
      have hresult :=
        (hshift k).subSameDenominator P (hproduct (k + 1))
      simpa [F, Bx, Cnum,
        Presentation.linearFactorNumerator,
        mul_add, mul_assoc, mul_comm, mul_left_comm]
        using hresult

/-- The polynomial whose roots are the supplied list of field nodes. -/
noncomputable def Presentation.linearFactorProduct {d : ℕ}
    (P : Presentation d) (nodes : List P.K) : P.K[X] :=
  (nodes.map fun x => X - C x).prod

/-- The polynomial has no coefficients above the number of supplied
linear factors. -/
theorem Presentation.linearFactorProduct_natDegree_le {d : ℕ}
    (P : Presentation d) (nodes : List P.K) :
    (P.linearFactorProduct nodes).natDegree ≤ nodes.length := by
  induction nodes with
  | nil => simp [Presentation.linearFactorProduct]
  | cons x xs ih =>
      have hmul :
          ((X - C x) * P.linearFactorProduct xs).natDegree ≤
            (X - C x).natDegree +
              (P.linearFactorProduct xs).natDegree :=
        Polynomial.natDegree_mul_le
      have hlinear := Polynomial.natDegree_X_sub_C_le x
      change ((X - C x) * P.linearFactorProduct xs).natDegree ≤
        xs.length + 1
      omega

theorem Presentation.linearFactorProduct_coeff_eq_zero {d : ℕ}
    (P : Presentation d) (nodes : List P.K) (k : ℕ)
    (hk : nodes.length < k) :
    (P.linearFactorProduct nodes).coeff k = 0 := by
  exact Polynomial.coeff_eq_zero_of_natDegree_lt
    ((P.linearFactorProduct_natDegree_le nodes).trans_lt hk)

/-- Every coefficient of the node polynomial has a shared rational
coordinate denominator. The factors are exactly those used by the
coefficient recurrence. -/
theorem Presentation.coordinateBound_linearFactorProduct {d : ℕ}
    (P : Presentation d) (nodes : List P.K) (k : ℕ) :
    P.CoordinateBound
      (commonDenominator (P.coordinateValues 1) *
        (nodes.map P.linearFactorDenominator).prod)
      (commonNumeratorBound (P.coordinateValues 1) *
        (nodes.map P.linearFactorNumerator).prod)
      ((P.linearFactorProduct nodes).coeff k) := by
  induction nodes generalizing k with
  | nil =>
      by_cases hk : k = 0
      · subst k
        simpa [Presentation.linearFactorProduct] using
          P.coordinateBound_self 1
      · have hzero := P.coordinateBound_zero
          (commonDenominator (P.coordinateValues 1))
          (commonNumeratorBound (P.coordinateValues 1))
          (commonDenominator_pos _)
        simpa [Presentation.linearFactorProduct,
          Polynomial.coeff_one, hk] using hzero
  | cons x xs ih =>
      have hstep := P.coordinateBound_linearFactorStep
        x (P.linearFactorProduct xs) (fun j => ih j) k
      simpa [Presentation.linearFactorProduct,
        List.prod_cons, mul_assoc, mul_comm,
        mul_left_comm] using hstep

end Undec.Core.Holant.Statement
