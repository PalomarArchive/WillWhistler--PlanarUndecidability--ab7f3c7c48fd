module

public import Undec.Statement.Defs

/-! Recovering matrix entries from three algebraic projective ratios. -/

@[expose] public section

namespace Undec.SingleConstraint

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

private theorem algebraic_div {x y : L} (hx : IsAlgebraic K x) (hy : IsAlgebraic K y) :
    IsAlgebraic K (x / y) := by
  rw [div_eq_mul_inv]
  exact hx.mul hy.inv

/-- A linear factor of a nonzero polynomial gives an algebraic ratio of
its coefficients. -/
theorem isAlgebraic_div_of_linear_dvd {a b : L} (ha : a ≠ 0)
    {p : Polynomial K} (hp : p ≠ 0)
    (factor : Polynomial.C a * Polynomial.X + Polynomial.C b ∣ p.map (algebraMap K L)) :
    IsAlgebraic K (b / a) := by
  have root : IsAlgebraic K (-(b / a)) := by
    refine ⟨p, hp, ?_⟩
    rw [Polynomial.aeval_def, ← Polynomial.eval_map]
    obtain ⟨rest, h⟩ := factor
    rw [h, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_C]
    have cancel : a * -(b / a) + b = 0 := by field_simp; ring
    rw [cancel, zero_mul]
  simpa only [neg_neg] using root.neg

/-- The three ratios obtained from the linear factors with roots at
zero, infinity, and minus one determine two other algebraic ratios. -/
theorem isAlgebraic_offDiagonalRatios {a b c d : L}
    (ha : a ≠ 0) (hc : c ≠ 0) (hac : a + c ≠ 0) (det : a * d - b * c ≠ 0)
    (first : IsAlgebraic K (b / a)) (second : IsAlgebraic K (d / c))
    (third : IsAlgebraic K ((b + d) / (a + c))) :
    IsAlgebraic K (c / a) ∧ IsAlgebraic K (d / a) := by
  let delta := d / c - (b + d) / (a + c)
  let gamma := (b + d) / (a + c) - b / a
  have identity : (c / a) * delta = gamma := by
    dsimp [delta, gamma]
    field_simp
    ring
  have nonzero : delta ≠ 0 := by
    have eq : delta = (a * d - b * c) / (c * (a + c)) := by
      dsimp [delta]
      field_simp
      ring
    rw [eq]
    exact div_ne_zero det (mul_ne_zero hc hac)
  have cRatio : IsAlgebraic K (c / a) := by
    have eq : c / a = gamma / delta := (eq_div_iff_mul_eq nonzero).mpr identity
    rw [eq]
    exact algebraic_div (third.sub first) (second.sub third)
  have dRatio : IsAlgebraic K (d / a) := by
    have eq : d / a = (d / c) * (c / a) := by field_simp
    rw [eq]
    exact second.mul cRatio
  exact ⟨cRatio, dRatio⟩

private theorem recover_all {a b c d : L} (ha : a ≠ 0) (algebraic : IsAlgebraic K a)
    (bRatio : IsAlgebraic K (b / a)) (cRatio : IsAlgebraic K (c / a))
    (dRatio : IsAlgebraic K (d / a)) :
    IsAlgebraic K a ∧ IsAlgebraic K b ∧ IsAlgebraic K c ∧ IsAlgebraic K d := by
  have recover (x : L) (hx : IsAlgebraic K (x / a)) : IsAlgebraic K x :=
    (div_mul_cancel₀ x ha) ▸ (hx.mul algebraic)
  exact ⟨algebraic, recover b bRatio, recover c cRatio, recover d dRatio⟩

/-- A nonzero algebraic homogeneous coefficient recovers the common scale
of the ratios on the space of arbitrary matrices. -/
theorem isAlgebraic_entries_of_scaledCoefficient {a b c d m : L} {n : ℕ}
    (ha : a ≠ 0) (hn : 0 < n) (hm : m ≠ 0)
    (bRatio : IsAlgebraic K (b / a)) (cRatio : IsAlgebraic K (c / a))
    (dRatio : IsAlgebraic K (d / a)) (scaled : IsAlgebraic K (a^n * m))
    (normalized : IsAlgebraic K m) :
    IsAlgebraic K a ∧ IsAlgebraic K b ∧ IsAlgebraic K c ∧ IsAlgebraic K d := by
  apply recover_all ha _ bRatio cRatio dRatio
  apply IsAlgebraic.of_pow hn
  have eq : a^n * m / m = a^n := mul_div_cancel_right₀ _ hm
  exact eq ▸ algebraic_div scaled normalized

/-- On determinant-one matrices the determinant equation recovers the
common scale without using a homogeneous coefficient. -/
theorem isAlgebraic_entries_of_unitDeterminant {a b c d : L} (ha : a ≠ 0)
    (det : a * d - b * c = 1)
    (bRatio : IsAlgebraic K (b / a)) (cRatio : IsAlgebraic K (c / a))
    (dRatio : IsAlgebraic K (d / a)) :
    IsAlgebraic K a ∧ IsAlgebraic K b ∧ IsAlgebraic K c ∧ IsAlgebraic K d := by
  apply recover_all ha _ bRatio cRatio dRatio
  apply IsAlgebraic.of_pow (n := 2) (by decide)
  have eq : d / a - (b / a) * (c / a) = 1 / a^2 := by
    calc
      _ = (a * d - b * c) / a^2 := by field_simp
      _ = _ := by rw [det]
  have alg := (dRatio.sub (bRatio.mul cRatio)).inv
  rwa [eq, one_div, inv_inv] at alg

end Undec.SingleConstraint
