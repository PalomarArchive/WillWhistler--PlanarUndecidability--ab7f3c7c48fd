module

public import Undec.Core.Holant.Reduction.Basic
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Tactic

/-!
# Exact finite-query interpolation

An oracle that returns the value of a degree-bounded polynomial at finitely
many distinct field elements determines every coefficient. The sample order
is fixed by `Fin n`. This is the algebraic finite-query reduction; a costed
interpolation reduction must additionally compile its query generator and
matrix-vector recovery into the public encodings.
-/

@[expose] public section

namespace Undec.Core.Holant.Reduction.Exact

open scoped Matrix

variable {F : Type} [Field F] {n : ℕ}

/-- Inverting the Vandermonde matrix recovers all coefficients from samples
at pairwise distinct nodes. -/
theorem vandermonde_recover (nodes coefficients : Fin n → F)
    (hdistinct : Function.Injective nodes) :
    (Matrix.vandermonde nodes)⁻¹ *ᵥ
      (fun i => ∑ j : Fin n, coefficients j * nodes i ^ j.val) =
      coefficients := by
  let V := Matrix.vandermonde nodes
  have hdet : V.det ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.mpr hdistinct
  have hunit : IsUnit V.det := isUnit_iff_ne_zero.mpr hdet
  have hsamples :
      (fun i => ∑ j : Fin n, coefficients j * nodes i ^ j.val) =
        V *ᵥ coefficients := by
    funext i
    simp [Matrix.mulVec, dotProduct, V, Matrix.vandermonde_apply, mul_comm]
  rw [hsamples]
  change V⁻¹ *ᵥ (V *ᵥ coefficients) = coefficients
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul V hunit,
    Matrix.one_mulVec]

private theorem getD_ofFn {α : Type}
    {n : ℕ} (f : Fin n → α) (i : Fin n) (fallback : α) :
    (List.ofFn f).getD i.val fallback = f i := by
  have hi : i.val < (List.ofFn f).length := by simp
  rw [List.getD_eq_getElem _ _ hi, List.getElem_ofFn]

/-- The standard interpolation nodes are the integers `0, ..., n-1`
inside a characteristic-zero field. Their descriptions have size
controlled by the sample count. -/
def consecutiveNodes (F : Type) [Field F] (n : ℕ) :
    Fin n → F :=
  fun i => i.val

theorem consecutiveNodes_injective
    (F : Type) [Field F] [CharZero F] (n : ℕ) :
    Function.Injective (consecutiveNodes F n) := by
  intro i j h
  apply Fin.ext
  exact Nat.cast_injective h

theorem consecutive_vandermonde_recover
    (F : Type) [Field F] [CharZero F]
    {n : ℕ} (coefficients : Fin n → F) :
    (Matrix.vandermonde (consecutiveNodes F n))⁻¹ *ᵥ
      (fun i => ∑ j : Fin n,
        coefficients j * (consecutiveNodes F n i) ^ j.val) =
      coefficients :=
  vandermonde_recover (consecutiveNodes F n) coefficients
    (consecutiveNodes_injective F n)

/-- Lagrange evaluation as a sum of explicit rational products. Unlike
the matrix inverse, this expression exposes the arithmetic operations
needed by a variable-size recovery machine. -/
theorem lagrange_eval_of_degree_lt
    (nodes : Fin n → F)
    (hnodes : Function.Injective nodes)
    (p : Polynomial F)
    (hdegree : p.degree < n)
    (point : F) :
    p.eval point =
      ∑ i : Fin n,
        p.eval (nodes i) *
          ∏ j ∈ (Finset.univ : Finset (Fin n)).erase i,
            (point - nodes j) / (nodes i - nodes j) := by
  classical
  have hpoly := Lagrange.eq_interpolate
    (s := (Finset.univ : Finset (Fin n)))
    (v := nodes) (f := p)
    (by simpa using (Set.injOn_univ.mpr hnodes))
    (by simpa using hdegree)
  conv_lhs => rw [hpoly]
  simp [Lagrange.interpolate_apply, Lagrange.basis,
    Lagrange.basisDivisor, Polynomial.eval_finsetSum,
    Polynomial.eval_prod, div_eq_mul_inv, mul_comm]

/-- An ordered finite-query reduction that extracts any selected coefficient
when the target value at query `i` is the polynomial evaluation at node `i`.
This record makes no machine-time assertion. -/
noncomputable def interpolationFiniteQuery
    {Source Target : Type}
    (nodes : Fin n → F)
    (hdistinct : Function.Injective nodes)
    (coefficients : Source → Fin n → F)
    (target : Target → F)
    (query : Source → Fin n → Target)
    (hquery : ∀ input i, target (query input i) =
      ∑ j : Fin n, coefficients input j * nodes i ^ j.val)
    (index : Fin n) :
    FiniteQuery (fun input => coefficients input index) target where
  queries input := List.ofFn (query input)
  recover _ answers :=
    ((Matrix.vandermonde nodes)⁻¹ *ᵥ
      (fun i : Fin n => answers.getD i.val 0)) index
  correct input := by
    have hanswers (i : Fin n) :
        ((List.ofFn (query input)).map target).getD i.val 0 =
          ∑ j : Fin n, coefficients input j * nodes i ^ j.val := by
      rw [List.map_ofFn]
      simpa using (getD_ofFn (target ∘ query input) i 0).trans (hquery input i)
    have heq :
        (fun i : Fin n =>
          ((List.ofFn (query input)).map target).getD i.val 0) =
        (fun i => ∑ j : Fin n,
          coefficients input j * nodes i ^ j.val) := by
      funext i
      exact hanswers i
    change ((Matrix.vandermonde nodes)⁻¹ *ᵥ
      (fun i : Fin n =>
        ((List.ofFn (query input)).map target).getD i.val 0)) index =
      coefficients input index
    rw [heq, vandermonde_recover nodes (coefficients input) hdistinct]

/-- Semantic interpolation when the polynomial degree and number of
queries depend on the source input. This is the shape needed for gadget
interpolation, where the degree grows with the number of replaced
vertices. Machine cost and answer size remain separate obligations. -/
noncomputable def variableInterpolationFiniteQuery
    {Source Target : Type}
    (sampleCount : Source → ℕ)
    (nodes : ∀ input : Source, Fin (sampleCount input) → F)
    (hdistinct : ∀ input, Function.Injective (nodes input))
    (coefficients : ∀ input : Source,
      Fin (sampleCount input) → F)
    (target : Target → F)
    (query : ∀ input : Source,
      Fin (sampleCount input) → Target)
    (hquery : ∀ input i, target (query input i) =
      ∑ j : Fin (sampleCount input),
        coefficients input j * (nodes input i) ^ j.val)
    (index : ∀ input : Source, Fin (sampleCount input)) :
    FiniteQuery
      (fun input => coefficients input (index input)) target where
  queries input := List.ofFn (query input)
  recover input answers :=
    ((Matrix.vandermonde (nodes input))⁻¹ *ᵥ
      (fun i : Fin (sampleCount input) =>
        answers.getD i.val 0)) (index input)
  correct input := by
    have hanswers (i : Fin (sampleCount input)) :
        ((List.ofFn (query input)).map target).getD i.val 0 =
          ∑ j : Fin (sampleCount input),
            coefficients input j * (nodes input i) ^ j.val := by
      rw [List.map_ofFn]
      simpa using
        (getD_ofFn (target ∘ query input) i 0).trans
          (hquery input i)
    have heq :
        (fun i : Fin (sampleCount input) =>
          ((List.ofFn (query input)).map target).getD i.val 0) =
        (fun i => ∑ j : Fin (sampleCount input),
          coefficients input j * (nodes input i) ^ j.val) := by
      funext i
      exact hanswers i
    change ((Matrix.vandermonde (nodes input))⁻¹ *ᵥ
      (fun i : Fin (sampleCount input) =>
        ((List.ofFn (query input)).map target).getD i.val 0))
          (index input) = coefficients input (index input)
    rw [heq,
      vandermonde_recover (nodes input)
        (coefficients input) (hdistinct input)]

/-- Semantic interpolation of the value at an arbitrary chosen point,
with sample count depending on the source input. This includes the
Potts specialization that asks for the value at edge weight `-1`.
Machine cost and legal target queries are supplied by applications. -/
noncomputable def variableEvaluationFiniteQuery
    {Source Target : Type}
    (sampleCount : Source → ℕ)
    (nodes : ∀ input : Source, Fin (sampleCount input) → F)
    (hdistinct : ∀ input, Function.Injective (nodes input))
    (coefficients : ∀ input : Source,
      Fin (sampleCount input) → F)
    (target : Target → F)
    (query : ∀ input : Source,
      Fin (sampleCount input) → Target)
    (hquery : ∀ input i, target (query input i) =
      ∑ j : Fin (sampleCount input),
        coefficients input j * (nodes input i) ^ j.val)
    (point : Source → F) :
    FiniteQuery
      (fun input =>
        ∑ j : Fin (sampleCount input),
          coefficients input j * (point input) ^ j.val)
      target where
  queries input := List.ofFn (query input)
  recover input answers :=
    ∑ j : Fin (sampleCount input),
      ((Matrix.vandermonde (nodes input))⁻¹ *ᵥ
        (fun i : Fin (sampleCount input) =>
          answers.getD i.val 0)) j *
          (point input) ^ j.val
  correct input := by
    have hanswers (i : Fin (sampleCount input)) :
        ((List.ofFn (query input)).map target).getD i.val 0 =
          ∑ j : Fin (sampleCount input),
            coefficients input j * (nodes input i) ^ j.val := by
      rw [List.map_ofFn]
      simpa using
        (getD_ofFn (target ∘ query input) i 0).trans
          (hquery input i)
    have heq :
        (fun i : Fin (sampleCount input) =>
          ((List.ofFn (query input)).map target).getD i.val 0) =
        (fun i => ∑ j : Fin (sampleCount input),
          coefficients input j * (nodes input i) ^ j.val) := by
      funext i
      exact hanswers i
    simp only [heq,
      vandermonde_recover (nodes input)
        (coefficients input) (hdistinct input)]

end Undec.Core.Holant.Reduction.Exact
