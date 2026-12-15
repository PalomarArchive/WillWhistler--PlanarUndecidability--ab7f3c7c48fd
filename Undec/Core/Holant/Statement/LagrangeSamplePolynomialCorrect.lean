module

public import Undec.Core.Holant.Statement.LagrangeSamplePolynomialProgram
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Tactic

/-!
# Correctness of point-sample polynomial interpolation

The standard-TM2 machine in the preceding module computes the
coefficients of the Lagrange interpolant. For distinct nodes and a
degree-bounded polynomial, exact point samples recover its ascending
coefficient vector. This is the interpolation bridge needed by the
fixed-scalar Potts reduction.
-/

@[expose] public section

namespace Undec.Core.Holant.Statement

open scoped Classical BigOperators
open Polynomial

variable {d : ℕ} (P : Presentation d)

/-- One output slot is the matching coefficient of the Lagrange
interpolant, even for a short sample list (missing entries are zero). -/
theorem Presentation.lagrangeSampleCoefficientProgram_eq_interpolate_coeff
    (nodes samples : List P.K) (k : Fin nodes.length) :
    P.lagrangeSampleCoefficientProgram.run
      ((nodes, samples), k.val) =
      (Lagrange.interpolate (Finset.univ : Finset (Fin nodes.length))
        nodes.get (fun i => samples[i.val]?.getD 0)).coeff k.val := by
  rw [P.lagrangeSampleCoefficientProgram_run,
    List.mapIdx_eq_ofFn, List.sum_ofFn]
  have hsum :
      (∑ i : Fin nodes.length,
        (P.lagrangeCoefficientRowProgram.run
          (i.val, nodes))[k.val]?.getD 0 *
          samples[i.val]?.getD 0) =
      ∑ i : Fin nodes.length,
        (Lagrange.basis Finset.univ nodes.get i).coeff k.val *
          samples[i.val]?.getD 0 := by
    apply Finset.sum_congr rfl
    intro i _
    have hlength := P.lagrangeCoefficientRowProgram_length nodes i
    rw [List.getElem?_eq_getElem (by rw [hlength]; exact k.isLt)]
    rw [P.lagrangeCoefficientRowProgram_getElem nodes i k]
    simp
  simpa only [List.getElem_ofFn] using
    (hsum.trans (by
      rw [Lagrange.interpolate_apply,
        Polynomial.finsetSum_coeff]
      simp_rw [Polynomial.coeff_C_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring))

/-- Exact values at distinct physical nodes recover every
coefficient of a degree-bounded field polynomial. -/
theorem Presentation.lagrangeSamplePolynomialProgram_eq_coefficients
    (nodes : List P.K) (polynomial : Polynomial P.K)
    (hnodes : nodes.Nodup)
    (hdegree : polynomial.degree < nodes.length) :
    P.lagrangeSamplePolynomialProgram.run
      (nodes, List.ofFn (fun i : Fin nodes.length =>
        polynomial.eval (nodes.get i))) =
      List.ofFn (fun k : Fin nodes.length => polynomial.coeff k.val) := by
  let samples := List.ofFn (fun i : Fin nodes.length =>
    polynomial.eval (nodes.get i))
  rw [P.lagrangeSamplePolynomialProgram_run]
  apply List.ext_getElem
  · simp
  · intro index hleft hright
    have hindex : index < nodes.length := by simpa using hleft
    let k : Fin nodes.length := ⟨index, hindex⟩
    have hnodeInjective : Function.Injective nodes.get :=
      List.nodup_iff_injective_get.mp hnodes
    have hinterp := Lagrange.eq_interpolate
      (s := (Finset.univ : Finset (Fin nodes.length)))
      (v := nodes.get) (f := polynomial)
      (by simpa using hnodeInjective)
      (by simpa using hdegree)
    have hcoeff := congrArg (fun p : Polynomial P.K =>
      p.coeff k.val) hinterp
    simp only [List.mapIdx_eq_ofFn, List.getElem_ofFn]
    change P.lagrangeSampleCoefficientProgram.run
      ((nodes, samples), k.val) = polynomial.coeff k.val
    rw [P.lagrangeSampleCoefficientProgram_eq_interpolate_coeff]
    have hsampleValues :
        (fun i : Fin nodes.length => samples[i.val]?.getD 0) =
          fun i => polynomial.eval (nodes.get i) := by
      funext i
      simp [samples]
    rw [hsampleValues]
    exact hcoeff.symm

end Undec.Core.Holant.Statement
