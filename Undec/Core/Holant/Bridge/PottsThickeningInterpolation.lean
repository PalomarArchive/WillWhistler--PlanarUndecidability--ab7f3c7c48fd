module

public import Undec.Core.Holant.Bridge.PottsThickeningNodeProgram
public import Undec.Core.Holant.Statement.LagrangeSamplePolynomialCorrect
public import Undec.Core.Holant.Problem.PlanarPottsParallelScalarAll
public import Undec.Core.Holant.Problem.PlanarPottsFixedScalarCurveUniqueness
public import Mathlib.Tactic

/-!
# Exact fixed-scalar interpolation through public parallel maps

The public all-edge map writer supplies semantic samples of the
original fixed-spin Potts polynomial at source-paid distinct nodes.
The fixed-presentation Lagrange machine reconstructs its coefficient
vector. This theorem uses the exact public maps and values; an encoded
standard-TM2 query writer and response parser are still required for
the finite-query reduction.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open scoped Classical
open Polynomial
open Undec.Core.Holant.Statement
open Undec.Core.Holant.Problem

/-- The costed node printer and Lagrange machine reconstruct the
fixed-spin Potts polynomial from the values of actual certified
parallel-thickened maps. The sample count is the public source-paid
word schedule, which exceeds the polynomial's edge degree. -/
theorem pottsThickeningSamples_recover_coefficients
    {d : ℕ} (P : Presentation d) (q : ℕ) (v : P.K)
    (hy0 : 1 + v ≠ 0)
    (hy : ¬ IsOfFinOrder (1 + v))
    (input : PlanarPottsInput) :
    let nodes := (pottsThickeningNodeProgram P v).run input
    let samples := List.ofFn (fun i : Fin nodes.length =>
      planarPottsQPointValue P.K q v
        (parallelThickenAllPlanarPottsInput input i.val))
    (P.lagrangeSamplePolynomialProgram.run (nodes, samples)) =
      List.ofFn (fun i : Fin nodes.length =>
        (pottsScalarCurvePolynomial (K := P.K) q input).coeff i.val) := by
  let nodes := (pottsThickeningNodeProgram P v).run input
  let samples := List.ofFn (fun i : Fin nodes.length =>
    planarPottsQPointValue P.K q v
      (parallelThickenAllPlanarPottsInput input i.val))
  let curve := pottsScalarCurvePolynomial (K := P.K) q input
  have hlength : nodes.length = planarPottsWordSampleCount input := by
    simp [nodes, pottsThickeningNodeProgram_run]
  have hnodup : nodes.Nodup :=
    pottsThickeningNodeProgram_nodup P v hy0 hy input
  have hdegree : curve.degree < nodes.length := by
    have hnat :=
      pottsScalarCurvePolynomial_natDegree_le (K := P.K) q input
    have hsample := planarPottsEdgeCount_lt_wordSampleCount input
    rw [hlength]
    exact (Polynomial.degree_le_natDegree).trans_lt
      (WithBot.coe_lt_coe.mpr (Nat.lt_of_le_of_lt hnat hsample))
  have hvalue (i : Fin nodes.length) :
      samples[i.val]?.getD 0 = curve.eval (nodes.get i) := by
    have hnode : nodes.get i = (1 + v) ^ (i.val + 1) - 1 := by
      simp [nodes, pottsThickeningNodeProgram_run]
    have hsampleEntry : samples[i.val]?.getD 0 =
        planarPottsQPointValue P.K q v
          (parallelThickenAllPlanarPottsInput input i.val) := by
      simp [samples]
    rw [hsampleEntry, hnode,
      planarPottsQPointValue_parallelThickenAll,
      pottsScalarCurvePolynomial_eval]
  have hsamples : samples =
      List.ofFn (fun i : Fin nodes.length => curve.eval (nodes.get i)) := by
    apply List.ext_getElem
    · simp [samples]
    · intro index hleft hright
      have hindex : index < nodes.length := by
        simpa [samples] using hleft
      let i : Fin nodes.length := ⟨index, hindex⟩
      have hi := hvalue i
      simpa [samples, i, hindex] using hi
  change P.lagrangeSamplePolynomialProgram.run
    (nodes, samples) =
      List.ofFn (fun i : Fin nodes.length => curve.coeff i.val)
  rw [hsamples]
  exact P.lagrangeSamplePolynomialProgram_eq_coefficients
    nodes curve hnodup hdegree

end Undec.Core.Holant.Bridge
