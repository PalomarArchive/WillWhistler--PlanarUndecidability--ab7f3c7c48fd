module

public import Undec.Core.Holant.Problem.PlanarPottsSeriesSampleQueryList
public import Undec.Core.Holant.Bridge.PottsSeriesNodeProgram
public import Undec.Core.Holant.Statement.LagrangeSamplePolynomialCorrect
public import Undec.Core.Holant.Problem.PlanarPottsFixedScalarCurveUniqueness
public import Mathlib.Tactic

/-!
# Fixed-field coefficient recovery from public series query values

The public series query row carries a nonzero per-edge factor at each
sample. Dividing each answer by that factor yields evaluations of the
original fixed-spin Potts polynomial at the physically printed
distinct series nodes. This file proves the exact interpolation
equation. A costed factor-row printer and division program are kept
separate from this semantic comparison.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open scoped Classical
open Polynomial
open Undec.Core.Holant.Statement
open Undec.Core.Holant.Problem
open Undec.Core.Holant.Problem.Potts

/-- Public series answers, normalized by the explicit power of the
local path factor, reconstruct every coefficient of the original
fixed-spin Potts polynomial. -/
theorem pottsSeriesPublicQueries_recover_coefficients
    {d : ℕ} (P : Presentation d) (q : ℕ) (v : P.K)
    (hq : (q : P.K) ≠ 0) (hv : v ≠ 0)
    (hx0 : 1 + (q : P.K) / v ≠ 0)
    (hx : ¬ IsOfFinOrder (1 + (q : P.K) / v))
    (input : PlanarPottsInput) :
    let nodes := (pottsSeriesNodeProgram P (q : P.K) v).run input
    let answers :=
      (seriesSampleQueryListProgram.run input).map
        (planarPottsQPointValue P.K q v)
    let normalized := List.ofFn (fun i : Fin nodes.length =>
      answers[i.val]?.getD 0 /
        (pottsScalarSeriesFactor (q : P.K) v (i.val + 1)) ^
          (planarPottsSortedEdgeRepresentatives input.val).length)
    P.lagrangeSamplePolynomialProgram.run (nodes, normalized) =
      List.ofFn (fun i : Fin nodes.length =>
        (pottsScalarCurvePolynomial (K := P.K) q input).coeff i.val) := by
  let nodes := (pottsSeriesNodeProgram P (q : P.K) v).run input
  let answers :=
    (seriesSampleQueryListProgram.run input).map
      (planarPottsQPointValue P.K q v)
  let normalized := List.ofFn (fun i : Fin nodes.length =>
    answers[i.val]?.getD 0 /
      (pottsScalarSeriesFactor (q : P.K) v (i.val + 1)) ^
        (planarPottsSortedEdgeRepresentatives input.val).length)
  let curve := pottsScalarCurvePolynomial (K := P.K) q input
  have hlength : nodes.length = planarPottsWordSampleCount input := by
    simp [nodes, pottsSeriesNodeProgram_run]
  have hnodup : nodes.Nodup :=
    pottsSeriesNodeProgram_nodup P (q : P.K) v
      hq hv hx0 hx input
  have hdegree : curve.degree < nodes.length := by
    have hnat :=
      pottsScalarCurvePolynomial_natDegree_le (K := P.K) q input
    have hsample := planarPottsEdgeCount_lt_wordSampleCount input
    rw [hlength]
    exact (Polynomial.degree_le_natDegree).trans_lt
      (WithBot.coe_lt_coe.mpr (Nat.lt_of_le_of_lt hnat hsample))
  have hvalue (i : Fin nodes.length) :
      normalized[i.val]?.getD 0 = curve.eval (nodes.get i) := by
    have hindex : i.val < planarPottsWordSampleCount input := by
      rw [← hlength]
      exact i.isLt
    have hanswer : answers[i.val]?.getD 0 =
        (pottsScalarSeriesFactor (q : P.K) v (i.val + 1)) ^
          (planarPottsSortedEdgeRepresentatives input.val).length *
            planarPottsQPointValue P.K q
              (pottsScalarSeriesWeight (q : P.K) v
                (i.val + 1)) input := by
      rw [show answers =
        List.ofFn (fun index : Fin
          (planarPottsWordSampleCount input) =>
          (pottsScalarSeriesFactor (q : P.K) v
            (index.val + 1)) ^
              (planarPottsSortedEdgeRepresentatives input.val).length *
                planarPottsQPointValue P.K q
                  (pottsScalarSeriesWeight (q : P.K) v
                    (index.val + 1)) input) from
          seriesSampleQueryList_values_normalized
            P.K q v input hq hv hx]
      simp [hindex]
    have hfactor : pottsScalarSeriesFactor (q : P.K) v
        (i.val + 1) ≠ 0 :=
      pottsScalarSeriesFactor_ne_zero_of_not_finite
        (q : P.K) v i.val hq hv hx
    have hnode : nodes.get i =
        pottsScalarSeriesWeight (q : P.K) v (i.val + 1) := by
      simp [nodes, pottsSeriesNodeProgram_run]
    have hnormalized : normalized[i.val]?.getD 0 =
        answers[i.val]?.getD 0 /
          (pottsScalarSeriesFactor (q : P.K) v (i.val + 1)) ^
            (planarPottsSortedEdgeRepresentatives input.val).length := by
      simp [normalized]
    rw [hnormalized, hanswer, hnode,
      pottsScalarCurvePolynomial_eval]
    simp [hfactor]
  have hsamples : normalized =
      List.ofFn (fun i : Fin nodes.length =>
        curve.eval (nodes.get i)) := by
    apply List.ext_getElem
    · simp [normalized]
    · intro index hleft hright
      have hindex : index < nodes.length := by
        simpa [normalized] using hleft
      let i : Fin nodes.length := ⟨index, hindex⟩
      have hi := hvalue i
      simpa [normalized, i, hindex] using hi
  change P.lagrangeSamplePolynomialProgram.run
    (nodes, normalized) =
      List.ofFn (fun i : Fin nodes.length => curve.coeff i.val)
  rw [hsamples]
  exact P.lagrangeSamplePolynomialProgram_eq_coefficients
    nodes curve hnodup hdegree

end Undec.Core.Holant.Bridge
