module

public import Undec.Core.Holant.Problem.PlanarPottsRadialE5WidthQuerySchedule
public import Undec.Core.Holant.Problem.PottsRationalPresentation
public import Undec.Core.Holant.Problem.TutteDiagonalCurveEncoding
public import Undec.Core.Holant.Statement.LagrangeSamplePolynomialCorrect
public import Mathlib.Tactic

/-!
# Exact diagonal interpolation at the E5 radial widths

For `q ≥ 4`, the points `1+(q-1)^k` are distinct. If a row of radial
coefficients obeys the selected-coefficient equation, division by its
nonzero power factor gives exact samples of a degree-bounded diagonal
polynomial. The existing fixed-presentation Lagrange program then
returns every ascending coefficient.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Problem.Potts
open Polynomial

/-- The diagonal Tutte evaluation point at positive radial width. -/
def radialE5DiagonalNode (q k : ℕ) : ℚ :=
  1 + ((q : ℚ) - 1) ^ k

/-- The ordered points at widths `1,...,2N+1`. -/
def radialE5DiagonalNodes (q N : ℕ) : List ℚ :=
  (List.range (2 * N + 1)).map
    (fun predecessor => radialE5DiagonalNode q (predecessor + 1))

private theorem radialE5_base_gt_one
    (q : ℕ) (hq : 4 ≤ q) : 1 < (q : ℚ) - 1 := by
  have hq' : (4 : ℚ) ≤ q := by exact_mod_cast hq
  linarith

theorem radialE5DiagonalNode_strictMono
    (q : ℕ) (hq : 4 ≤ q) :
    StrictMono (radialE5DiagonalNode q) := by
  intro first second hlt
  unfold radialE5DiagonalNode
  simpa only [add_comm] using
    (add_lt_add_left
      (pow_lt_pow_right₀ (radialE5_base_gt_one q hq) hlt) 1)

/-- Every source-paid radial width yields a different interpolation
point, including when the source has one edge. -/
theorem radialE5DiagonalNodes_nodup
    (q N : ℕ) (hq : 4 ≤ q) :
    (radialE5DiagonalNodes q N).Nodup := by
  unfold radialE5DiagonalNodes
  apply List.nodup_range.map
  intro first second heq
  exact Nat.add_right_cancel
    ((radialE5DiagonalNode_strictMono q hq).injective heq)

theorem radialE5DiagonalNodes_length (q N : ℕ) :
    (radialE5DiagonalNodes q N).length = 2 * N + 1 := by
  simp [radialE5DiagonalNodes]

/-- Any supplied radial row satisfying the selected-coefficient
equation yields all coefficients of a degree-bounded polynomial. The
row is indexed by width predecessor; the radial graph equation is the
explicit hypothesis `hraw`. -/
theorem radialE5DiagonalLagrange_of_coefficientEquation
    (q N : ℕ) (hq : 4 ≤ q)
    (polynomial : Polynomial ℚ)
    (hdegree : polynomial.natDegree ≤ 2 * N)
    (raw : ℕ → ℚ)
    (hraw : ∀ predecessor < 2 * N + 1,
      raw predecessor =
        ((q : ℚ) - (1 : ℚ)) ^ (predecessor + 1) *
          polynomial.eval
            (radialE5DiagonalNode q (predecessor + 1))) :
    (rationalPottsPresentation.lagrangeSamplePolynomialProgram.run
      (radialE5DiagonalNodes q N,
        (List.range (2 * N + 1)).map
          (fun predecessor =>
            (raw predecessor /
              ((q : ℚ) - (1 : ℚ)) ^ (predecessor + 1) : ℚ)))) =
      List.ofFn (fun index : Fin (radialE5DiagonalNodes q N).length =>
        polynomial.coeff index.val) := by
  let nodes := radialE5DiagonalNodes q N
  have hbase : (q : ℚ) - (1 : ℚ) ≠ 0 := by
    have h := radialE5_base_gt_one q hq
    linarith
  have hnormalized :
      (List.range (2 * N + 1)).map
          (fun predecessor =>
            (raw predecessor /
              ((q : ℚ) - (1 : ℚ)) ^ (predecessor + 1) : ℚ)) =
        nodes.map polynomial.eval := by
    unfold nodes radialE5DiagonalNodes
    rw [List.map_map]
    apply List.map_congr_left
    intro predecessor hpredecessor
    rw [hraw predecessor (List.mem_range.mp hpredecessor)]
    have hpow : ((q : ℚ) - (1 : ℚ)) ^ (predecessor + 1) ≠ 0 :=
      pow_ne_zero _ hbase
    simp [hpow]
  have hnodes : nodes.Nodup :=
    radialE5DiagonalNodes_nodup q N hq
  have hnodesLength : nodes.length = 2 * N + 1 :=
    radialE5DiagonalNodes_length q N
  have hsamples :
      nodes.map polynomial.eval =
        List.ofFn (fun index : Fin nodes.length =>
          polynomial.eval (nodes.get index)) := by
    apply List.ext_getElem
    · simp
    · intro index hleft hright
      simp [List.getElem_ofFn]
  have hdegree' : polynomial.degree < nodes.length :=
    (Polynomial.degree_le_natDegree).trans_lt
      (WithBot.coe_lt_coe.mpr (by omega :
        polynomial.natDegree < nodes.length))
  have h :=
    rationalPottsPresentation.lagrangeSamplePolynomialProgram_eq_coefficients
      nodes polynomial hnodes hdegree'
  change rationalPottsPresentation.lagrangeSamplePolynomialProgram.run
    (nodes,
      (List.range (2 * N + 1)).map
        (fun predecessor =>
          (raw predecessor /
            ((q : ℚ) - (1 : ℚ)) ^ (predecessor + 1) : ℚ))) =
      List.ofFn (fun index : Fin nodes.length =>
        polynomial.coeff index.val)
  exact (congrArg
    (fun samples : List ℚ =>
      rationalPottsPresentation.lagrangeSamplePolynomialProgram.run
        (nodes, samples))
    (hnormalized.trans hsamples)).trans h

/-- The rational image of the public diagonal rank polynomial has
degree at most twice the original edge count. -/
theorem radialE5PublicDiagonal_natDegree_le
    (source : PlanarPottsInput) :
    ((planarPottsDiagonalRankPolynomial source).map
      (Int.castRingHom ℚ)).natDegree ≤
        2 * source.val.edgeCount := by
  have hsource :=
    edgeOccurrenceDiagonalRankPolynomial_natDegree_le
      (planarPottsSortedOccurrenceGraph source)
  have hsource' :
      (planarPottsDiagonalRankPolynomial source).natDegree ≤
        2 * source.val.edgeCount := by
    rw [planarPottsDiagonalRankPolynomial_eq_sortedGraph]
    simpa [planarPottsSortedEdgeRepresentatives_length,
      planarPottsEdgeRepresentatives_card_eq_edgeCount
        source.val source.property.1] using hsource
  exact Polynomial.natDegree_map_le.trans hsource'

/-- A supplied selected-coefficient equation for the public source
map is enough to recover the complete rational diagonal coefficient
row. The degree bound and distinct nodes require no graph hypothesis
beyond the certified public plane input. -/
theorem radialE5PublicDiagonalLagrange_of_coefficientEquation
    (q : ℕ) (hq : 4 ≤ q) (source : PlanarPottsInput)
    (raw : ℕ → ℚ)
    (hraw : ∀ predecessor < 2 * source.val.edgeCount + 1,
      raw predecessor =
        ((q : ℚ) - (1 : ℚ)) ^ (predecessor + 1) *
          ((planarPottsDiagonalRankPolynomial source).map
            (Int.castRingHom ℚ)).eval
              (radialE5DiagonalNode q (predecessor + 1))) :
    (rationalPottsPresentation.lagrangeSamplePolynomialProgram.run
      (radialE5DiagonalNodes q source.val.edgeCount,
        (List.range (2 * source.val.edgeCount + 1)).map
          (fun predecessor =>
            (raw predecessor /
              ((q : ℚ) - (1 : ℚ)) ^ (predecessor + 1) : ℚ)))) =
      List.ofFn (fun index :
        Fin (radialE5DiagonalNodes q source.val.edgeCount).length =>
          ((planarPottsDiagonalRankPolynomial source).map
            (Int.castRingHom ℚ)).coeff index.val) := by
  exact radialE5DiagonalLagrange_of_coefficientEquation
    q source.val.edgeCount hq
    ((planarPottsDiagonalRankPolynomial source).map
      (Int.castRingHom ℚ))
    (radialE5PublicDiagonal_natDegree_le source) raw hraw

end Undec.Core.Holant.Problem
