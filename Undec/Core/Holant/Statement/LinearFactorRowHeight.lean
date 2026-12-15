module

public import Undec.Core.Holant.Statement.LinearFactorCoefficientStepProgram
public import Mathlib.Tactic

/-!
# Shared coordinate bounds for arbitrary coefficient-row folds

The standard framed-list fold accepts any initial coefficient row.
These bounds therefore apply to arbitrary rows, as required by the fold
host's intermediate-state contract, and specialize to `[1]` for the
Lagrange coefficient machine.
-/

@[expose] public section

namespace Undec.Core.Holant.Statement

open scoped Classical

/-- All rational coordinates appearing in an arbitrary finite field row. -/
noncomputable def Presentation.rowCoordinateValues {d : ℕ}
    (P : Presentation d) (row : List P.K) : Finset ℚ :=
  Finset.univ.image (fun pair :
    Fin row.length × Fin P.dimension =>
      P.coordinates (row.get pair.1) pair.2)

theorem Presentation.coordinate_mem_rowCoordinateValues {d : ℕ}
    (P : Presentation d) (row : List P.K)
    {value : P.K} (hvalue : value ∈ row)
    (i : Fin P.dimension) :
    P.coordinates value i ∈ P.rowCoordinateValues row := by
  classical
  obtain ⟨j, hj⟩ := List.mem_iff_get.mp hvalue
  subst value
  exact Finset.mem_image.mpr
    ⟨(j, i), Finset.mem_univ _, rfl⟩

/-- Every entry of a row fits the common denominator of all row
coordinates. -/
theorem Presentation.coordinateBound_rowEntries {d : ℕ}
    (P : Presentation d) (row : List P.K) :
    ∀ value ∈ row,
      P.CoordinateBound
        (commonDenominator (P.rowCoordinateValues row))
        (commonNumeratorBound (P.rowCoordinateValues row))
        value := by
  intro value hvalue
  refine ⟨commonDenominator_pos _, ?_⟩
  intro i
  let q := P.coordinates value i
  have hq := P.coordinate_mem_rowCoordinateValues row hvalue i
  exact ⟨commonNumerator (P.rowCoordinateValues row) q,
    (commonNumerator_eq _ hq).symm,
    commonNumerator_natAbs_le _ hq⟩

/-- An out-of-range indexed read contributes zero and still satisfies
the same shared coordinate bound. -/
theorem Presentation.coordinateBound_rowGetD {d : ℕ}
    (P : Presentation d) (row : List P.K)
    {D B : ℕ} (hD : 0 < D)
    (hrow : ∀ value ∈ row, P.CoordinateBound D B value)
    (k : ℕ) :
    P.CoordinateBound D B (row[k]?.getD 0) := by
  cases h : row[k]? with
  | none =>
      simpa only [h, Option.getD_none] using
        P.coordinateBound_zero D B hD
  | some value =>
      simpa only [h, Option.getD_some] using
        hrow value (List.mem_of_getElem? h)

/-- A single row recurrence step preserves one shared denominator for
all output coefficients. -/
theorem Presentation.coordinateBound_linearFactorRowStep {d : ℕ}
    (P : Presentation d) (node : P.K) (row : List P.K)
    {D B : ℕ} (hD : 0 < D)
    (hrow : ∀ value ∈ row, P.CoordinateBound D B value) :
    ∀ value ∈ linearFactorCoefficientStep node row,
      P.CoordinateBound
        (D * P.linearFactorDenominator node)
        (B * P.linearFactorNumerator node)
        value := by
  let F := P.linearFactorDenominator node
  let Bnode := commonNumeratorBound (P.coordinateValues node)
  let Cnum := commonNumeratorBound P.structureValues
  have hF := P.linearFactorDenominator_pos node
  have hterm (value : P.K)
      (hvalue : P.CoordinateBound D B value) :
      P.CoordinateBound (D * F)
        (P.dimension * P.dimension * Bnode * B * Cnum)
        (node * value) := by
    have h := (P.coordinateBound_self node).mul P hvalue
    simpa [F, Bnode, Cnum,
      Presentation.linearFactorDenominator,
      mul_assoc, mul_comm, mul_left_comm] using h
  have hstep (first second : P.K)
      (hfirst : P.CoordinateBound D B first)
      (hsecond : P.CoordinateBound D B second) :
      P.CoordinateBound (D * F)
        (B * P.linearFactorNumerator node)
        (first - node * second) := by
    have hscaled := hfirst.scaleDenominator P F hF
    have hproduct := hterm second hsecond
    have hresult := hscaled.subSameDenominator P hproduct
    simpa [F, Bnode, Cnum,
      Presentation.linearFactorNumerator,
      mul_add, mul_assoc, mul_comm, mul_left_comm]
      using hresult
  intro value hvalue
  simp only [linearFactorCoefficientStep, List.mem_cons] at hvalue
  rcases hvalue with hhead | htail
  · subst value
    simpa only [zero_sub] using
      hstep 0 (row[0]?.getD 0)
        (P.coordinateBound_zero D B hD)
        (P.coordinateBound_rowGetD row hD hrow 0)
  · rw [List.mapIdx_eq_ofFn] at htail
    obtain ⟨index, hindex⟩ := List.mem_ofFn.mp htail
    subst value
    exact hstep (row.get index)
      (row[index.val + 1]?.getD 0)
      (hrow _ (List.get_mem row index))
      (P.coordinateBound_rowGetD row hD hrow (index.val + 1))

/-- The common-bound invariant extends through a fold of arbitrary
input-dependent linear factors and arbitrary initial rows. -/
theorem Presentation.coordinateBound_linearFactorRowFold {d : ℕ}
    (P : Presentation d) (nodes : List P.K)
    (row : List P.K) {D B : ℕ} (hD : 0 < D)
    (hrow : ∀ value ∈ row, P.CoordinateBound D B value) :
    ∀ value ∈ nodes.foldl
        (fun state node => linearFactorCoefficientStep node state) row,
      P.CoordinateBound
        (D * (nodes.map P.linearFactorDenominator).prod)
        (B * (nodes.map P.linearFactorNumerator).prod)
        value := by
  induction nodes generalizing row D B with
  | nil => simpa using hrow
  | cons node nodes ih =>
      have hnext := P.coordinateBound_linearFactorRowStep
        node row hD hrow
      have hnextD := Nat.mul_pos hD
        (P.linearFactorDenominator_pos node)
      have htail := ih
        (linearFactorCoefficientStep node row)
        hnextD hnext
      simpa [List.foldl_cons, List.map_cons, List.prod_cons,
        mul_assoc, mul_comm, mul_left_comm] using htail

end Undec.Core.Holant.Statement
