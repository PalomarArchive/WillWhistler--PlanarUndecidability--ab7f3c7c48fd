module

public import Undec.Core.Holant.Statement.ResponseSize
public import Undec.Core.Holant.Reduction.Basic
public import Undec.Core.Holant.Complexity.TM2.Composition

/-!
# Planar oracle reductions as finite-query reductions

The challenge's truth-table reduction and the integrated `FiniteQuery`
currency have the same ordered-query correctness equation. This file
separates that semantic equation from the two machine witnesses and the
query-transcript bound. The response-transcript bound is derived from the
fixed-field output-size theorem.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Reduction.Exact

/-- The fixed-palette exact target function on valid planar inputs. -/
def planarHolantTarget {d : ℕ} (P : Presentation d) :
    PlaneInput P → P.K :=
  fun query => holant P.palette query.val

/-- A finite-query reduction to planar Holant with explicit TM2 machines
and one polynomial bound for its query transcript. -/
structure PlanarFiniteQuery {d : ℕ} (P : Presentation d)
    (source : List Bool → ℕ) extends
    FiniteQuery source (planarHolantTarget P) where
  queriesPolynomialTime : Nonempty
    (Turing.TM2ComputableInPolyTime encodeBits
      (encodeList (encodePlaneInput P)) queries)
  recoveryPolynomialTime : Nonempty
    (Turing.TM2ComputableInPolyTime (encodeRecoveryInput P)
      encodeNat (fun xy => recover xy.1 xy.2))
  queryLengthBound : ∃ bound : Polynomial ℕ, ∀ input : List Bool,
    (encodeList (encodePlaneInput P) (queries input)).length ≤
      bound.eval (encodeBits input).length

/-- Forget machine and length witnesses, retaining the semantic
finite-query reduction. -/
def TruthTableReduction.toFiniteQuery {d : ℕ} {P : Presentation d}
    {source : List Bool → ℕ} (reduction : TruthTableReduction P source) :
    FiniteQuery source (planarHolantTarget P) where
  queries := reduction.queries
  recover := fun input answers => reduction.recover (input, answers)
  correct := reduction.correct

/-- A challenge reduction supplies the finite-query record together with
the machine and size witnesses. -/
def TruthTableReduction.toPlanarFiniteQuery {d : ℕ}
    {P : Presentation d} {source : List Bool → ℕ}
    (reduction : TruthTableReduction P source) :
    PlanarFiniteQuery P source where
  toFiniteQuery := TruthTableReduction.toFiniteQuery reduction
  queriesPolynomialTime := reduction.queriesPolynomialTime
  recoveryPolynomialTime := reduction.recoveryPolynomialTime
  queryLengthBound := reduction.queryLengthBound

/-- The fixed-field answer-size theorem fills in the response-length
witness, so only the query bound needs to be given independently. -/
def PlanarFiniteQuery.toTruthTableReduction {d : ℕ}
    {P : Presentation d} {source : List Bool → ℕ}
    (reduction : PlanarFiniteQuery P source) :
    TruthTableReduction P source where
  queries := reduction.queries
  recover := fun xy => reduction.recover xy.1 xy.2
  queriesPolynomialTime := reduction.queriesPolynomialTime
  recoveryPolynomialTime := reduction.recoveryPolynomialTime
  queryLengthBound := reduction.queryLengthBound
  responseLengthBound :=
    P.responseLengthBound_of_queryLengthBound
      reduction.queries reduction.queryLengthBound
  correct := reduction.correct

/-- The source algorithm obtained by running an exact target evaluator on
each ordered query and then applying the reduction's recovery map. -/
def PlanarFiniteQuery.evaluateUsing {d : ℕ}
    {P : Presentation d} {source : List Bool → ℕ}
    (reduction : PlanarFiniteQuery P source)
    (evaluator : PlaneInput P → P.K) : List Bool → ℕ :=
  fun input => reduction.recover input
    ((reduction.queries input).map evaluator)

theorem PlanarFiniteQuery.evaluateUsing_eq_source {d : ℕ}
    {P : Presentation d} {source : List Bool → ℕ}
    (reduction : PlanarFiniteQuery P source)
    (evaluator : PlaneInput P → P.K)
    (hcorrect : ∀ query, evaluator query = planarHolantTarget P query) :
    reduction.evaluateUsing evaluator = source := by
  funext input
  unfold PlanarFiniteQuery.evaluateUsing
  have hmap : (reduction.queries input).map evaluator =
      (reduction.queries input).map (planarHolantTarget P) := by
    apply List.map_congr_left
    intro query _
    exact hcorrect query
  rw [hmap]
  exact reduction.correct input

/-- A polynomial-time solver for an encoded list of target queries can be
run after the query generator. The reduction's query-length certificate
supplies the intermediate size bound for the concrete TM2 composition
machine, even though the alphabets are not Boolean. -/
theorem PlanarFiniteQuery.answersPolynomialTime {d : ℕ}
    {P : Presentation d} {source : List Bool → ℕ}
    (reduction : PlanarFiniteQuery P source)
    (solveQueries : Nonempty
      (Turing.TM2ComputableInPolyTime
        (encodeList (encodePlaneInput P))
        (encodeList (encodeValue P))
        (fun queries : List (PlaneInput P) =>
          queries.map (planarHolantTarget P)))) :
    Nonempty
      (Turing.TM2ComputableInPolyTime encodeBits
        (encodeList (encodeValue P))
        (fun input : List Bool =>
          (reduction.queries input).map (planarHolantTarget P))) := by
  obtain ⟨bound, hbound⟩ := reduction.queryLengthBound
  simpa only [Function.comp_def] using
    (Undec.Core.Holant.Complexity.tm2Polytime_comp_of_output_length
      reduction.queriesPolynomialTime solveQueries bound hbound)

/-- #P-hardness can be stated equivalently using the integrated
finite-query semantic record plus its TM2 witnesses. -/
theorem isSharpPHard_iff_planarFiniteQuery {d : ℕ}
    (P : Presentation d) :
    IsSharpPHard P ↔
      ∀ problem : CountingProblem,
        Nonempty (PlanarFiniteQuery P problem.count) := by
  constructor
  · intro h problem
    obtain ⟨reduction⟩ := h problem
    exact ⟨TruthTableReduction.toPlanarFiniteQuery reduction⟩
  · intro h problem
    obtain ⟨reduction⟩ := h problem
    exact ⟨reduction.toTruthTableReduction⟩

end Undec.Core.Holant.Bridge
