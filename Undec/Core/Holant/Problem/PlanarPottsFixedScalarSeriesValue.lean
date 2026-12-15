module

public import Undec.Core.Holant.Problem.PlanarPottsSeriesOutputPolynomial
public import Undec.Core.Holant.Problem.PlanarPottsSelectedGraphQuotient
public import Undec.Core.Holant.Problem.FiniteMultigraphGeneralStretchQuotient
public import Undec.Core.Holant.Problem.FiniteMultigraphSeriesDiagonalFibers
public import Undec.Core.Holant.Problem.PlanarPottsFixedFieldPoint
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Fixed-scalar value of the public all-edge series writer

The public selected-component quotient and indexed-gap count give an
exact Fortuin–Kasteleyn identity for every subdivided edge occurrence.
This includes loops and bridges. The identity is formulated over a
commutative ring, before field division by the local path factor.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open EdgeOccurrenceGraph
open Polynomial

variable {K : Type*} [CommRing K]

/-- The scalar contribution of one incompletely selected path with
`k+1` edges, summed over every proper edge subset. -/
noncomputable def pottsScalarIncompletePathWeight
    (q : ℕ) (v : K) (k : ℕ) : K :=
  ∑ choice ∈ (Finset.univ : Finset
      (Finset (Fin (k + 1)))).erase Finset.univ,
    (q : K) ^ (k - choice.card) * v ^ choice.card

namespace EdgeOccurrenceGraph

private theorem seriesStretch_componentCount_eq_incomplete
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]
    (graph : EdgeOccurrenceGraph V E) (k : ℕ)
    (selected : Finset (SeriesEdge E k)) :
    (graph.seriesStretch k).componentCount selected =
      graph.componentCount (fullPaths k selected) +
        seriesIncompleteExponent k selected := by
  have hcomponent := seriesStretch_componentCount graph k selected
  have hincomplete :=
    seriesIncompleteExponent_add_selected_card k selected
  omega

private theorem scalarFiberProduct
    {E : Type*} [Fintype E] [DecidableEq E]
    (q : ℕ) (v : K) (k : ℕ)
    (choices : E → Finset (Fin (k + 1))) :
    (∏ edge : E,
      (q : K) ^ (if choices edge = Finset.univ then 0
        else k - (choices edge).card) * v ^ (choices edge).card) =
      (v ^ (k + 1)) ^ (fullCoordinateSet choices).card *
        coordinateChoiceWeight
          (fun positions : Finset (Fin (k + 1)) =>
            (q : K) ^ (k - positions.card) * v ^ positions.card)
          choices := by
  classical
  have hfull :
      (∏ edge : E,
        if choices edge = Finset.univ then v ^ (k + 1) else 1) =
      (v ^ (k + 1)) ^ (fullCoordinateSet choices).card := by
    unfold fullCoordinateSet
    rw [Finset.prod_ite]
    simp
  calc
    (∏ edge : E,
      (q : K) ^ (if choices edge = Finset.univ then 0
        else k - (choices edge).card) * v ^ (choices edge).card) =
        ∏ edge : E,
          (if choices edge = Finset.univ then v ^ (k + 1) else 1) *
          (if choices edge = Finset.univ then 1 else
            (q : K) ^ (k - (choices edge).card) *
              v ^ (choices edge).card) := by
          apply Finset.prod_congr rfl
          intro edge _
          by_cases hchoice : choices edge = Finset.univ
          · simp [hchoice]
          · simp [hchoice]
    _ = (∏ edge : E,
          if choices edge = Finset.univ then v ^ (k + 1) else 1) *
        (∏ edge : E,
          if choices edge = Finset.univ then 1 else
            (q : K) ^ (k - (choices edge).card) *
              v ^ (choices edge).card) := by
            rw [Finset.prod_mul_distrib]
    _ = (v ^ (k + 1)) ^ (fullCoordinateSet choices).card *
          coordinateChoiceWeight
            (fun positions : Finset (Fin (k + 1)) =>
              (q : K) ^ (k - positions.card) * v ^ positions.card)
            choices := by rw [hfull]; rfl

/-- Exact fixed-scalar weight of one selected set of stretched path
edges, expressed as independent local path-fibre choices. -/
theorem seriesStretch_scalar_subset_weight
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]
    (graph : EdgeOccurrenceGraph V E) (q : ℕ) (v : K) (k : ℕ)
    (selected : Finset (SeriesEdge E k)) :
    (q : K) ^ (graph.seriesStretch k).componentCount selected *
      v ^ selected.card =
    (q : K) ^ graph.componentCount (fullPaths k selected) *
      (v ^ (k + 1)) ^ (fullPaths k selected).card *
        coordinateChoiceWeight
          (fun positions : Finset (Fin (k + 1)) =>
            (q : K) ^ (k - positions.card) * v ^ positions.card)
          (productSubsetFiber selected) := by
  classical
  let fibers := productSubsetFiber selected
  let full := fullPaths k selected
  have hc := seriesStretch_componentCount_eq_incomplete graph k selected
  have hgap :
      (q : K) ^ seriesIncompleteExponent k selected =
        ∏ edge : E,
          (q : K) ^ (if edge ∈ full then 0
            else k - (fibers edge).card) := by
    simp only [seriesIncompleteExponent, full, fibers]
    rw [Finset.prod_pow_eq_pow_sum]
  have hcard :
      v ^ selected.card =
        ∏ edge : E, v ^ (fibers edge).card := by
    rw [productSubsetFiber_card_sum]
    exact (Finset.prod_pow_eq_pow_sum Finset.univ
      (fun edge : E => (fibers edge).card) v).symm
  have hfull : fullCoordinateSet fibers = full :=
    fullCoordinateSet_productSubsetFiber_eq_fullPaths k selected
  have hmember (edge : E) : edge ∈ full ↔
      fibers edge = Finset.univ := by
    simpa only [full, fibers] using
      mem_fullPaths_iff_productSubsetFiber_univ k selected edge
  calc
    (q : K) ^ (graph.seriesStretch k).componentCount selected *
        v ^ selected.card =
      (q : K) ^ graph.componentCount full *
        ((q : K) ^ seriesIncompleteExponent k selected *
          v ^ selected.card) := by rw [hc, pow_add]; ring
    _ = (q : K) ^ graph.componentCount full *
        ((∏ edge : E,
          (q : K) ^ (if edge ∈ full then 0
            else k - (fibers edge).card)) *
          (∏ edge : E, v ^ (fibers edge).card)) := by
            rw [hgap, hcard]
    _ = (q : K) ^ graph.componentCount full *
        (∏ edge : E,
          (q : K) ^ (if edge ∈ full then 0
            else k - (fibers edge).card) * v ^ (fibers edge).card) := by
            rw [Finset.prod_mul_distrib]
    _ = (q : K) ^ graph.componentCount full *
        ((v ^ (k + 1)) ^ full.card *
          coordinateChoiceWeight
            (fun positions : Finset (Fin (k + 1)) =>
              (q : K) ^ (k - positions.card) * v ^ positions.card)
            fibers) := by
              have hproduct := scalarFiberProduct q v k fibers
              rw [hfull] at hproduct
              simp only [← hmember] at hproduct
              exact congrArg ((q : K) ^ graph.componentCount full * ·)
                hproduct
    _ = _ := by ring

/-- The selected-component sum of an all-edge series stretch,
regrouped by the original paths selected in full. -/
theorem seriesStretch_scalar_componentSum
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]
    (graph : EdgeOccurrenceGraph V E) (q : ℕ) (v : K) (k : ℕ) :
    (∑ selected : Finset (SeriesEdge E k),
      (q : K) ^ (graph.seriesStretch k).componentCount selected *
        v ^ selected.card) =
      ∑ full : Finset E,
        (q : K) ^ graph.componentCount full *
          (v ^ (k + 1)) ^ full.card *
            (pottsScalarIncompletePathWeight q v k) ^
              (Fintype.card E - full.card) := by
  classical
  let localWeight : Finset (Fin (k + 1)) → K :=
    fun positions =>
      (q : K) ^ (k - positions.card) * v ^ positions.card
  let fullWeight : Finset E → K :=
    fun full => (q : K) ^ graph.componentCount full *
      (v ^ (k + 1)) ^ full.card
  calc
    (∑ selected : Finset (SeriesEdge E k),
      (q : K) ^ (graph.seriesStretch k).componentCount selected *
        v ^ selected.card) =
      ∑ selected : Finset (SeriesEdge E k),
        fullWeight (fullPaths k selected) *
          coordinateChoiceWeight localWeight
            (productSubsetFiber selected) := by
              apply Finset.sum_congr rfl
              intro selected _
              exact seriesStretch_scalar_subset_weight graph q v k selected
    _ = ∑ choices : E → Finset (Fin (k + 1)),
          fullWeight (fullCoordinateSet choices) *
            coordinateChoiceWeight localWeight choices := by
              apply Fintype.sum_equiv
                (productSubsetFiberEquiv (E := E)
                  (P := Fin (k + 1)))
              intro selected
              rw [show
                (productSubsetFiberEquiv (E := E)
                  (P := Fin (k + 1))) selected =
                    productSubsetFiber selected by rfl]
              rw [fullCoordinateSet_productSubsetFiber_eq_fullPaths]
    _ = ∑ full : Finset E,
          fullWeight full *
            (∑ choice ∈ (Finset.univ : Finset
                (Finset (Fin (k + 1)))).erase Finset.univ,
              localWeight choice) ^ (Fintype.card E - full.card) :=
            sum_coordinateChoiceWeight_grouped localWeight fullWeight
    _ = ∑ full : Finset E,
          (q : K) ^ graph.componentCount full *
            (v ^ (k + 1)) ^ full.card *
              (pottsScalarIncompletePathWeight q v k) ^
                (Fintype.card E - full.card) := by
                  apply Finset.sum_congr rfl
                  intro full _
                  rfl

end EdgeOccurrenceGraph

/-- The official public all-edge series output has exactly the
abstract series graph's fixed-field FK sum. -/
theorem planarPottsQPointValue_seriesOutput_eq_componentSum
    (K : Type*) [CommRing K]
    (q : ℕ) (v : K) (input : PlanarPottsInput) (k : ℕ) :
    planarPottsQPointValue K q v
        (seriesSubdivideAllPlanarPottsInput input k) =
      ∑ selected : Finset (SeriesEdge
          (Fin (planarPottsSortedEdgeRepresentatives input.val).length) k),
        (q : K) ^
          ((planarPottsSortedOccurrenceGraph input).seriesStretch k).componentCount
            selected * v ^ selected.card := by
  unfold planarPottsQPointValue
  rw [planarPottsQPolynomial_seriesOutput_eq_graphComponentSum,
    Polynomial.eval₂_finsetSum]
  apply Finset.sum_congr rfl
  intro selected _
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C,
    Polynomial.eval₂_pow, Polynomial.eval₂_X]
  simp

/-- The corresponding sorted graph sum for the original public
input, used to identify the normalization's effective-weight value. -/
theorem planarPottsQPointValue_eq_sortedGraphComponentSum
    (K : Type*) [CommRing K]
    (q : ℕ) (v : K) (input : PlanarPottsInput) :
    planarPottsQPointValue K q v input =
      ∑ selected : Finset
          (Fin (planarPottsSortedEdgeRepresentatives input.val).length),
        (q : K) ^
          (planarPottsSortedOccurrenceGraph input).componentCount selected *
            v ^ selected.card := by
  unfold planarPottsQPointValue
  rw [planarPottsQPolynomial_eq_sortedGraphComponentSum,
    Polynomial.eval₂_finsetSum]
  apply Finset.sum_congr rfl
  intro selected _
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C,
    Polynomial.eval₂_pow, Polynomial.eval₂_X]
  simp

/-- Full public all-edge scalar series identity. Every original edge
occurrence, including a loop or bridge, is replaced by a path of
`k+1` edges. No division or nonzero assumption is required. -/
theorem planarPottsQPointValue_seriesOutput
    (K : Type*) [CommRing K]
    (q : ℕ) (v : K) (input : PlanarPottsInput) (k : ℕ) :
    planarPottsQPointValue K q v
        (seriesSubdivideAllPlanarPottsInput input k) =
      ∑ full : Finset
          (Fin (planarPottsSortedEdgeRepresentatives input.val).length),
        (q : K) ^
          (planarPottsSortedOccurrenceGraph input).componentCount full *
          (v ^ (k + 1)) ^ full.card *
            (pottsScalarIncompletePathWeight q v k) ^
              ((planarPottsSortedEdgeRepresentatives input.val).length -
                full.card) := by
  rw [planarPottsQPointValue_seriesOutput_eq_componentSum]
  simpa only [Fintype.card_fin] using
    (EdgeOccurrenceGraph.seriesStretch_scalar_componentSum
      (planarPottsSortedOccurrenceGraph input) q v k)

end Undec.Core.Holant.Problem
