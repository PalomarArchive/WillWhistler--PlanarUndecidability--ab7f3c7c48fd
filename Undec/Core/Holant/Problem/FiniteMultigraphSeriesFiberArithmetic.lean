module

public import Undec.Core.Holant.Problem.FiniteMultigraphSeriesFullRank
public import Undec.Core.Holant.Source.FiniteProductSubsetFibers

/-!
# Edge-fibre arithmetic for a selected series stretch

An original edge is in `fullPaths` exactly when its selected path-edge
fibre is the entire position set. Each incomplete fibre contributes
`k - |fibre|` to the local diagonal exponent. The summed identity
below connects this exponent to the already proved series-rank law.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.EdgeOccurrenceGraph

open Undec.Core.Holant.Source

variable {E : Type*} [Fintype E] [DecidableEq E]

theorem mem_fullPaths_iff_productSubsetFiber_univ
    (k : ℕ) (selected : Finset (SeriesEdge E k)) (edge : E) :
    edge ∈ fullPaths k selected ↔
      productSubsetFiber selected edge = Finset.univ := by
  rw [mem_fullPaths_iff]
  constructor
  · intro hfull
    ext position
    simp only [Finset.mem_univ, iff_true]
    exact (mem_productSubsetFiber_iff selected edge position).2
      (hfull position)
  · intro hfull position
    exact (mem_productSubsetFiber_iff selected edge position).1
      (hfull ▸ Finset.mem_univ position)

/-- Each incomplete path fibre has at most `k` selected edges. -/
theorem productSubsetFiber_card_le_of_not_full
    (k : ℕ) (selected : Finset (SeriesEdge E k)) (edge : E)
    (hnot : edge ∉ fullPaths k selected) :
    (productSubsetFiber selected edge).card ≤ k := by
  have hneq : productSubsetFiber selected edge ≠ Finset.univ :=
    mt (mem_fullPaths_iff_productSubsetFiber_univ k selected edge).2 hnot
  have hproper : productSubsetFiber selected edge ⊂ Finset.univ :=
    (Finset.ssubset_univ_iff).mpr hneq
  have hlt : (productSubsetFiber selected edge).card < k + 1 := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Finset.card_lt_card hproper
  omega

/-- The local gap exponent summed over incomplete original edges.
At full paths the local exponent is zero because the full fibre
contributes the dedicated `(X-1)` factor instead. -/
noncomputable def seriesIncompleteExponent
    (k : ℕ) (selected : Finset (SeriesEdge E k)) : ℕ :=
  ∑ edge : E,
    if edge ∈ fullPaths k selected then 0
    else k - (productSubsetFiber selected edge).card

/-- Numeric fibre identity underlying the global diagonal series
regrouping, valid for arbitrary selected path-edge sets. -/
theorem seriesIncompleteExponent_add_selected_card
    (k : ℕ) (selected : Finset (SeriesEdge E k)) :
    seriesIncompleteExponent k selected + selected.card =
      k * Fintype.card E + (fullPaths k selected).card := by
  classical
  have hlocal (edge : E) :
      (if edge ∈ fullPaths k selected then 0
        else k - (productSubsetFiber selected edge).card) +
          (productSubsetFiber selected edge).card =
        k + if edge ∈ fullPaths k selected then 1 else 0 := by
    by_cases hfull : edge ∈ fullPaths k selected
    · have hfiber :=
        (mem_fullPaths_iff_productSubsetFiber_univ k selected edge).mp hfull
      simp [hfull, hfiber]
    · have hcard := productSubsetFiber_card_le_of_not_full
        k selected edge hfull
      simp [hfull]
      omega
  calc
    seriesIncompleteExponent k selected + selected.card =
        (∑ edge : E,
          if edge ∈ fullPaths k selected then 0
          else k - (productSubsetFiber selected edge).card) +
        ∑ edge : E, (productSubsetFiber selected edge).card := by
          rw [productSubsetFiber_card_sum]
          rfl
    _ = ∑ edge : E,
        ((if edge ∈ fullPaths k selected then 0
          else k - (productSubsetFiber selected edge).card) +
          (productSubsetFiber selected edge).card) := by
          rw [Finset.sum_add_distrib]
    _ = ∑ edge : E,
        (k + if edge ∈ fullPaths k selected then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro edge _
          exact hlocal edge
    _ = k * Fintype.card E +
          (fullPaths k selected).card := by
          simp [Finset.sum_add_distrib,
            Nat.mul_comm]

end Undec.Core.Holant.Problem.EdgeOccurrenceGraph
