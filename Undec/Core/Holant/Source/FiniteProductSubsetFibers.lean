module

public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Finite subsets of a product as per-coordinate subsets

A subset of named edge occurrences and path positions is exactly a
choice of position subset for each edge. The finite equivalence and
cardinality formula make the global diagonal series regrouping an
ordinary finite product of one-path sums.
-/

@[expose] public section

namespace Undec.Core.Holant.Source

variable {E P : Type*} [Fintype E] [DecidableEq E] [DecidableEq P]

def productSubsetFiber (selected : Finset (E × P)) (edge : E) : Finset P :=
  (selected.filter (fun pair => pair.1 = edge)).image Prod.snd

omit [Fintype E] in
theorem mem_productSubsetFiber_iff
    (selected : Finset (E × P)) (edge : E) (position : P) :
    position ∈ productSubsetFiber selected edge ↔
      (edge, position) ∈ selected := by
  constructor
  · intro hmember
    obtain ⟨⟨other, candidate⟩, hmem, hposition⟩ :=
      Finset.mem_image.mp hmember
    have h := (Finset.mem_filter.mp hmem)
    simp only at hposition
    cases hposition
    rcases h with ⟨hselected, hedge⟩
    exact hedge ▸ hselected
  · intro hselected
    exact Finset.mem_image.mpr
      ⟨(edge, position), Finset.mem_filter.mpr ⟨hselected, rfl⟩, rfl⟩

def productSubsetAssemble (fibers : E → Finset P) : Finset (E × P) :=
  Finset.univ.biUnion fun edge =>
    (fibers edge).image fun position => (edge, position)

theorem mem_productSubsetAssemble_iff
    (fibers : E → Finset P) (edge : E) (position : P) :
    (edge, position) ∈ productSubsetAssemble fibers ↔
      position ∈ fibers edge := by
  simp [productSubsetAssemble, Finset.mem_biUnion,
    Finset.mem_image]

def productSubsetFiberEquiv : Finset (E × P) ≃ (E → Finset P) where
  toFun := productSubsetFiber
  invFun := productSubsetAssemble
  left_inv := by
    intro selected
    ext ⟨edge, position⟩
    simp only [mem_productSubsetAssemble_iff,
      mem_productSubsetFiber_iff]
  right_inv := by
    intro fibers
    funext edge
    ext position
    simp only [mem_productSubsetFiber_iff,
      mem_productSubsetAssemble_iff]

theorem productSubsetFiber_card_sum (selected : Finset (E × P)) :
    selected.card = ∑ edge : E, (productSubsetFiber selected edge).card := by
  classical
  have hcard := Finset.card_eq_sum_card_fiberwise
    (s := selected) (t := (Finset.univ : Finset E))
    (f := Prod.fst) (by intro _ _; simp)
  rw [hcard]
  apply Finset.sum_congr rfl
  intro edge _
  exact (Finset.card_image_of_injOn (by
    intro first hfirst second hsecond hsame
    rcases first with ⟨firstEdge, firstPosition⟩
    rcases second with ⟨secondEdge, secondPosition⟩
    have hfirstEdge := (Finset.mem_filter.mp hfirst).2
    have hsecondEdge := (Finset.mem_filter.mp hsecond).2
    simp only at hsame
    apply Prod.ext
    · exact hfirstEdge.trans hsecondEdge.symm
    · exact hsame)).symm

end Undec.Core.Holant.Source
