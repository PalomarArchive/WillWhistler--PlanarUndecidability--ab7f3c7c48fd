module

public import Undec.Core.Holant.Problem.FiniteMultigraphGraphicRankBounds
public import Mathlib.Tactic

/-!
# Rank increase at a bridge occurrence

Joining two distinct selected-edge components lowers the component
count by exactly one. A vertex isolated from every currently selected
edge therefore witnesses a rank increase when a nonloop incident edge
is inserted. Edge occurrences remain distinct, so parallel edges and
loops need no special representation.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.EdgeOccurrenceGraph

open scoped Classical

variable {V E : Type*}

/-- Joining two different classes of a finite setoid lowers the
quotient cardinality by exactly one. -/
theorem setoidComponentCount_plusEdge_add_one_of_unrelated
    [Fintype V] (background : Setoid V)
    (source target : V) (hunrelated : ¬ background source target) :
    setoidComponentCount
      (backgroundPlusEdgeSetoid background source target) + 1 =
        setoidComponentCount background := by
  classical
  let joined := backgroundPlusEdgeSetoid background source target
  let forward : Quotient background → Quotient joined := fun quotient =>
    Quotient.liftOn quotient (Quotient.mk joined) (by
      intro u v huv
      exact Quotient.sound
        (Relation.EqvGen.rel _ _ (Or.inl huv)))
  have hsurjective : Function.Surjective forward := by
    intro quotient
    induction quotient using Quotient.inductionOn with
    | _ vertex => exact ⟨Quotient.mk background vertex, rfl⟩
  have hnotInjective : ¬ Function.Injective forward := by
    intro hinjective
    have hjoined : forward (Quotient.mk background source) =
        forward (Quotient.mk background target) := by
      change Quotient.mk joined source = Quotient.mk joined target
      exact Quotient.sound
        (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, rfl⟩))
    exact hunrelated (Quotient.exact (hinjective hjoined))
  have hstrict := Fintype.card_lt_of_surjective_not_injective
    forward hsurjective hnotInjective
  have hreverse := setoidComponentCount_le_plusEdge_add_one
    background source target
  change Fintype.card (Quotient background) ≤
    Fintype.card (Quotient joined) + 1 at hreverse
  change Fintype.card (Quotient joined) <
    Fintype.card (Quotient background) at hstrict
  unfold setoidComponentCount
  change Fintype.card (Quotient joined) + 1 =
    Fintype.card (Quotient background)
  omega

/-- Inserting an edge between different old components raises its
graphic rank by exactly one. -/
theorem graphicRank_insert_eq_add_one_of_unrelated
    [Fintype V] [Fintype E] [DecidableEq E]
    (graph : EdgeOccurrenceGraph V E)
    (selected : Finset E) (edge : E)
    (hunrelated : ¬ (graph.selectedSetoid selected)
      (graph.source edge) (graph.target edge)) :
    graph.graphicRank (insert edge selected) =
      graph.graphicRank selected + 1 := by
  have hcount : graph.componentCount (insert edge selected) + 1 =
      graph.componentCount selected := by
    unfold componentCount
    rw [graph.selectedSetoid_insert]
    exact setoidComponentCount_plusEdge_add_one_of_unrelated
      (graph.selectedSetoid selected)
      (graph.source edge) (graph.target edge) hunrelated
  have hsmall := graph.componentCount_le_card selected
  have hlarge := graph.componentCount_le_card (insert edge selected)
  unfold graphicRank
  omega

/-- A vertex with no incident selected edge cannot be connected to
any different vertex by selected-edge paths. -/
theorem selectedSetoid_not_related_of_isolated
    [Fintype V] [Fintype E] [DecidableEq E]
    (graph : EdgeOccurrenceGraph V E)
    (selected : Finset E) (isolated other : V)
    (hincident : ∀ edge ∈ selected,
      graph.source edge ≠ isolated ∧
        graph.target edge ≠ isolated)
    (hother : other ≠ isolated) :
    ¬ (graph.selectedSetoid selected) isolated other := by
  intro hconnected
  have hstep : ∀ u v,
      graph.selectedStep selected u v →
        (u = isolated ↔ v = isolated) := by
    intro u v h
    obtain ⟨edge, hedge, rfl, rfl⟩ := h
    obtain ⟨hsource, htarget⟩ := hincident edge hedge
    simp [hsource, htarget]
  have hbarrier : ∀ u v,
      (graph.selectedSetoid selected) u v →
        (u = isolated ↔ v = isolated) := by
    intro u v h
    induction h with
    | rel u v h => exact hstep u v h
    | refl => exact Iff.rfl
    | symm u v _ ih => exact ih.symm
    | trans u v w _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact hother ((hbarrier isolated other hconnected).mp rfl)

/-- A unique nonloop edge at one vertex is a rank bridge in every
subset of the remaining named selected edges. -/
theorem graphicRank_insert_eq_add_one_of_degreeOne
    [Fintype V] [Fintype E] [DecidableEq E]
    (graph : EdgeOccurrenceGraph V E)
    (selected : Finset E) (edge : E) (leaf : V)
    (hends :
      (graph.source edge = leaf ∧ graph.target edge ≠ leaf) ∨
        (graph.target edge = leaf ∧ graph.source edge ≠ leaf))
    (hunique : ∀ other ∈ selected,
      graph.source other = leaf ∨ graph.target other = leaf →
        other = edge)
    (subset : Finset E) (hsubset : subset ⊆ selected.erase edge) :
    graph.graphicRank (insert edge subset) =
      graph.graphicRank subset + 1 := by
  have hincident : ∀ other ∈ subset,
      graph.source other ≠ leaf ∧ graph.target other ≠ leaf := by
    intro other hother
    have herase := hsubset hother
    have hselected : other ∈ selected :=
      Finset.mem_of_mem_erase herase
    have hne : other ≠ edge := (Finset.mem_erase.mp herase).1
    constructor
    · intro h
      exact hne (hunique other hselected (Or.inl h))
    · intro h
      exact hne (hunique other hselected (Or.inr h))
  have hunrelated : ¬ (graph.selectedSetoid subset)
      (graph.source edge) (graph.target edge) := by
    rcases hends with ⟨hsource, htarget⟩ | ⟨htarget, hsource⟩
    · rw [hsource]
      exact graph.selectedSetoid_not_related_of_isolated
        subset leaf (graph.target edge) hincident htarget
    · intro hrelation
      have hreverse : (graph.selectedSetoid subset)
          (graph.target edge) (graph.source edge) :=
        (graph.selectedSetoid subset).iseqv.symm hrelation
      rw [htarget] at hreverse
      exact graph.selectedSetoid_not_related_of_isolated
        subset leaf (graph.source edge) hincident hsource hreverse
  exact graph.graphicRank_insert_eq_add_one_of_unrelated
    subset edge hunrelated

end Undec.Core.Holant.Problem.EdgeOccurrenceGraph
