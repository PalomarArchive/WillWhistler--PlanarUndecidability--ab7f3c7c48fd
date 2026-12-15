module

public import Undec.Core.Holant.Problem.FiniteMultigraphIndexedGapLabels

/-!
# Selected intervals along a series-stretched edge

Path positions are `0, ..., k+1`. Position zero is the original
source, position `k+1` is the original target, and the others are
internal vertices. Selecting every edge position in an interval
connects its endpoint vertices in the stretched graph. This lemma is
the reachability input for the general indexed-gap quotient.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.EdgeOccurrenceGraph

variable {V E : Type*}

/-- Vertex at a numbered path position, including original endpoints. -/
def pathVertex (graph : EdgeOccurrenceGraph V E)
    (k : ℕ) (edge : E) (position : Fin (k + 2)) :
    SeriesVertex V E k :=
  if hZero : position.val = 0 then
    Sum.inl (graph.source edge)
  else if hLast : position.val = k + 1 then
    Sum.inl (graph.target edge)
  else
    Sum.inr (edge, ⟨position.val - 1, by omega⟩)

@[simp] theorem pathVertex_zero (graph : EdgeOccurrenceGraph V E)
    (k : ℕ) (edge : E) :
    pathVertex graph k edge 0 = Sum.inl (graph.source edge) := by
  simp [pathVertex]

@[simp] theorem pathVertex_last (graph : EdgeOccurrenceGraph V E)
    (k : ℕ) (edge : E) :
    pathVertex graph k edge
      (⟨k + 1, by omega⟩ : Fin (k + 2)) =
      Sum.inl (graph.target edge) := by
  simp [pathVertex]

@[simp] theorem pathVertex_internal
    (graph : EdgeOccurrenceGraph V E) (k : ℕ)
    (edge : E) (index : Fin k) :
    pathVertex graph k edge
      (⟨index.val + 1, by omega⟩ : Fin (k + 2)) =
      Sum.inr (edge, index) := by
  have hIndexNotLast : index.val ≠ k := by omega
  simp [pathVertex, hIndexNotLast]

theorem pathVertex_at_edge_source
    (graph : EdgeOccurrenceGraph V E) (k : ℕ) (edge : E)
    (index : Fin (k + 1)) :
    pathVertex graph k edge ⟨index.val, by omega⟩ =
      (graph.seriesStretch k).source (edge, index) := by
  by_cases hZero : index.val = 0
  · have hIndexZero : index = 0 := Fin.ext hZero
    simp [pathVertex, seriesStretch, hIndexZero]
  · have hNotLast : index.val ≠ k + 1 := by omega
    have hIndexNonzero : index ≠ 0 := by
      intro h
      exact hZero (congrArg Fin.val h)
    simp [pathVertex, seriesStretch, hZero, hNotLast, hIndexNonzero]

theorem pathVertex_at_edge_target
    (graph : EdgeOccurrenceGraph V E) (k : ℕ) (edge : E)
    (index : Fin (k + 1)) :
    pathVertex graph k edge ⟨index.val + 1, by omega⟩ =
      (graph.seriesStretch k).target (edge, index) := by
  by_cases hLast : index.val = k
  · simp [pathVertex, seriesStretch, hLast]
  · simp [pathVertex, seriesStretch, hLast]

/-- A selected replacement edge connects its two numbered path
positions. -/
theorem selected_path_edge_related
    (graph : EdgeOccurrenceGraph V E) (k : ℕ)
    (selected : Finset (SeriesEdge E k)) (edge : E)
    (index : Fin (k + 1))
    (hSelected : (edge, index) ∈ selected) :
    (graph.seriesStretch k).selectedSetoid selected
      (pathVertex graph k edge ⟨index.val, by omega⟩)
      (pathVertex graph k edge ⟨index.val + 1, by omega⟩) := by
  rw [pathVertex_at_edge_source, pathVertex_at_edge_target]
  apply Relation.EqvGen.rel
  exact ⟨(edge, index), hSelected, rfl, rfl⟩

/-- Every selected interval of replacement edges connects its
numbered endpoint vertices. The degenerate interval `a=b` is
reflexive; the theorem also applies when `k=0`. -/
theorem selected_path_segment_related
    (graph : EdgeOccurrenceGraph V E) (k : ℕ)
    (selected : Finset (SeriesEdge E k)) (edge : E)
    (a b : Fin (k + 2)) (hLe : a.val ≤ b.val)
    (hSelected : ∀ index : Fin (k + 1),
      a.val ≤ index.val → index.val < b.val →
        (edge, index) ∈ selected) :
    (graph.seriesStretch k).selectedSetoid selected
      (pathVertex graph k edge a)
      (pathVertex graph k edge b) := by
  have hAux : ∀ n : ℕ, ∀ right : Fin (k + 2),
      right.val = a.val + n →
      (∀ index : Fin (k + 1),
        a.val ≤ index.val → index.val < right.val →
          (edge, index) ∈ selected) →
      (graph.seriesStretch k).selectedSetoid selected
        (pathVertex graph k edge a)
        (pathVertex graph k edge right) := by
    intro n
    induction n with
    | zero =>
        intro right hRight _
        have hEq : a = right := Fin.ext (by omega)
        subst right
        exact Relation.EqvGen.refl _
    | succ n ih =>
        intro right hRight hEdges
        have hPrevBound : a.val + n < k + 2 := by omega
        let prev : Fin (k + 2) := ⟨a.val + n, hPrevBound⟩
        have hPrev : (graph.seriesStretch k).selectedSetoid selected
            (pathVertex graph k edge a)
            (pathVertex graph k edge prev) := by
          apply ih prev rfl
          intro index hLower hUpper
          apply hEdges index hLower
          dsimp [prev] at hUpper
          omega
        have hIndexBound : a.val + n < k + 1 := by omega
        let index : Fin (k + 1) := ⟨a.val + n, hIndexBound⟩
        have hOne : (edge, index) ∈ selected := by
          apply hEdges index
          · dsimp [index]
            omega
          · dsimp [index]
            omega
        have hRightFin :
            right = (⟨index.val + 1, by omega⟩ : Fin (k + 2)) :=
          Fin.ext (by dsimp [index]; omega)
        have hAdjacent :=
          selected_path_edge_related graph k selected edge index hOne
        have hAdjacent' : (graph.seriesStretch k).selectedSetoid selected
            (pathVertex graph k edge prev)
            (pathVertex graph k edge right) := by
          simpa only [hRightFin, prev, index] using hAdjacent
        exact Relation.EqvGen.trans _ _ _ hPrev hAdjacent'
  apply hAux (b.val - a.val) b
  · omega
  · exact hSelected

end Undec.Core.Holant.Problem.EdgeOccurrenceGraph
