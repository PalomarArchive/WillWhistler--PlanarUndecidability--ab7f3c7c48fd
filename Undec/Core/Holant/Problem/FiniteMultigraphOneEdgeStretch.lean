module

public import Undec.Core.Holant.Problem.FiniteMultigraphSeriesRank
public import Mathlib.Tactic.FinCases

/-!
# A one-edge series stretch, including a loop or a bridge

This is the bounded quotient calculation used to test the general
component-count proof. The edge has an arbitrary source and target,
which may coincide. It is split once, introducing one middle vertex.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.EdgeOccurrenceGraph

variable {V : Type*} [Fintype V]

def oneEdge (source target : V) : EdgeOccurrenceGraph V Unit where
  source := fun _ => source
  target := fun _ => target

private abbrev oneMiddle (V : Type*) := SeriesVertex V Unit 1
private abbrev onePathEdge := SeriesEdge Unit 1

private def firstEdge : onePathEdge := ((), 0)
private def lastEdge : onePathEdge := ((), 1)
private def middle : oneMiddle V := Sum.inr ((), 0)

/-- With no selected edge occurrences, the generated equivalence
relation is equality, so every vertex is its own component. -/
theorem componentCount_empty (graph : EdgeOccurrenceGraph V E)
    [Fintype E] :
    graph.componentCount ∅ = Fintype.card V := by
  classical
  have hrelation : ∀ x y : V,
      graph.selectedSetoid ∅ x y → x = y := by
    intro x y h
    induction h with
    | rel _ _ hstep =>
        rcases hstep with ⟨edge, hedge, _, _⟩
        simp at hedge
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  let equiv : Quotient (graph.selectedSetoid ∅) ≃ V :=
    { toFun := Quotient.lift id hrelation
      invFun := Quotient.mk _
      left_inv := by
        intro component
        induction component using Quotient.inductionOn with
        | _ vertex => rfl
      right_inv := by intro vertex; rfl }
  exact Fintype.card_congr equiv

omit [Fintype V] in
private theorem oneEdge_source_related (source target : V) :
    (oneEdge source target).selectedSetoid Finset.univ
      source target := by
  apply Relation.EqvGen.rel
  exact ⟨(), Finset.mem_univ _, rfl, rfl⟩

omit [Fintype V] in
private theorem oneStretch_first_related (source target : V) :
    ((oneEdge source target).seriesStretch 1).selectedSetoid
      Finset.univ (Sum.inl source) (middle (V := V)) := by
  apply Relation.EqvGen.rel
  exact ⟨firstEdge, Finset.mem_univ _, rfl, rfl⟩

omit [Fintype V] in
private theorem oneStretch_last_related (source target : V) :
    ((oneEdge source target).seriesStretch 1).selectedSetoid
      Finset.univ (middle (V := V)) (Sum.inl target) := by
  apply Relation.EqvGen.rel
  exact ⟨lastEdge, Finset.mem_univ _, rfl, rfl⟩

omit [Fintype V] in
private theorem oneStretch_first_singleton_related
    (source target : V) :
    ((oneEdge source target).seriesStretch 1).selectedSetoid
      {firstEdge} (Sum.inl source) (middle (V := V)) := by
  apply Relation.EqvGen.rel
  exact ⟨firstEdge, Finset.mem_singleton_self _, rfl, rfl⟩

omit [Fintype V] in
private theorem oneStretch_last_singleton_related
    (source target : V) :
    ((oneEdge source target).seriesStretch 1).selectedSetoid
      {lastEdge} (middle (V := V)) (Sum.inl target) := by
  apply Relation.EqvGen.rel
  exact ⟨lastEdge, Finset.mem_singleton_self _, rfl, rfl⟩

/-- Selecting only the first half of the stretched edge attaches the
middle vertex to the source; it does not merge original vertices. -/
private noncomputable def oneEdgeFirstHalfComponentEquiv
    (source target : V) :
    Quotient (((oneEdge source target).seriesStretch 1).selectedSetoid
      {firstEdge}) ≃ V := by
  classical
  let stretched := (oneEdge source target).seriesStretch 1
  let classify : oneMiddle V → V :=
    fun v => match v with
      | Sum.inl old => old
      | Sum.inr _ => source
  have hclassify : ∀ x y,
      stretched.selectedSetoid {firstEdge} x y →
        classify x = classify y := by
    intro x y h
    induction h with
    | rel x y hstep =>
        rcases hstep with ⟨edge, hedge, rfl, rfl⟩
        have hedge' : edge = firstEdge :=
          Finset.mem_singleton.mp hedge
        subst edge
        rfl
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  refine {
    toFun := Quotient.lift classify hclassify
    invFun := fun old => Quotient.mk _ (Sum.inl old)
    left_inv := ?_
    right_inv := ?_ }
  · intro component
    induction component using Quotient.inductionOn with
    | _ vertex =>
      cases vertex with
      | inl old => rfl
      | inr internal =>
        rcases internal with ⟨edgeUnit, index⟩
        cases edgeUnit
        fin_cases index
        dsimp [classify]
        exact Quotient.sound
          (oneStretch_first_singleton_related source target)
  · intro old
    rfl

private theorem oneEdgeFirstHalf_componentCount
    (source target : V) :
    ((oneEdge source target).seriesStretch 1).componentCount
      {firstEdge} = Fintype.card V := by
  classical
  exact Fintype.card_congr
    (oneEdgeFirstHalfComponentEquiv source target)

/-- Selecting only the last half attaches the middle vertex to the
target. This is symmetric to the first-half case, including loops. -/
private noncomputable def oneEdgeLastHalfComponentEquiv
    (source target : V) :
    Quotient (((oneEdge source target).seriesStretch 1).selectedSetoid
      {lastEdge}) ≃ V := by
  classical
  let stretched := (oneEdge source target).seriesStretch 1
  let classify : oneMiddle V → V :=
    fun v => match v with
      | Sum.inl old => old
      | Sum.inr _ => target
  have hclassify : ∀ x y,
      stretched.selectedSetoid {lastEdge} x y →
        classify x = classify y := by
    intro x y h
    induction h with
    | rel x y hstep =>
        rcases hstep with ⟨edge, hedge, rfl, rfl⟩
        have hedge' : edge = lastEdge :=
          Finset.mem_singleton.mp hedge
        subst edge
        rfl
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  refine {
    toFun := Quotient.lift classify hclassify
    invFun := fun old => Quotient.mk _ (Sum.inl old)
    left_inv := ?_
    right_inv := ?_ }
  · intro component
    induction component using Quotient.inductionOn with
    | _ vertex =>
      cases vertex with
      | inl old => rfl
      | inr internal =>
        rcases internal with ⟨edgeUnit, index⟩
        cases edgeUnit
        fin_cases index
        dsimp [classify]
        exact Quotient.sound
          (oneStretch_last_singleton_related source target).symm
  · intro old
    rfl

private theorem oneEdgeLastHalf_componentCount
    (source target : V) :
    ((oneEdge source target).seriesStretch 1).componentCount
      {lastEdge} = Fintype.card V := by
  classical
  exact Fintype.card_congr
    (oneEdgeLastHalfComponentEquiv source target)

theorem oneEdgeNoHalf_componentCount
    (source target : V) :
    ((oneEdge source target).seriesStretch 1).componentCount
      ∅ = Fintype.card V + 1 := by
  rw [componentCount_empty]
  simp [SeriesVertex, Fintype.card_sum, Fintype.card_prod]

private theorem onePathSelection_cases :
    ∀ selected : Finset onePathEdge,
      selected = ∅ ∨ selected = {firstEdge} ∨
        selected = {lastEdge} ∨ selected = Finset.univ := by
  intro selected
  classical
  by_cases hfirst : firstEdge ∈ selected
  · by_cases hlast : lastEdge ∈ selected
    · right; right; right
      apply Finset.eq_univ_of_forall
      intro edge
      rcases edge with ⟨edgeUnit, index⟩
      cases edgeUnit
      fin_cases index
      · exact hfirst
      · exact hlast
    · right; left
      ext edge
      rcases edge with ⟨edgeUnit, index⟩
      cases edgeUnit
      fin_cases index
      · simpa [firstEdge] using hfirst
      · simpa [firstEdge, lastEdge] using hlast
  · by_cases hlast : lastEdge ∈ selected
    · right; right; left
      ext edge
      rcases edge with ⟨edgeUnit, index⟩
      cases edgeUnit
      fin_cases index
      · simpa [firstEdge, lastEdge] using hfirst
      · simpa [lastEdge] using hlast
    · left
      ext edge
      rcases edge with ⟨edgeUnit, index⟩
      cases edgeUnit
      fin_cases index
      · simpa [firstEdge] using hfirst
      · simpa [lastEdge] using hlast

private theorem fullPaths_none :
    fullPaths (E := Unit) 1 (∅ : Finset onePathEdge) = ∅ := by
  simp [fullPaths]

private theorem fullPaths_first :
    fullPaths (E := Unit) 1 ({firstEdge} : Finset onePathEdge) = ∅ := by
  ext edge
  constructor
  · intro hedge
    have hlast := (mem_fullPaths_iff 1 {firstEdge} edge).mp hedge
      (1 : Fin 2)
    rcases edge with ⟨⟩
    simp [firstEdge] at hlast
  · intro hedge
    simp at hedge

private theorem fullPaths_last :
    fullPaths (E := Unit) 1 ({lastEdge} : Finset onePathEdge) = ∅ := by
  ext edge
  constructor
  · intro hedge
    have hfirst := (mem_fullPaths_iff 1 {lastEdge} edge).mp hedge
      (0 : Fin 2)
    rcases edge with ⟨⟩
    simp [lastEdge] at hfirst
  · intro hedge
    simp at hedge

private theorem fullPaths_both :
    fullPaths (E := Unit) 1 (Finset.univ : Finset onePathEdge) =
      Finset.univ := by
  simp [fullPaths]

/-- For a complete two-edge path, the stretched quotient has exactly
the original quotient classes, even when the original edge is a loop.
The middle vertex is identified with the source endpoint. -/
@[no_expose]
noncomputable def oneEdgeFullStretchComponentEquiv
    (source target : V) :
    Quotient (((oneEdge source target).seriesStretch 1).selectedSetoid
      Finset.univ) ≃
    Quotient ((oneEdge source target).selectedSetoid Finset.univ) := by
  classical
  let original := oneEdge source target
  let stretched := original.seriesStretch 1
  let classify : oneMiddle V →
      Quotient (original.selectedSetoid Finset.univ) :=
    fun v => match v with
      | Sum.inl old => Quotient.mk _ old
      | Sum.inr _ => Quotient.mk _ source
  have hclassify : ∀ x y,
      stretched.selectedSetoid Finset.univ x y →
        classify x = classify y := by
    intro x y h
    induction h with
    | rel x y hstep =>
        rcases hstep with ⟨edge, _, rfl, rfl⟩
        rcases edge with ⟨edgeUnit, index⟩
        cases edgeUnit
        fin_cases index
        · rfl
        · exact Quotient.sound (oneEdge_source_related source target)
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  let lift : V → Quotient (stretched.selectedSetoid Finset.univ) :=
    fun v => Quotient.mk _ (Sum.inl v)
  have hlift : ∀ x y,
      original.selectedSetoid Finset.univ x y →
        lift x = lift y := by
    intro x y h
    induction h with
    | rel x y hstep =>
        rcases hstep with ⟨edge, _, hx, hy⟩
        cases edge
        subst x
        subst y
        have hroute :
            stretched.selectedSetoid Finset.univ
              (Sum.inl source) (Sum.inl target) := by
          exact Relation.EqvGen.trans _ _ _
            (oneStretch_first_related source target)
            (oneStretch_last_related source target)
        exact Quotient.sound
          hroute
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  refine {
    toFun := Quotient.lift classify hclassify
    invFun := Quotient.lift lift hlift
    left_inv := ?_
    right_inv := ?_ }
  · intro component
    induction component using Quotient.inductionOn with
    | _ v =>
      cases v with
      | inl old => rfl
      | inr internal =>
        rcases internal with ⟨edgeUnit, index⟩
        cases edgeUnit
        fin_cases index
        dsimp [classify, lift]
        exact Quotient.sound
          (oneStretch_first_related source target)
  · intro component
    induction component using Quotient.inductionOn with
    | _ old => rfl

theorem oneEdgeFullStretch_componentCount
    (source target : V) :
    ((oneEdge source target).seriesStretch 1).componentCount
      Finset.univ =
    (oneEdge source target).componentCount Finset.univ := by
  classical
  exact Fintype.card_congr
    (oneEdgeFullStretchComponentEquiv source target)

/-- The complete component-count equation for one arbitrary edge
stretched to two edges. The source and target may coincide, so this
covers a loop. If they differ, the same proof covers a bridge in the
one-edge graph. All four selected-subset cases are included. -/
theorem oneEdgeOneSubdivision_componentCount
    (source target : V) (selected : Finset (SeriesEdge Unit 1)) :
    ((oneEdge source target).seriesStretch 1).componentCount
        selected + selected.card =
      (oneEdge source target).componentCount
          (fullPaths 1 selected) +
        1 * Fintype.card Unit + (fullPaths 1 selected).card := by
  rcases onePathSelection_cases selected with h | h | h | h
  · subst selected
    rw [fullPaths_none, oneEdgeNoHalf_componentCount,
      componentCount_empty]
    simp
  · subst selected
    rw [fullPaths_first, oneEdgeFirstHalf_componentCount,
      componentCount_empty]
    simp
  · subst selected
    rw [fullPaths_last, oneEdgeLastHalf_componentCount,
      componentCount_empty]
    simp
  · subst selected
    rw [fullPaths_both, oneEdgeFullStretch_componentCount]
    simp

/-- One-edge, one-subdivision instance of the desired rank law,
obtained from the proved component equation and the generic
component-to-rank arithmetic. -/
theorem oneEdgeOneSubdivision_graphicRank
    (source target : V) (selected : Finset (SeriesEdge Unit 1)) :
    ((oneEdge source target).seriesStretch 1).graphicRank selected =
      selected.card - (fullPaths 1 selected).card +
        (oneEdge source target).graphicRank
          (fullPaths 1 selected) := by
  exact seriesStretch_graphicRank_of_componentCount
    (oneEdge source target) 1 selected
    (oneEdgeOneSubdivision_componentCount source target selected)

end Undec.Core.Holant.Problem.EdgeOccurrenceGraph
