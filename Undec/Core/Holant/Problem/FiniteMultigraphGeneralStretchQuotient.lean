module

public import Undec.Core.Holant.Problem.FiniteMultigraphGapCuts

/-!
# Indexed-gap component quotient for a general series stretch

The target of the quotient map consists of components of the
original graph using only complete replacement paths, together with
one label for each detached run between missing path edges.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.EdgeOccurrenceGraph

variable {V E : Type*} [Fintype E]

private noncomputable abbrev missingFor {k : ℕ}
    (selected : Finset (SeriesEdge E k)) (edge : E) :
    Finset (Fin (k + 1)) :=
  missingPathEdges (selectedPathEdges selected edge)

omit [Fintype E] in
private theorem mem_missingFor_iff {k : ℕ}
    (selected : Finset (SeriesEdge E k)) (edge : E)
    (index : Fin (k + 1)) :
    index ∈ missingFor selected edge ↔
      (edge, index) ∉ selected := by
  classical
  simp [missingFor, missingPathEdges,
    mem_selectedPathEdges_iff]

private noncomputable def localToGlobalGap
    {k : ℕ} (selected : Finset (SeriesEdge E k))
    (edge : E) (Q : Type*) :
    Q ⊕ ↥(nonFirstMissing (missingFor selected edge)) →
      Q ⊕ ↥(detachedGapLabels selected) :=
  fun answer => match answer with
    | Sum.inl old => Sum.inl old
    | Sum.inr right =>
      Sum.inr ⟨(edge, right.val),
        (mem_detachedGapLabels_iff selected edge right.val).mpr
          right.property⟩

private noncomputable def classifyPathPosition
    (graph : EdgeOccurrenceGraph V E) (k : ℕ)
    (selected : Finset (SeriesEdge E k)) (edge : E)
    (cut : ℕ) :
    Quotient (graph.selectedSetoid (fullPaths k selected)) ⊕
      ↥(detachedGapLabels selected) :=
  localToGlobalGap selected edge _
    (classifyCut (missingFor selected edge)
      (Quotient.mk _ (graph.source edge))
      (Quotient.mk _ (graph.target edge)) cut)

/-- Vertex-level classifier used to descend to the stretched
component quotient. -/
private noncomputable def classifyStretchedVertex
    (graph : EdgeOccurrenceGraph V E) (k : ℕ)
    (selected : Finset (SeriesEdge E k)) :
    SeriesVertex V E k →
      Quotient (graph.selectedSetoid (fullPaths k selected)) ⊕
        ↥(detachedGapLabels selected)
  | Sum.inl old => Sum.inl (Quotient.mk _ old)
  | Sum.inr (edge, internal) =>
      classifyPathPosition graph k selected edge (internal.val + 1)

private theorem classifyPathPosition_zero
    (graph : EdgeOccurrenceGraph V E) (k : ℕ)
    (selected : Finset (SeriesEdge E k)) (edge : E) :
    classifyPathPosition graph k selected edge 0 =
      Sum.inl (Quotient.mk _ (graph.source edge)) := by
  have hNoBefore : ¬hasMissingBefore (missingFor selected edge) 0 := by
    rintro ⟨index, _, hLt⟩
    omega
  simp [classifyPathPosition, classifyCut,
    localToGlobalGap, hNoBefore]

private theorem classifyPathPosition_last
    (graph : EdgeOccurrenceGraph V E) (k : ℕ)
    (selected : Finset (SeriesEdge E k)) (edge : E) :
    classifyPathPosition graph k selected edge (k + 1) =
      Sum.inl (Quotient.mk _ (graph.target edge)) := by
  have hNoAfter : ¬hasMissingAfter
      (missingFor selected edge) (k + 1) := by
    rintro ⟨index, _, hGe⟩
    omega
  by_cases hBefore : hasMissingBefore
      (missingFor selected edge) (k + 1)
  · simp [classifyPathPosition, classifyCut,
      localToGlobalGap, hBefore, hNoAfter]
  · have hFull : edge ∈ fullPaths k selected := by
      apply (mem_fullPaths_iff k selected edge).mpr
      intro index
      by_contra hMissing
      apply hBefore
      exact ⟨index,
        (mem_missingFor_iff selected edge index).mpr hMissing,
        by omega⟩
    have hRelated : graph.selectedSetoid (fullPaths k selected)
        (graph.source edge) (graph.target edge) := by
      apply Relation.EqvGen.rel
      exact ⟨edge, hFull, rfl, rfl⟩
    simpa [classifyPathPosition, classifyCut,
      localToGlobalGap, hBefore] using
      (congrArg
        (fun component : Quotient
          (graph.selectedSetoid (fullPaths k selected)) =>
          (Sum.inl component :
            Quotient (graph.selectedSetoid (fullPaths k selected)) ⊕
              ↥(detachedGapLabels selected)))
        (Quotient.sound hRelated))

private theorem classifyStretchedVertex_pathVertex
    (graph : EdgeOccurrenceGraph V E) (k : ℕ)
    (selected : Finset (SeriesEdge E k)) (edge : E)
    (position : Fin (k + 2)) :
    classifyStretchedVertex graph k selected
      (pathVertex graph k edge position) =
      classifyPathPosition graph k selected edge position.val := by
  by_cases hZero : position.val = 0
  · have hPosition : position = 0 := Fin.ext hZero
    subst position
    simpa [classifyStretchedVertex] using
      (classifyPathPosition_zero graph k selected edge).symm
  · by_cases hLast : position.val = k + 1
    · have hPosition : position =
          (⟨k + 1, by omega⟩ : Fin (k + 2)) := Fin.ext hLast
      rw [hPosition]
      simpa [classifyStretchedVertex] using
        (classifyPathPosition_last graph k selected edge).symm
    · have hInternalBound : position.val - 1 < k := by omega
      let internal : Fin k := ⟨position.val - 1, hInternalBound⟩
      have hPosition : position =
          (⟨internal.val + 1, by omega⟩ : Fin (k + 2)) :=
        Fin.ext (by dsimp [internal]; omega)
      rw [hPosition]
      simp [classifyStretchedVertex, pathVertex_internal]

private theorem classifyStretchedVertex_respects
    (graph : EdgeOccurrenceGraph V E) (k : ℕ)
    (selected : Finset (SeriesEdge E k)) :
    ∀ x y,
      (graph.seriesStretch k).selectedSetoid selected x y →
      classifyStretchedVertex graph k selected x =
        classifyStretchedVertex graph k selected y := by
  intro x y h
  induction h with
  | rel _ _ hStep =>
      obtain ⟨⟨edge, index⟩, hSelected, rfl, rfl⟩ := hStep
      have hNotMissing : index ∉ missingFor selected edge := by
        intro hMissing
        exact (mem_missingFor_iff selected edge index).mp hMissing
          hSelected
      let sourceClass : Quotient
          (graph.selectedSetoid (fullPaths k selected)) :=
        Quotient.mk _ (graph.source edge)
      let targetClass : Quotient
          (graph.selectedSetoid (fullPaths k selected)) :=
        Quotient.mk _ (graph.target edge)
      have hCut := classifyCut_succ_eq
        (missingFor selected edge) sourceClass targetClass
        index hNotMissing
      have hMapped := congrArg
        (localToGlobalGap selected edge
          (Quotient (graph.selectedSetoid (fullPaths k selected))))
        hCut
      change classifyPathPosition graph k selected edge index.val =
        classifyPathPosition graph k selected edge (index.val + 1)
        at hMapped
      calc
        classifyStretchedVertex graph k selected
            ((graph.seriesStretch k).source (edge, index)) =
            classifyPathPosition graph k selected edge index.val := by
          rw [← pathVertex_at_edge_source]
          exact classifyStretchedVertex_pathVertex
            graph k selected edge
              (⟨index.val, by omega⟩ : Fin (k + 2))
        _ = classifyPathPosition graph k selected edge
            (index.val + 1) := hMapped
        _ = classifyStretchedVertex graph k selected
            ((graph.seriesStretch k).target (edge, index)) := by
          rw [← pathVertex_at_edge_target]
          exact (classifyStretchedVertex_pathVertex
            graph k selected edge
              (⟨index.val + 1, by omega⟩ : Fin (k + 2))).symm
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Full-path equivalence classes on old vertices lift to the
stretched component quotient. -/
private theorem oldLift_respects
    (graph : EdgeOccurrenceGraph V E) (k : ℕ)
    (selected : Finset (SeriesEdge E k)) :
    ∀ u v,
      graph.selectedSetoid (fullPaths k selected) u v →
      (Quotient.mk _ (Sum.inl u) :
        Quotient ((graph.seriesStretch k).selectedSetoid selected)) =
      Quotient.mk _ (Sum.inl v) := by
  intro u v h
  induction h with
  | rel _ _ hStep =>
      obtain ⟨edge, hFull, rfl, rfl⟩ := hStep
      apply Quotient.sound
      have hSegment := selected_path_segment_related
        graph k selected edge
        (0 : Fin (k + 2))
        (⟨k + 1, by omega⟩ : Fin (k + 2))
        (by simp) (by
          intro index _ _
          exact (mem_fullPaths_iff k selected edge).mp hFull index)
      simpa using hSegment
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem gapLabel_cut_classifies
    (graph : EdgeOccurrenceGraph V E) (k : ℕ)
    (selected : Finset (SeriesEdge E k))
    (label : ↥(detachedGapLabels selected)) :
    classifyPathPosition graph k selected label.val.1
      label.val.2.val = Sum.inr label := by
  rcases label with ⟨⟨edge, right⟩, hLabel⟩
  have hLocal := (mem_detachedGapLabels_iff selected edge right).mp hLabel
  obtain ⟨hMissing, ⟨left, hLeft, hLt⟩⟩ :=
    (mem_nonFirstMissing_iff (missingFor selected edge) right).mp hLocal
  have hBefore : hasMissingBefore (missingFor selected edge) right.val :=
    ⟨left, hLeft, hLt⟩
  have hAfter : hasMissingAfter (missingFor selected edge) right.val :=
    ⟨right, hMissing, le_refl _⟩
  have hRightEq :
      rightMissing (missingFor selected edge) right.val hAfter =
        right := by
    have hCandidate : right ∈
        rightMissingCandidates (missingFor selected edge) right.val :=
      (mem_rightMissingCandidates_iff _ _ _).mpr
        ⟨hMissing, le_refl _⟩
    have hLe :=
      (rightMissingCandidates (missingFor selected edge) right.val).min'_le
        right hCandidate
    have hGe := (mem_rightMissingCandidates_iff _ _ _).mp
      (rightMissing_mem_candidates
        (missingFor selected edge) right.val hAfter)
    have hLe' :
        (rightMissing (missingFor selected edge) right.val hAfter).val ≤
          right.val := by
      exact hLe
    exact Fin.ext (Nat.le_antisymm hLe' hGe.2)
  simp [classifyPathPosition, classifyCut, localToGlobalGap,
    hBefore, hAfter, hRightEq]

/-- General indexed-gap decomposition of connected components for
any finite multigraph and any number `k` of internal vertices per
edge occurrence. -/
@[no_expose]
noncomputable def seriesStretchComponentEquiv
    (graph : EdgeOccurrenceGraph V E) (k : ℕ)
    (selected : Finset (SeriesEdge E k)) :
    Quotient ((graph.seriesStretch k).selectedSetoid selected) ≃
      Quotient (graph.selectedSetoid (fullPaths k selected)) ⊕
        ↥(detachedGapLabels selected) := by
  let classify := classifyStretchedVertex graph k selected
  let oldLift : V →
      Quotient ((graph.seriesStretch k).selectedSetoid selected) :=
    fun old => Quotient.mk _ (Sum.inl old)
  have hOldLift : ∀ u v,
      graph.selectedSetoid (fullPaths k selected) u v →
        oldLift u = oldLift v :=
    oldLift_respects graph k selected
  refine {
    toFun := Quotient.lift classify
      (classifyStretchedVertex_respects graph k selected)
    invFun := fun answer => match answer with
      | Sum.inl old => Quotient.lift oldLift hOldLift old
      | Sum.inr label => Quotient.mk _
          (pathVertex graph k label.val.1
            (⟨label.val.2.val, by omega⟩ : Fin (k + 2)))
    left_inv := ?_
    right_inv := ?_ }
  · intro component
    induction component using Quotient.inductionOn with
    | _ vertex =>
      cases vertex with
      | inl old => rfl
      | inr internal =>
        obtain ⟨edge, index⟩ := internal
        let cut := index.val + 1
        let missing := missingFor selected edge
        by_cases hBefore : hasMissingBefore missing cut
        · by_cases hAfter : hasMissingAfter missing cut
          · simp [classify, classifyStretchedVertex,
              classifyPathPosition, classifyCut, localToGlobalGap,
              missing, cut, hBefore, hAfter]
            have hCandidate := rightMissing_mem_candidates
              missing cut hAfter
            have hLe :=
              (mem_rightMissingCandidates_iff missing cut _).mp
                hCandidate |>.2
            have hSegment := selected_path_segment_related
              graph k selected edge
              (⟨cut, by omega⟩ : Fin (k + 2))
              (⟨(rightMissing missing cut hAfter).val,
                by omega⟩ : Fin (k + 2))
              hLe (by
                intro pathIndex hLower hUpper
                have hNotMissing := selected_before_rightMissing
                  missing cut hAfter pathIndex hLower hUpper
                by_contra hNo
                exact hNotMissing
                  ((mem_missingFor_iff selected edge pathIndex).mpr
                    hNo))
            have hSegment' :
                (graph.seriesStretch k).selectedSetoid selected
                  (Sum.inr (edge, index))
                  (pathVertex graph k edge
                    (⟨(rightMissing missing cut hAfter).val,
                      by omega⟩ : Fin (k + 2))) := by
              simpa [cut, pathVertex_internal] using hSegment
            exact Quotient.sound hSegment'.symm
          · simp [classify, classifyStretchedVertex,
              classifyPathPosition, classifyCut, localToGlobalGap,
              missing, cut, hBefore, hAfter]
            have hSegment := selected_path_segment_related
              graph k selected edge
              (⟨cut, by omega⟩ : Fin (k + 2))
              (⟨k + 1, by omega⟩ : Fin (k + 2))
              (by
                change cut ≤ k + 1
                dsimp [cut]
                omega) (by
                intro pathIndex hLower _
                by_contra hNo
                apply hAfter
                exact ⟨pathIndex,
                  (mem_missingFor_iff selected edge pathIndex).mpr hNo,
                  hLower⟩)
            have hSegment' :
                (graph.seriesStretch k).selectedSetoid selected
                  (Sum.inr (edge, index))
                  (Sum.inl (graph.target edge)) := by
              simpa [cut, pathVertex_internal] using hSegment
            exact Quotient.sound hSegment'.symm
        · simp [classify, classifyStretchedVertex,
            classifyPathPosition, classifyCut, localToGlobalGap,
            missing, cut, hBefore]
          have hSegment := selected_path_segment_related
            graph k selected edge
            (0 : Fin (k + 2))
            (⟨cut, by omega⟩ : Fin (k + 2))
            (by simp) (by
              intro pathIndex _ hUpper
              by_contra hNo
              apply hBefore
              exact ⟨pathIndex,
                (mem_missingFor_iff selected edge pathIndex).mpr hNo,
                hUpper⟩)
          have hSegment' :
              (graph.seriesStretch k).selectedSetoid selected
                (Sum.inl (graph.source edge))
                (Sum.inr (edge, index)) := by
            simpa [cut, pathVertex_internal] using hSegment
          exact Quotient.sound hSegment'
  · intro answer
    cases answer with
    | inl component =>
      induction component using Quotient.inductionOn with
      | _ old => rfl
    | inr label =>
      have hClass := gapLabel_cut_classifies
        graph k selected label
      have hAt := classifyStretchedVertex_pathVertex graph k selected
        label.val.1
        (⟨label.val.2.val, by omega⟩ : Fin (k + 2))
      change classifyStretchedVertex graph k selected
          (pathVertex graph k label.val.1
            (⟨label.val.2.val, by omega⟩ : Fin (k + 2))) =
        Sum.inr label
      exact hAt.trans hClass

section Cardinal

variable [Fintype V]

/-- The stretched graph has one additional component for each
detached indexed gap. -/
theorem seriesStretch_componentCount_eq
    (graph : EdgeOccurrenceGraph V E) (k : ℕ)
    (selected : Finset (SeriesEdge E k)) :
    (graph.seriesStretch k).componentCount selected =
      graph.componentCount (fullPaths k selected) +
        (detachedGapLabels selected).card := by
  classical
  unfold componentCount
  rw [Fintype.card_congr
    (seriesStretchComponentEquiv graph k selected)]
  simp [Fintype.card_sum]

/-- Unconditional component equation for arbitrary series length,
loops, parallel edge occurrences, and isolated vertices. -/
theorem seriesStretch_componentCount
    (graph : EdgeOccurrenceGraph V E) (k : ℕ)
    (selected : Finset (SeriesEdge E k)) :
    (graph.seriesStretch k).componentCount selected + selected.card =
      graph.componentCount (fullPaths k selected) +
        k * Fintype.card E + (fullPaths k selected).card := by
  rw [seriesStretch_componentCount_eq]
  have hCount := detachedGapLabels_card_add_selected_card selected
  omega

/-- Unconditional graphic-rank identity for arbitrary series length. -/
theorem seriesStretch_graphicRank
    (graph : EdgeOccurrenceGraph V E) (k : ℕ)
    (selected : Finset (SeriesEdge E k)) :
    (graph.seriesStretch k).graphicRank selected =
      selected.card - (fullPaths k selected).card +
        graph.graphicRank (fullPaths k selected) :=
  seriesStretch_graphicRank_of_componentCount graph k selected
    (seriesStretch_componentCount graph k selected)

end Cardinal

end Undec.Core.Holant.Problem.EdgeOccurrenceGraph
