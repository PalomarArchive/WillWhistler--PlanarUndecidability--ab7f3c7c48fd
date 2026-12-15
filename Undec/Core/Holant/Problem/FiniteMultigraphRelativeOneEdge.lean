module

public import Undec.Core.Holant.Problem.FiniteMultigraphOneEdgeStretch

/-!
# One subdivided edge relative to existing vertex components

An existing selected-edge graph induces a setoid on its vertices.
Adjoining a new middle vertex and selecting either, both, or neither
half of a two-edge path changes its quotient in four controlled ways.
This is the local statement needed to induct the one-edge series law
over arbitrary edge occurrences.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.EdgeOccurrenceGraph

variable {V : Type*}

/-- One original-edge path over a pre-existing equivalence relation
on original vertices. Background related pairs remain available at
the left shore; the two path halves are optional generators. -/
inductive RelativeOneEdgeStep (background : Setoid V)
    (source target : V) (head tail : Prop) :
    (V ⊕ Unit) → (V ⊕ Unit) → Prop
  | old {u v : V} (h : background u v) :
      RelativeOneEdgeStep background source target head tail
        (Sum.inl u) (Sum.inl v)
  | first (h : head) :
      RelativeOneEdgeStep background source target head tail
        (Sum.inl source) (Sum.inr ())
  | last (h : tail) :
      RelativeOneEdgeStep background source target head tail
        (Sum.inr ()) (Sum.inl target)

/-- Components after adjoining the middle vertex and the selected
halves of a path, relative to the background component setoid. -/
def relativeOneEdgeSetoid (background : Setoid V)
    (source target : V) (head tail : Prop) : Setoid (V ⊕ Unit) :=
  Relation.EqvGen.setoid
    (RelativeOneEdgeStep background source target head tail)

/-- The same one-path generators before taking the background
equivalence closure. This makes the quotient calculation applicable
directly to an existing selected-edge graph. -/
inductive RelativeOneEdgeRawStep (raw : V → V → Prop)
    (source target : V) (head tail : Prop) :
    (V ⊕ Unit) → (V ⊕ Unit) → Prop
  | old {u v : V} (h : raw u v) :
      RelativeOneEdgeRawStep raw source target head tail
        (Sum.inl u) (Sum.inl v)
  | first (h : head) :
      RelativeOneEdgeRawStep raw source target head tail
        (Sum.inl source) (Sum.inr ())
  | last (h : tail) :
      RelativeOneEdgeRawStep raw source target head tail
        (Sum.inr ()) (Sum.inl target)

/-- Equivalence-closing the old graph before adjoining the path gives
the same connected components as closing all generators together. -/
theorem relativeOneEdge_generated_iff
    (raw : V → V → Prop) (source target : V) (head tail : Prop)
    (x y : V ⊕ Unit) :
    relativeOneEdgeSetoid (Relation.EqvGen.setoid raw)
      source target head tail x y ↔
      (Relation.EqvGen.setoid
        (RelativeOneEdgeRawStep raw source target head tail)) x y := by
  constructor
  · intro h
    induction h with
    | rel _ _ hstep =>
        cases hstep with
        | old hOld =>
            induction hOld with
            | rel u v hraw =>
                exact Relation.EqvGen.rel _ _
                  (RelativeOneEdgeRawStep.old hraw)
            | refl => exact Relation.EqvGen.refl _
            | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
            | trans _ _ _ _ _ ih₁ ih₂ =>
                exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
        | first hhead =>
            exact Relation.EqvGen.rel _ _
              (RelativeOneEdgeRawStep.first hhead)
        | last htail =>
            exact Relation.EqvGen.rel _ _
              (RelativeOneEdgeRawStep.last htail)
    | refl => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ =>
        exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  · intro h
    induction h with
    | rel _ _ hstep =>
        cases hstep with
        | old hraw =>
            exact Relation.EqvGen.rel _ _
              (RelativeOneEdgeStep.old
                (Relation.EqvGen.rel _ _ hraw))
        | first hhead =>
            exact Relation.EqvGen.rel _ _
              (RelativeOneEdgeStep.first hhead)
        | last htail =>
            exact Relation.EqvGen.rel _ _
              (RelativeOneEdgeStep.last htail)
    | refl => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ =>
        exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- Keep all old edge occurrences and adjoin a two-edge path with one
fresh middle vertex. Old edge occurrences may include loops and
parallel edges. -/
def appendOneSubdivision (graph : EdgeOccurrenceGraph V E)
    (source target : V) :
    EdgeOccurrenceGraph (V ⊕ Unit) (E ⊕ Fin 2) where
  source
    | Sum.inl old => Sum.inl (graph.source old)
    | Sum.inr half => if half = 0 then Sum.inl source else Sum.inr ()
  target
    | Sum.inl old => Sum.inl (graph.target old)
    | Sum.inr half => if half = 0 then Sum.inr () else Sum.inl target

/-- Select old edge occurrences and an arbitrary subset of the two
new path halves. -/
noncomputable def appendOneSubdivisionSelected (selected : Finset E)
    (halves : Finset (Fin 2)) : Finset (E ⊕ Fin 2) := by
  classical
  exact selected.image Sum.inl ∪ halves.image Sum.inr

/-- The graph's selected-edge generators agree with the raw relative
one-path generators. -/
theorem appendOneSubdivision_selectedStep_iff
    (graph : EdgeOccurrenceGraph V E) (source target : V)
    (selected : Finset E) (halves : Finset (Fin 2))
    (x y : V ⊕ Unit) :
    (graph.appendOneSubdivision source target).selectedStep
      (appendOneSubdivisionSelected selected halves) x y ↔
      RelativeOneEdgeRawStep (graph.selectedStep selected) source target
        ((0 : Fin 2) ∈ halves) ((1 : Fin 2) ∈ halves) x y := by
  classical
  constructor
  · rintro ⟨edge, hedge, rfl, rfl⟩
    change edge ∈ selected.image Sum.inl ∪ halves.image Sum.inr at hedge
    rcases Finset.mem_union.mp hedge with hOld | hHalf
    · obtain ⟨old, hSelected, rfl⟩ := Finset.mem_image.mp hOld
      exact RelativeOneEdgeRawStep.old
        ⟨old, hSelected, rfl, rfl⟩
    · obtain ⟨half, hSelected, rfl⟩ := Finset.mem_image.mp hHalf
      fin_cases half
      · simpa [appendOneSubdivision] using
          (RelativeOneEdgeRawStep.first hSelected :
            RelativeOneEdgeRawStep (graph.selectedStep selected)
              source target ((0 : Fin 2) ∈ halves)
              ((1 : Fin 2) ∈ halves)
              (Sum.inl source) (Sum.inr ()))
      · simpa [appendOneSubdivision] using
          (RelativeOneEdgeRawStep.last hSelected :
            RelativeOneEdgeRawStep (graph.selectedStep selected)
              source target ((0 : Fin 2) ∈ halves)
              ((1 : Fin 2) ∈ halves)
              (Sum.inr ()) (Sum.inl target))
  · intro h
    cases h with
    | old hOld =>
        obtain ⟨old, hSelected, rfl, rfl⟩ := hOld
        refine ⟨Sum.inl old, ?_, rfl, rfl⟩
        change Sum.inl old ∈ selected.image Sum.inl ∪ halves.image Sum.inr
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem Sum.inl hSelected)
    | first hHead =>
        refine ⟨Sum.inr 0, ?_, ?_, ?_⟩
        · change Sum.inr (0 : Fin 2) ∈
            selected.image Sum.inl ∪ halves.image Sum.inr
          exact Finset.mem_union_right _
            (Finset.mem_image_of_mem Sum.inr hHead)
        · simp [appendOneSubdivision]
        · simp [appendOneSubdivision]
    | last hTail =>
        refine ⟨Sum.inr 1, ?_, ?_, ?_⟩
        · change Sum.inr (1 : Fin 2) ∈
            selected.image Sum.inl ∪ halves.image Sum.inr
          exact Finset.mem_union_right _
            (Finset.mem_image_of_mem Sum.inr hTail)
        · simp [appendOneSubdivision]
        · simp [appendOneSubdivision]

/-- The concrete selected-edge graph has exactly the relative
one-path component relation. -/
theorem appendOneSubdivision_selectedSetoid_eq_relative
    (graph : EdgeOccurrenceGraph V E) (source target : V)
    (selected : Finset E) (halves : Finset (Fin 2)) :
    (graph.appendOneSubdivision source target).selectedSetoid
      (appendOneSubdivisionSelected selected halves) =
      relativeOneEdgeSetoid (graph.selectedSetoid selected)
        source target ((0 : Fin 2) ∈ halves) ((1 : Fin 2) ∈ halves) := by
  apply Setoid.ext
  intro x y
  constructor
  · intro h
    have hSub : Subrelation
        ((graph.appendOneSubdivision source target).selectedStep
          (appendOneSubdivisionSelected selected halves))
        (RelativeOneEdgeRawStep (graph.selectedStep selected)
          source target ((0 : Fin 2) ∈ halves)
          ((1 : Fin 2) ∈ halves)) := by
      intro a b hstep
      exact (appendOneSubdivision_selectedStep_iff
        graph source target selected halves a b).mp hstep
    have hRaw :
        (Relation.EqvGen.setoid
          (RelativeOneEdgeRawStep (graph.selectedStep selected)
            source target ((0 : Fin 2) ∈ halves)
            ((1 : Fin 2) ∈ halves))) x y :=
      (Relation.EqvGen.eqvGen_mono (fun _ _ hstep => hSub hstep)) x y h
    exact (relativeOneEdge_generated_iff
      (graph.selectedStep selected) source target _ _ x y).mpr hRaw
  · intro h
    have hSub : Subrelation
        (RelativeOneEdgeRawStep (graph.selectedStep selected)
          source target ((0 : Fin 2) ∈ halves)
          ((1 : Fin 2) ∈ halves))
        ((graph.appendOneSubdivision source target).selectedStep
          (appendOneSubdivisionSelected selected halves)) := by
      intro a b hstep
      exact (appendOneSubdivision_selectedStep_iff
        graph source target selected halves a b).mpr hstep
    have hRaw :
        (Relation.EqvGen.setoid
          (RelativeOneEdgeRawStep (graph.selectedStep selected)
            source target ((0 : Fin 2) ∈ halves)
            ((1 : Fin 2) ∈ halves))) x y :=
      (relativeOneEdge_generated_iff
        (graph.selectedStep selected) source target _ _ x y).mp h
    exact (Relation.EqvGen.eqvGen_mono (fun _ _ hstep => hSub hstep)) x y hRaw
/-- Background components after the complete new edge is added. -/
def backgroundPlusEdgeSetoid (background : Setoid V)
    (source target : V) : Setoid V :=
  Relation.EqvGen.setoid
    (fun u v => background u v ∨ (u = source ∧ v = target))

/-- Taking old-edge components first does not change the result of
adding one unsplit edge occurrence. -/
theorem backgroundPlusEdge_generated_iff
    (raw : V → V → Prop) (source target u v : V) :
    backgroundPlusEdgeSetoid (Relation.EqvGen.setoid raw)
      source target u v ↔
      (Relation.EqvGen.setoid
        (fun x y => raw x y ∨ (x = source ∧ y = target))) u v := by
  constructor
  · intro h
    induction h with
    | rel _ _ hstep =>
        rcases hstep with hOld | hNew
        · induction hOld with
          | rel x y hraw =>
              exact Relation.EqvGen.rel _ _ (Or.inl hraw)
          | refl => exact Relation.EqvGen.refl _
          | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
          | trans _ _ _ _ _ ih₁ ih₂ =>
              exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
        · exact Relation.EqvGen.rel _ _ (Or.inr hNew)
    | refl => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ =>
        exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  · intro h
    induction h with
    | rel _ _ hstep =>
        rcases hstep with hOld | hNew
        · exact Relation.EqvGen.rel _ _
            (Or.inl (Relation.EqvGen.rel _ _ hOld))
        · exact Relation.EqvGen.rel _ _ (Or.inr hNew)
    | refl => exact Relation.EqvGen.refl _
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ =>
        exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- Adjoin one unsplit edge occurrence to an existing multigraph. -/
def appendOneEdge (graph : EdgeOccurrenceGraph V E)
    (source target : V) : EdgeOccurrenceGraph V (E ⊕ Unit) where
  source
    | Sum.inl old => graph.source old
    | Sum.inr _ => source
  target
    | Sum.inl old => graph.target old
    | Sum.inr _ => target

noncomputable def appendOneEdgeSelected (selected : Finset E) :
    Finset (E ⊕ Unit) := by
  classical
  exact selected.image Sum.inl ∪ {Sum.inr ()}

theorem appendOneEdge_selectedStep_iff
    (graph : EdgeOccurrenceGraph V E) (source target : V)
    (selected : Finset E) (u v : V) :
    (graph.appendOneEdge source target).selectedStep
      (appendOneEdgeSelected selected) u v ↔
      graph.selectedStep selected u v ∨ (u = source ∧ v = target) := by
  classical
  constructor
  · rintro ⟨edge, hedge, rfl, rfl⟩
    change edge ∈ selected.image Sum.inl ∪ {Sum.inr ()} at hedge
    rcases Finset.mem_union.mp hedge with hOld | hNew
    · obtain ⟨old, hSelected, rfl⟩ := Finset.mem_image.mp hOld
      exact Or.inl ⟨old, hSelected, rfl, rfl⟩
    · have : edge = Sum.inr () := Finset.mem_singleton.mp hNew
      subst edge
      exact Or.inr ⟨rfl, rfl⟩
  · rintro (⟨old, hSelected, rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · refine ⟨Sum.inl old, ?_, rfl, rfl⟩
      change Sum.inl old ∈ selected.image Sum.inl ∪ {Sum.inr ()}
      exact Finset.mem_union_left _
        (Finset.mem_image_of_mem Sum.inl hSelected)
    · refine ⟨Sum.inr (), ?_, rfl, rfl⟩
      change Sum.inr () ∈ selected.image Sum.inl ∪ {Sum.inr ()}
      exact Finset.mem_union_right _ (Finset.mem_singleton_self _)

/-- The augmented original graph realizes the background-plus-edge
setoid used in the relative path calculation. -/
theorem appendOneEdge_selectedSetoid_eq_backgroundPlus
    (graph : EdgeOccurrenceGraph V E) (source target : V)
    (selected : Finset E) :
    (graph.appendOneEdge source target).selectedSetoid
      (appendOneEdgeSelected selected) =
      backgroundPlusEdgeSetoid (graph.selectedSetoid selected)
        source target := by
  apply Setoid.ext
  intro u v
  constructor
  · intro h
    have hSub : Subrelation
        ((graph.appendOneEdge source target).selectedStep
          (appendOneEdgeSelected selected))
        (fun x y => graph.selectedStep selected x y ∨
          (x = source ∧ y = target)) := by
      intro x y hstep
      exact (appendOneEdge_selectedStep_iff
        graph source target selected x y).mp hstep
    apply (backgroundPlusEdge_generated_iff
      (graph.selectedStep selected) source target u v).mpr
    exact (Relation.EqvGen.eqvGen_mono (fun _ _ hstep => hSub hstep)) u v h
  · intro h
    have hSub : Subrelation
        (fun x y => graph.selectedStep selected x y ∨
          (x = source ∧ y = target))
        ((graph.appendOneEdge source target).selectedStep
          (appendOneEdgeSelected selected)) := by
      intro x y hstep
      exact (appendOneEdge_selectedStep_iff
        graph source target selected x y).mpr hstep
    apply (Relation.EqvGen.eqvGen_mono (fun _ _ hstep => hSub hstep)) u v
    exact (backgroundPlusEdge_generated_iff
      (graph.selectedStep selected) source target u v).mp h

/-- A new edge between vertices already in the same background
component does not alter that component relation. This covers loops
by reflexivity. -/
theorem backgroundPlusEdgeSetoid_eq_of_related
    (background : Setoid V) (source target : V)
    (hrelated : background source target) :
    backgroundPlusEdgeSetoid background source target = background := by
  apply Setoid.ext
  intro u v
  constructor
  · intro h
    induction h with
    | rel u v hstep =>
        rcases hstep with hOld | ⟨hu, hv⟩
        · exact hOld
        · subst u
          subst v
          exact hrelated
    | refl => exact Setoid.refl _
    | symm _ _ _ ih => exact Setoid.symm ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact Setoid.trans ih₁ ih₂
  · intro h
    exact Relation.EqvGen.rel _ _ (Or.inl h)

private theorem relative_old {background : Setoid V}
    {source target u v : V} {head tail : Prop}
    (h : background u v) :
    relativeOneEdgeSetoid background source target head tail
      (Sum.inl u) (Sum.inl v) := by
  apply Relation.EqvGen.rel
  exact RelativeOneEdgeStep.old h

private theorem relative_first {background : Setoid V}
    {source target : V} {head tail : Prop} (h : head) :
    relativeOneEdgeSetoid background source target head tail
      (Sum.inl source) (Sum.inr ()) := by
  apply Relation.EqvGen.rel
  exact RelativeOneEdgeStep.first h

private theorem relative_last {background : Setoid V}
    {source target : V} {head tail : Prop} (h : tail) :
    relativeOneEdgeSetoid background source target head tail
      (Sum.inr ()) (Sum.inl target) := by
  apply Relation.EqvGen.rel
  exact RelativeOneEdgeStep.last h

/-- Selecting only the first half attaches the middle vertex to the
source component of the existing selected-edge graph. -/
@[no_expose]
noncomputable def relativeFirstHalfComponentEquiv
    (background : Setoid V) (source target : V) :
    Quotient (relativeOneEdgeSetoid background source target True False) ≃
      Quotient background := by
  let classify : V ⊕ Unit → Quotient background :=
    fun vertex => match vertex with
      | Sum.inl old => Quotient.mk _ old
      | Sum.inr _ => Quotient.mk _ source
  have hclassify : ∀ x y,
      relativeOneEdgeSetoid background source target True False x y →
        classify x = classify y := by
    intro x y h
    induction h with
    | rel _ _ hstep =>
        cases hstep with
        | old h => exact Quotient.sound h
        | first _ => rfl
        | last h => exact False.elim h
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  let lift : V → Quotient
      (relativeOneEdgeSetoid background source target True False) :=
    fun old => Quotient.mk _ (Sum.inl old)
  have hlift : ∀ u v, background u v → lift u = lift v := by
    intro u v h
    exact Quotient.sound (relative_old h)
  refine {
    toFun := Quotient.lift classify hclassify
    invFun := Quotient.lift lift hlift
    left_inv := ?_
    right_inv := ?_ }
  · intro component
    induction component using Quotient.inductionOn with
    | _ vertex =>
      cases vertex with
      | inl old => rfl
      | inr middleUnit =>
        cases middleUnit
        dsimp [classify, lift]
        exact Quotient.sound (relative_first (head := True)
          (tail := False) True.intro)
  · intro component
    induction component using Quotient.inductionOn with
    | _ old => rfl

/-- Selecting only the last half attaches the middle vertex to the
target component of the existing selected-edge graph. -/
@[no_expose]
noncomputable def relativeLastHalfComponentEquiv
    (background : Setoid V) (source target : V) :
    Quotient (relativeOneEdgeSetoid background source target False True) ≃
      Quotient background := by
  let classify : V ⊕ Unit → Quotient background :=
    fun vertex => match vertex with
      | Sum.inl old => Quotient.mk _ old
      | Sum.inr _ => Quotient.mk _ target
  have hclassify : ∀ x y,
      relativeOneEdgeSetoid background source target False True x y →
        classify x = classify y := by
    intro x y h
    induction h with
    | rel _ _ hstep =>
        cases hstep with
        | old h => exact Quotient.sound h
        | first h => exact False.elim h
        | last _ => rfl
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  let lift : V → Quotient
      (relativeOneEdgeSetoid background source target False True) :=
    fun old => Quotient.mk _ (Sum.inl old)
  have hlift : ∀ u v, background u v → lift u = lift v := by
    intro u v h
    exact Quotient.sound (relative_old h)
  refine {
    toFun := Quotient.lift classify hclassify
    invFun := Quotient.lift lift hlift
    left_inv := ?_
    right_inv := ?_ }
  · intro component
    induction component using Quotient.inductionOn with
    | _ vertex =>
      cases vertex with
      | inl old => rfl
      | inr middleUnit =>
        cases middleUnit
        dsimp [classify, lift]
        exact Quotient.sound (relative_last (head := False)
          (tail := True) True.intro).symm
  · intro component
    induction component using Quotient.inductionOn with
    | _ old => rfl

/-- Selecting both halves identifies the new middle vertex with the
source and has exactly the effect of adding the original source–target
edge to the background component relation. This remains true if the
source and target were already equivalent, or literally the same
vertex (a loop). -/
@[no_expose]
noncomputable def relativeFullPathComponentEquiv
    (background : Setoid V) (source target : V) :
    Quotient (relativeOneEdgeSetoid background source target True True) ≃
      Quotient (backgroundPlusEdgeSetoid background source target) := by
  let combined := backgroundPlusEdgeSetoid background source target
  let classify : V ⊕ Unit → Quotient combined :=
    fun vertex => match vertex with
      | Sum.inl old => Quotient.mk _ old
      | Sum.inr _ => Quotient.mk _ source
  have hclassify : ∀ x y,
      relativeOneEdgeSetoid background source target True True x y →
        classify x = classify y := by
    intro x y h
    induction h with
    | rel _ _ hstep =>
        cases hstep with
        | old h =>
            exact Quotient.sound
              (Relation.EqvGen.rel _ _ (Or.inl h))
        | first _ => rfl
        | last _ =>
            exact Quotient.sound
              (Relation.EqvGen.rel _ _
                (Or.inr ⟨rfl, rfl⟩))
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  let lift : V → Quotient
      (relativeOneEdgeSetoid background source target True True) :=
    fun old => Quotient.mk _ (Sum.inl old)
  have hlift : ∀ u v, combined u v → lift u = lift v := by
    intro u v h
    induction h with
    | rel u v hstep =>
        rcases hstep with hOld | ⟨hu, hv⟩
        · exact Quotient.sound (relative_old hOld)
        · subst u
          subst v
          have hroute :
              relativeOneEdgeSetoid background source target True True
                (Sum.inl source) (Sum.inl target) := by
            exact Relation.EqvGen.trans _ _ _
              (relative_first True.intro)
              (relative_last True.intro)
          exact Quotient.sound hroute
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
    | _ vertex =>
      cases vertex with
      | inl old => rfl
      | inr middleUnit =>
        cases middleUnit
        dsimp [classify, lift]
        exact Quotient.sound (relative_first (head := True)
          (tail := True) True.intro)
  · intro component
    induction component using Quotient.inductionOn with
    | _ old => rfl

/-- With neither half selected, the new middle vertex is precisely
one additional isolated component. -/
@[no_expose]
noncomputable def relativeNoHalfComponentEquiv
    (background : Setoid V) (source target : V) :
    Quotient (relativeOneEdgeSetoid background source target False False) ≃
      Quotient background ⊕ Unit := by
  let classify : V ⊕ Unit → Quotient background ⊕ Unit :=
    fun vertex => match vertex with
      | Sum.inl old => Sum.inl (Quotient.mk _ old)
      | Sum.inr _ => Sum.inr ()
  have hclassify : ∀ x y,
      relativeOneEdgeSetoid background source target False False x y →
        classify x = classify y := by
    intro x y h
    induction h with
    | rel _ _ hstep =>
        cases hstep with
        | old h => exact congrArg Sum.inl (Quotient.sound h)
        | first h => exact False.elim h
        | last h => exact False.elim h
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  let lift : V → Quotient
      (relativeOneEdgeSetoid background source target False False) :=
    fun old => Quotient.mk _ (Sum.inl old)
  have hlift : ∀ u v, background u v → lift u = lift v := by
    intro u v h
    exact Quotient.sound (relative_old h)
  refine {
    toFun := Quotient.lift classify hclassify
    invFun := fun answer => match answer with
      | Sum.inl old => Quotient.lift lift hlift old
      | Sum.inr _ => Quotient.mk _ (Sum.inr ())
    left_inv := ?_
    right_inv := ?_ }
  · intro component
    induction component using Quotient.inductionOn with
    | _ vertex =>
      cases vertex with
      | inl old => rfl
      | inr middleUnit =>
        cases middleUnit
        rfl
  · intro answer
    cases answer with
    | inl component =>
      induction component using Quotient.inductionOn with
      | _ old => rfl
    | inr middleUnit =>
      cases middleUnit
      rfl

section Cardinal

variable [Fintype V]

/-- Cardinality of the quotient of a finite carrier by a setoid. -/
noncomputable def setoidComponentCount {X : Type*} [Fintype X]
    (relation : Setoid X) : ℕ := by
  classical
  exact Fintype.card (Quotient relation)

/-- The concrete appended graph's component count is the relative
quotient count. -/
theorem appendOneSubdivision_componentCount [Fintype E]
    (graph : EdgeOccurrenceGraph V E) (source target : V)
    (selected : Finset E) (halves : Finset (Fin 2)) :
    (graph.appendOneSubdivision source target).componentCount
      (appendOneSubdivisionSelected selected halves) =
      setoidComponentCount
        (relativeOneEdgeSetoid (graph.selectedSetoid selected)
          source target ((0 : Fin 2) ∈ halves)
          ((1 : Fin 2) ∈ halves)) := by
  classical
  unfold componentCount setoidComponentCount
  rw [appendOneSubdivision_selectedSetoid_eq_relative]

theorem setoidComponentCount_selectedSetoid [Fintype E]
    (graph : EdgeOccurrenceGraph V E) (selected : Finset E) :
    setoidComponentCount (graph.selectedSetoid selected) =
      graph.componentCount selected := by
  rfl

theorem appendOneEdge_componentCount [Fintype E]
    (graph : EdgeOccurrenceGraph V E) (source target : V)
    (selected : Finset E) :
    (graph.appendOneEdge source target).componentCount
      (appendOneEdgeSelected selected) =
      setoidComponentCount
        (backgroundPlusEdgeSetoid (graph.selectedSetoid selected)
          source target) := by
  classical
  unfold componentCount setoidComponentCount
  rw [appendOneEdge_selectedSetoid_eq_backgroundPlus]

/-- No half-edge selected: exactly one new quotient class. -/
theorem relativeNoHalf_componentCount
    (background : Setoid V) (source target : V) :
    setoidComponentCount
      (relativeOneEdgeSetoid background source target False False) =
      setoidComponentCount background + 1 := by
  classical
  unfold setoidComponentCount
  rw [Fintype.card_congr (relativeNoHalfComponentEquiv background source target)]
  simp [Fintype.card_sum]

/-- One selected first half: the middle vertex joins the source
component without changing the number of classes. -/
theorem relativeFirstHalf_componentCount
    (background : Setoid V) (source target : V) :
    setoidComponentCount
      (relativeOneEdgeSetoid background source target True False) =
      setoidComponentCount background := by
  classical
  unfold setoidComponentCount
  exact Fintype.card_congr
    (relativeFirstHalfComponentEquiv background source target)

/-- One selected last half: the middle vertex joins the target
component without changing the number of classes. -/
theorem relativeLastHalf_componentCount
    (background : Setoid V) (source target : V) :
    setoidComponentCount
      (relativeOneEdgeSetoid background source target False True) =
      setoidComponentCount background := by
  classical
  unfold setoidComponentCount
  exact Fintype.card_congr
    (relativeLastHalfComponentEquiv background source target)

/-- Both halves selected: the effect on old components is exactly
that of adding the original edge. In particular this holds for loops
and already connected endpoints. -/
theorem relativeFullPath_componentCount
    (background : Setoid V) (source target : V) :
    setoidComponentCount
      (relativeOneEdgeSetoid background source target True True) =
      setoidComponentCount
        (backgroundPlusEdgeSetoid background source target) := by
  classical
  unfold setoidComponentCount
  exact Fintype.card_congr
    (relativeFullPathComponentEquiv background source target)

/-- Closing an edge within an existing component creates no new
identifications. In particular, this is the component law for a
subdivided loop. -/
theorem relativeFullPath_componentCount_of_related
    (background : Setoid V) (source target : V)
    (hrelated : background source target) :
    setoidComponentCount
      (relativeOneEdgeSetoid background source target True True) =
      setoidComponentCount background := by
  rw [relativeFullPath_componentCount,
    backgroundPlusEdgeSetoid_eq_of_related background source target hrelated]

theorem relativeLoopFullPath_componentCount
    (background : Setoid V) (vertex : V) :
    setoidComponentCount
      (relativeOneEdgeSetoid background vertex vertex True True) =
      setoidComponentCount background :=
  relativeFullPath_componentCount_of_related background vertex vertex
    (Setoid.refl vertex)

/-- Graph-level no-half case over arbitrary old selected edges. -/
theorem appendOneSubdivision_none_componentCount [Fintype E]
    (graph : EdgeOccurrenceGraph V E) (source target : V)
    (selected : Finset E) :
    (graph.appendOneSubdivision source target).componentCount
      (appendOneSubdivisionSelected selected ∅) =
      graph.componentCount selected + 1 := by
  rw [appendOneSubdivision_componentCount]
  simpa [setoidComponentCount_selectedSetoid] using
    relativeNoHalf_componentCount
      (graph.selectedSetoid selected) source target

/-- Graph-level first-half case over arbitrary old selected edges. -/
theorem appendOneSubdivision_first_componentCount [Fintype E]
    (graph : EdgeOccurrenceGraph V E) (source target : V)
    (selected : Finset E) :
    (graph.appendOneSubdivision source target).componentCount
      (appendOneSubdivisionSelected selected {0}) =
      graph.componentCount selected := by
  rw [appendOneSubdivision_componentCount]
  simpa [setoidComponentCount_selectedSetoid] using relativeFirstHalf_componentCount
    (graph.selectedSetoid selected) source target

/-- Graph-level last-half case over arbitrary old selected edges. -/
theorem appendOneSubdivision_last_componentCount [Fintype E]
    (graph : EdgeOccurrenceGraph V E) (source target : V)
    (selected : Finset E) :
    (graph.appendOneSubdivision source target).componentCount
      (appendOneSubdivisionSelected selected {1}) =
      graph.componentCount selected := by
  rw [appendOneSubdivision_componentCount]
  simpa [setoidComponentCount_selectedSetoid] using relativeLastHalf_componentCount
    (graph.selectedSetoid selected) source target

/-- Both new halves have the component effect of the unsplit new
edge, even if it is a loop or joins an existing component. -/
theorem appendOneSubdivision_both_componentCount [Fintype E]
    (graph : EdgeOccurrenceGraph V E) (source target : V)
    (selected : Finset E) :
    (graph.appendOneSubdivision source target).componentCount
      (appendOneSubdivisionSelected selected Finset.univ) =
      setoidComponentCount
        (backgroundPlusEdgeSetoid (graph.selectedSetoid selected)
          source target) := by
  rw [appendOneSubdivision_componentCount]
  simpa using relativeFullPath_componentCount
    (graph.selectedSetoid selected) source target

/-- Adding the complete two-half path has precisely the same
component count as adding its unsplit edge occurrence to the
background graph. -/
theorem appendOneSubdivision_both_eq_unsplit [Fintype E]
    (graph : EdgeOccurrenceGraph V E) (source target : V)
    (selected : Finset E) :
    (graph.appendOneSubdivision source target).componentCount
      (appendOneSubdivisionSelected selected Finset.univ) =
      (graph.appendOneEdge source target).componentCount
        (appendOneEdgeSelected selected) := by
  rw [appendOneSubdivision_both_componentCount,
    appendOneEdge_componentCount]

private theorem finTwoFinset_cases (halves : Finset (Fin 2)) :
    halves = ∅ ∨ halves = {0} ∨ halves = {1} ∨
      halves = Finset.univ := by
  classical
  by_cases hFirst : (0 : Fin 2) ∈ halves
  · by_cases hLast : (1 : Fin 2) ∈ halves
    · right
      right
      right
      ext index
      fin_cases index <;> simp [hFirst, hLast]
    · right
      left
      ext index
      fin_cases index <;> simp [hFirst, hLast]
  · by_cases hLast : (1 : Fin 2) ∈ halves
    · right
      right
      left
      ext index
      fin_cases index <;> simp [hFirst, hLast]
    · left
      ext index
      fin_cases index <;> simp [hFirst, hLast]

/-- The local arithmetic law for one split edge in an arbitrary
background multigraph. It is the step expected in an induction over
edge occurrences. -/
theorem appendOneSubdivision_localLaw [Fintype E]
    (graph : EdgeOccurrenceGraph V E) (source target : V)
    (selected : Finset E) (halves : Finset (Fin 2)) :
    (graph.appendOneSubdivision source target).componentCount
      (appendOneSubdivisionSelected selected halves) + halves.card =
      (if (0 : Fin 2) ∈ halves ∧ (1 : Fin 2) ∈ halves then
        (graph.appendOneEdge source target).componentCount
          (appendOneEdgeSelected selected)
      else graph.componentCount selected) + 1 +
      (if (0 : Fin 2) ∈ halves ∧ (1 : Fin 2) ∈ halves
      then 1 else 0) := by
  rcases finTwoFinset_cases halves with h | h | h | h <;> subst halves
  · simp [appendOneSubdivision_none_componentCount]
  · simp [appendOneSubdivision_first_componentCount]
  · simp [appendOneSubdivision_last_componentCount]
  · simp [appendOneSubdivision_both_eq_unsplit]

end Cardinal

end Undec.Core.Holant.Problem.EdgeOccurrenceGraph
