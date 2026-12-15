module

public import Undec.Core.Holant.Problem.FiniteMultigraphTwoRegularFlow
public import Undec.Core.Holant.Problem.PlanarPottsSortedSelectedHalfEdgeDegree

/-!
# Flow of a globally 2-regular selected finite multigraph

The active selected components are precisely selected-setoid quotient
classes containing a selected edge source. Each active class has a
canonical edge fiber. Paths stay in their class, and the global
degree-two condition transfers to each fiber. Enumerating the finite
active classes supplies the `TwoRegularConnectedFamily` automatically,
including loops and parallel occurrences.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.EdgeOccurrenceGraph

open scoped Classical

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

noncomputable def activeComponents (graph : EdgeOccurrenceGraph V E)
    (selected : Finset E) :
    Finset (Quotient (graph.selectedSetoid selected)) :=
  Finset.univ.filter fun component =>
    ∃ edge ∈ selected,
      (Quotient.mk (graph.selectedSetoid selected) (graph.source edge)) =
        component

noncomputable def componentEdges (graph : EdgeOccurrenceGraph V E)
    (selected : Finset E)
    (component : Quotient (graph.selectedSetoid selected)) : Finset E :=
  selected.filter fun edge =>
    (Quotient.mk (graph.selectedSetoid selected) (graph.source edge)) =
      component

omit [Fintype V] [Fintype E] [DecidableEq E] in
theorem mem_componentEdges_iff (graph : EdgeOccurrenceGraph V E)
    (selected : Finset E)
    (component : Quotient (graph.selectedSetoid selected))
    (edge : E) :
    edge ∈ graph.componentEdges selected component ↔
      edge ∈ selected ∧
        (Quotient.mk (graph.selectedSetoid selected) (graph.source edge)) =
          component := by
  simp [componentEdges]

omit [Fintype V] [Fintype E] [DecidableEq E] in
theorem selected_edge_source_target_same_component
    (graph : EdgeOccurrenceGraph V E) (selected : Finset E)
    (edge : E) (hedge : edge ∈ selected) :
    (Quotient.mk (graph.selectedSetoid selected) (graph.source edge)) =
      (Quotient.mk (graph.selectedSetoid selected) (graph.target edge)) := by
  apply Quotient.sound
  apply Relation.EqvGen.rel
  exact ⟨edge, hedge, rfl, rfl⟩

omit [Fintype V] [Fintype E] [DecidableEq E] in
theorem selectedSetoid_componentEdges_restrict
    (graph : EdgeOccurrenceGraph V E) (selected : Finset E)
    (component : Quotient (graph.selectedSetoid selected))
    {u v : V}
    (hu : (Quotient.mk (graph.selectedSetoid selected) u) = component)
    (hconnected : (graph.selectedSetoid selected) u v) :
    (graph.selectedSetoid (graph.componentEdges selected component)) u v := by
  let R := graph.selectedSetoid selected
  have hproject : ∀ x y : V, R x y →
      Quotient.mk R x = component →
        (graph.selectedSetoid (graph.componentEdges selected component)) x y := by
    intro x y h
    induction h with
    | rel x y hstep =>
        intro hx
        obtain ⟨edge, hedge, rfl, rfl⟩ := hstep
        apply Relation.EqvGen.rel
        exact ⟨edge,
          (graph.mem_componentEdges_iff selected component edge).mpr
            ⟨hedge, hx⟩,
          rfl, rfl⟩
    | refl =>
        intro _
        exact Relation.EqvGen.refl _
    | symm x y h ih =>
        intro hy
        have hx : Quotient.mk R x = component := by
          exact (Quotient.sound h).trans hy
        exact Relation.EqvGen.symm _ _ (ih hx)
    | trans x y z hxy hyz ih₁ ih₂ =>
        intro hx
        have hy : Quotient.mk R y = component := by
          exact (Quotient.sound hxy).symm.trans hx
        exact Relation.EqvGen.trans _ _ _ (ih₁ hx) (ih₂ hy)
  exact hproject u v hconnected hu

omit [Fintype E] [DecidableEq E] in
theorem componentEdges_nonempty
    (graph : EdgeOccurrenceGraph V E) (selected : Finset E)
    (component : Quotient (graph.selectedSetoid selected))
    (hactive : component ∈ graph.activeComponents selected) :
    (graph.componentEdges selected component).Nonempty := by
  obtain ⟨edge, hedge, hclass⟩ :=
    (Finset.mem_filter.mp hactive).2
  exact ⟨edge,
    (graph.mem_componentEdges_iff selected component edge).mpr
      ⟨hedge, hclass⟩⟩

omit [Fintype V] [Fintype E] [DecidableEq E] in
theorem componentEdges_incident_class
    (graph : EdgeOccurrenceGraph V E) (selected : Finset E)
    (component : Quotient (graph.selectedSetoid selected))
    (vertex : V)
    (hincident : graph.incidentTo
      (graph.componentEdges selected component) vertex) :
    (Quotient.mk (graph.selectedSetoid selected) vertex) = component := by
  obtain ⟨edge, hedge, hends⟩ := hincident
  obtain ⟨hselected, hsourceClass⟩ :=
    (graph.mem_componentEdges_iff selected component edge).mp hedge
  rcases hends with hsource | htarget
  · rw [← hsource]
    exact hsourceClass
  · rw [← htarget]
    exact (graph.selected_edge_source_target_same_component
      selected edge hselected).symm.trans hsourceClass

omit [Fintype V] [Fintype E] [DecidableEq E] in
theorem componentEdges_mem_of_incident_class
    (graph : EdgeOccurrenceGraph V E) (selected : Finset E)
    (component : Quotient (graph.selectedSetoid selected))
    (vertex : V)
    (hclass : (Quotient.mk (graph.selectedSetoid selected) vertex) =
      component)
    (edge : E) (hedge : edge ∈ selected)
    (hincident : graph.source edge = vertex ∨
      graph.target edge = vertex) :
    edge ∈ graph.componentEdges selected component := by
  apply (graph.mem_componentEdges_iff selected component edge).mpr
  constructor
  · exact hedge
  · rcases hincident with hsource | htarget
    · rw [hsource]
      exact hclass
    · have hpair := graph.selected_edge_source_target_same_component
        selected edge hedge
      rw [htarget] at hpair
      exact hpair.trans hclass

omit [Fintype V] in
theorem componentEdges_selectedDartsAt_eq
    (graph : EdgeOccurrenceGraph V E) (selected : Finset E)
    (component : Quotient (graph.selectedSetoid selected))
    (vertex : V)
    (hclass : (Quotient.mk (graph.selectedSetoid selected) vertex) =
      component) :
    graph.selectedDartsAt (graph.componentEdges selected component) vertex =
      graph.selectedDartsAt selected vertex := by
  ext ⟨edge, side⟩
  rw [graph.mem_selectedDartsAt_iff,
    graph.mem_selectedDartsAt_iff]
  constructor
  · intro ⟨hfiber, hendpoint⟩
    exact ⟨(graph.mem_componentEdges_iff selected component edge).mp hfiber |>.1,
      hendpoint⟩
  · intro ⟨hedge, hendpoint⟩
    refine ⟨?_, hendpoint⟩
    apply graph.componentEdges_mem_of_incident_class
      selected component vertex hclass edge hedge
    cases side with
    | false => exact Or.inl (by simpa using hendpoint)
    | true => exact Or.inr (by simpa using hendpoint)

theorem componentEdges_rawTwoRegularConnected
    (graph : EdgeOccurrenceGraph V E) (selected : Finset E)
    (hregular : ∀ vertex : V, graph.incidentTo selected vertex →
      graph.selectedHalfEdgeDegree selected vertex = 2)
    (component : Quotient (graph.selectedSetoid selected))
    (hactive : component ∈ graph.activeComponents selected) :
    graph.RawTwoRegularConnected
      (graph.componentEdges selected component) := by
  refine ⟨graph.componentEdges_nonempty selected component hactive,
    ?_, ?_⟩
  · intro vertex hincident
    have hclass := graph.componentEdges_incident_class
      selected component vertex hincident
    rw [graph.componentEdges_selectedDartsAt_eq
      selected component vertex hclass]
    rw [graph.selectedDartsAt_card_eq_selectedHalfEdgeDegree]
    apply hregular
    obtain ⟨edge, hedge, hends⟩ := hincident
    exact ⟨edge,
      (graph.mem_componentEdges_iff selected component edge).mp hedge |>.1,
      hends⟩
  · intro u v hu hv
    have huc := graph.componentEdges_incident_class selected component u hu
    have hvc := graph.componentEdges_incident_class selected component v hv
    have hglobal : (graph.selectedSetoid selected) u v :=
      Quotient.exact (huc.trans hvc.symm)
    exact graph.selectedSetoid_componentEdges_restrict
      selected component huc hglobal

omit [Fintype E] in
theorem mem_flowCycleFamilyEdges_iff
    (cycles : List (Finset E)) (edge : E) :
    edge ∈ flowCycleFamilyEdges cycles ↔
      ∃ cycle ∈ cycles, edge ∈ cycle := by
  induction cycles with
  | nil => simp [flowCycleFamilyEdges]
  | cons cycle rest ih =>
      constructor
      · intro h
        rcases Finset.mem_union.mp h with hhead | htail
        · exact ⟨cycle, List.mem_cons_self .., hhead⟩
        · obtain ⟨other, hother, hedge⟩ := ih.mp htail
          exact ⟨other, List.mem_cons_of_mem _ hother, hedge⟩
      · rintro ⟨other, hother, hedge⟩
        rcases List.mem_cons.mp hother with rfl | hrest
        · exact Finset.mem_union_left _ hedge
        · exact Finset.mem_union_right _
            (ih.mpr ⟨other, hrest, hedge⟩)

noncomputable def activeComponentEdgeList
    (graph : EdgeOccurrenceGraph V E) (selected : Finset E) :
    List (Finset E) :=
  (graph.activeComponents selected).toList.map
    (graph.componentEdges selected)

omit [Fintype E] in
theorem activeComponentEdgeList_edges
    (graph : EdgeOccurrenceGraph V E) (selected : Finset E) :
    flowCycleFamilyEdges (graph.activeComponentEdgeList selected) =
      selected := by
  ext edge
  rw [mem_flowCycleFamilyEdges_iff]
  constructor
  · rintro ⟨cycle, hcycle, hedge⟩
    obtain ⟨component, hcomponent, rfl⟩ :=
      List.mem_map.mp hcycle
    exact (graph.mem_componentEdges_iff selected component edge).mp hedge |>.1
  · intro hedge
    let component : Quotient (graph.selectedSetoid selected) :=
      Quotient.mk _ (graph.source edge)
    have hactive : component ∈ graph.activeComponents selected := by
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, edge, hedge, rfl⟩
    refine ⟨graph.componentEdges selected component, ?_, ?_⟩
    · apply List.mem_map.mpr
      exact ⟨component, Finset.mem_toList.mpr hactive, rfl⟩
    · exact (graph.mem_componentEdges_iff selected component edge).mpr
        ⟨hedge, rfl⟩

theorem activeComponentEdgeList_family
    (graph : EdgeOccurrenceGraph V E) (selected : Finset E)
    (hregular : ∀ vertex : V, graph.incidentTo selected vertex →
      graph.selectedHalfEdgeDegree selected vertex = 2) :
    graph.TwoRegularConnectedFamily
      (graph.activeComponentEdgeList selected) := by
  let components := graph.activeComponents selected
  let fiber := graph.componentEdges selected
  have hgeneral : ∀ list : List (Quotient (graph.selectedSetoid selected)),
      list.Nodup → (∀ component ∈ list, component ∈ components) →
        graph.TwoRegularConnectedFamily (list.map fiber) := by
    intro list
    induction list with
    | nil =>
        intro _ _
        exact TwoRegularConnectedFamily.nil
    | cons component rest ih =>
        intro hnodup hcomponents
        have hnot : component ∉ rest := (List.nodup_cons.mp hnodup).1
        have htailNodup : rest.Nodup := (List.nodup_cons.mp hnodup).2
        have hcomponent : component ∈ components :=
          hcomponents component (List.mem_cons_self ..)
        have htailComponents : ∀ other ∈ rest,
            other ∈ components := by
          intro other hother
          exact hcomponents other (List.mem_cons_of_mem _ hother)
        let P : V → Prop := fun vertex =>
          Quotient.mk (graph.selectedSetoid selected) vertex = component
        have hhead : ∀ edge ∈ fiber component,
            P (graph.source edge) ∧ P (graph.target edge) := by
          intro edge hedge
          obtain ⟨hselected, hsource⟩ :=
            (graph.mem_componentEdges_iff selected component edge).mp hedge
          exact ⟨hsource,
            (graph.selected_edge_source_target_same_component
              selected edge hselected).symm.trans hsource⟩
        have htail : ∀ edge ∈ flowCycleFamilyEdges (rest.map fiber),
            ¬ P (graph.source edge) ∧
              ¬ P (graph.target edge) := by
          intro edge hedge
          obtain ⟨cycle, hcycle, hcycleEdge⟩ :=
            (mem_flowCycleFamilyEdges_iff (rest.map fiber) edge).mp hedge
          obtain ⟨other, hother, rfl⟩ := List.mem_map.mp hcycle
          obtain ⟨hselected, hsource⟩ :=
            (graph.mem_componentEdges_iff selected other edge).mp hcycleEdge
          have hne : other ≠ component := by
            intro heq
            exact hnot (heq ▸ hother)
          constructor
          · intro hclass
            exact hne (hsource.symm.trans hclass)
          · intro hclass
            have hpair := graph.selected_edge_source_target_same_component
              selected edge hselected
            exact hne (hsource.symm.trans (hpair.trans hclass))
        exact TwoRegularConnectedFamily.cons (fiber component)
          (rest.map fiber)
          (graph.componentEdges_rawTwoRegularConnected selected hregular
            component hcomponent)
          P hhead htail (ih htailNodup htailComponents)
  exact hgeneral components.toList (Finset.nodup_toList components)
    (by intro component hcomponent; exact Finset.mem_toList.mp hcomponent)

omit [Fintype E] [DecidableEq E] in
theorem activeComponentEdgeList_length
    (graph : EdgeOccurrenceGraph V E) (selected : Finset E) :
    (graph.activeComponentEdgeList selected).length =
      (graph.activeComponents selected).card := by
  simp [activeComponentEdgeList]

theorem flowSupportCoefficient_twoRegular_global
    (graph : EdgeOccurrenceGraph V E) (q : ℤ)
    (selected : Finset E)
    (hregular : ∀ vertex : V, graph.incidentTo selected vertex →
      graph.selectedHalfEdgeDegree selected vertex = 2) :
    flowSupportCoefficient q graph.graphicRank selected =
      (q - 1) ^ (graph.activeComponents selected).card := by
  have hfamily := graph.activeComponentEdgeList_family selected hregular
  have hselected := (graph.activeComponentEdgeList_edges selected).symm
  rw [graph.flowSupportCoefficient_twoRegularDecomposition
    q selected (graph.activeComponentEdgeList selected)
    hselected hfamily, graph.activeComponentEdgeList_length]

end Undec.Core.Holant.Problem.EdgeOccurrenceGraph
