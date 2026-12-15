module

public import Undec.Core.Holant.Problem.FiniteMultigraphFlowCycleFamily
public import Undec.Core.Holant.Problem.FiniteMultigraphBridgeRank
public import Mathlib.Tactic

/-!
# Graphic rank of separated circuit components

The edge-occurrence graph permits loops and parallel edges. A circuit
certificate consists of a redundant closing edge and a leaf in every
nonempty proper edge selection. These are the exact graph facts of a
connected 2-regular component, including a one-edge loop and a pair of
parallel edges. Vertex separation lets their graphic ranks add.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.EdgeOccurrenceGraph

open scoped Classical

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

private theorem selectedSetoid_preserves_predicate
    (graph : EdgeOccurrenceGraph V E) (selected : Finset E)
    (P : V → Prop)
    (hP : ∀ edge ∈ selected,
      P (graph.source edge) ↔ P (graph.target edge))
    {u v : V} (h : (graph.selectedSetoid selected) u v) :
    P u ↔ P v := by
  induction h with
  | rel u v hstep =>
      obtain ⟨edge, hedge, rfl, rfl⟩ := hstep
      exact hP edge hedge
  | refl => exact Iff.rfl
  | symm u v _ ih => exact ih.symm
  | trans u v w _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Edges on the other side of a vertex cut cannot create new
connections between vertices on this side. -/
theorem selectedSetoid_union_restrict
    (graph : EdgeOccurrenceGraph V E) (left right : Finset E)
    (P : V → Prop)
    (hleft : ∀ edge ∈ left,
      P (graph.source edge) ∧ P (graph.target edge))
    (hright : ∀ edge ∈ right,
      ¬ P (graph.source edge) ∧ ¬ P (graph.target edge))
    {u v : V} (hu : P u) :
    (graph.selectedSetoid (left ∪ right)) u v ↔
      (graph.selectedSetoid left) u v := by
  have hP : ∀ edge ∈ left ∪ right,
      P (graph.source edge) ↔ P (graph.target edge) := by
    intro edge hedge
    rcases Finset.mem_union.mp hedge with hl | hr
    · obtain ⟨hs, ht⟩ := hleft edge hl
      exact ⟨fun _ => ht, fun _ => hs⟩
    · obtain ⟨hs, ht⟩ := hright edge hr
      exact ⟨fun hp => False.elim (hs hp),
        fun hp => False.elim (ht hp)⟩
  have hproject : ∀ x y : V,
      (graph.selectedSetoid (left ∪ right)) x y →
        P x → (graph.selectedSetoid left) x y := by
    intro x y h
    induction h with
    | rel x y hstep =>
        intro hx
        obtain ⟨edge, hedge, rfl, rfl⟩ := hstep
        rcases Finset.mem_union.mp hedge with hl | hr
        · exact Relation.EqvGen.rel _ _ ⟨edge, hl, rfl, rfl⟩
        · exact False.elim ((hright edge hr).1 hx)
    | refl =>
        intro _
        exact Relation.EqvGen.refl _
    | symm x y h ih =>
        intro hy
        have hx := ((selectedSetoid_preserves_predicate graph
          (left ∪ right) P hP h).mpr hy)
        exact (ih hx).symm
    | trans x y z hxy hyz ih₁ ih₂ =>
        intro hx
        have hy := ((selectedSetoid_preserves_predicate graph
          (left ∪ right) P hP hxy).mp hx)
        exact (graph.selectedSetoid left).iseqv.trans (ih₁ hx) (ih₂ hy)
  constructor
  · intro h
    exact hproject u v h hu
  · intro h
    apply Relation.EqvGen.eqvGen_mono
      (r := graph.selectedStep left)
      (r' := graph.selectedStep (left ∪ right))
    · intro x y hstep
      obtain ⟨edge, hedge, hx, hy⟩ := hstep
      exact ⟨edge, Finset.mem_union_left right hedge, hx, hy⟩
    · exact h

/-- Adding an occurrence whose endpoints are already connected
does not change graphic rank; a loop is the smallest case. -/
theorem graphicRank_insert_eq_of_related
    (graph : EdgeOccurrenceGraph V E) (selected : Finset E)
    (edge : E)
    (hrelated : (graph.selectedSetoid selected)
      (graph.source edge) (graph.target edge)) :
    graph.graphicRank (insert edge selected) =
      graph.graphicRank selected := by
  have hsetoid := graph.selectedSetoid_insert selected edge
  rw [backgroundPlusEdgeSetoid_eq_of_related
    (graph.selectedSetoid selected) (graph.source edge)
    (graph.target edge) hrelated] at hsetoid
  unfold graphicRank componentCount
  rw [hsetoid]

/-- Graphic rank is additive across edge selections whose endpoints
lie on opposite sides of a vertex predicate. Isolated vertices do
not affect the equation. -/
theorem graphicRank_union_of_separated
    (graph : EdgeOccurrenceGraph V E) (left right : Finset E)
    (P : V → Prop)
    (hleft : ∀ edge ∈ left,
      P (graph.source edge) ∧ P (graph.target edge))
    (hright : ∀ edge ∈ right,
      ¬ P (graph.source edge) ∧ ¬ P (graph.target edge)) :
    graph.graphicRank (left ∪ right) =
      graph.graphicRank left + graph.graphicRank right := by
  have hmain : ∀ a : Finset E, a ⊆ left →
      graph.graphicRank (a ∪ right) =
        graph.graphicRank a + graph.graphicRank right := by
    intro a
    induction a using Finset.induction_on with
    | empty =>
        intro _
        simp [graphicRank, componentCount_empty]
    | @insert edge old hnot ih =>
        intro ha
        have hedge : edge ∈ left := ha (Finset.mem_insert_self _ _)
        have hold : old ⊆ left := by
          intro e he
          exact ha (Finset.mem_insert_of_mem he)
        have ih := ih hold
        have hrestrict := graph.selectedSetoid_union_restrict
          old right P
          (by
            intro e he
            exact hleft e (hold he))
          hright (u := graph.source edge)
          (v := graph.target edge) (hleft edge hedge).1
        by_cases hconnected : (graph.selectedSetoid old)
            (graph.source edge) (graph.target edge)
        · have hleftRank := graph.graphicRank_insert_eq_of_related
            old edge hconnected
          have hrightRank := graph.graphicRank_insert_eq_of_related
            (old ∪ right) edge (hrestrict.mpr hconnected)
          rw [Finset.insert_union, hrightRank, hleftRank]
          exact ih
        · have hleftRank := graph.graphicRank_insert_eq_add_one_of_unrelated
            old edge hconnected
          have hrightRank := graph.graphicRank_insert_eq_add_one_of_unrelated
            (old ∪ right) edge (fun h => hconnected (hrestrict.mp h))
          rw [Finset.insert_union, hrightRank, hleftRank]
          omega
  exact hmain left (Finset.Subset.refl left)

/-- A finite edge occurrence circuit can be recognized without a
chosen orientation. Every proper nonempty edge selection has a leaf,
and one edge closes a path already present. -/
structure GraphicCircuit (graph : EdgeOccurrenceGraph V E)
    (edges : Finset E) : Prop where
  nonempty : edges.Nonempty
  properLeaf : ∀ subset ⊆ edges, subset ≠ edges →
    subset.Nonempty →
      ∃ edge ∈ subset, ∃ leaf : V,
        ((graph.source edge = leaf ∧ graph.target edge ≠ leaf) ∨
          (graph.target edge = leaf ∧ graph.source edge ≠ leaf)) ∧
        (∀ other ∈ subset,
          graph.source other = leaf ∨ graph.target other = leaf →
            other = edge)
  closing : ∃ edge ∈ edges,
    (graph.selectedSetoid (edges.erase edge))
      (graph.source edge) (graph.target edge)

/-- Every proper edge selection of a graphic circuit is a forest in
the rank sense. -/
theorem GraphicCircuit.proper_rank
    (graph : EdgeOccurrenceGraph V E) (edges : Finset E)
    (hc : graph.GraphicCircuit edges) :
    ∀ subset ⊆ edges, subset ≠ edges →
      graph.graphicRank subset = subset.card := by
  intro subset
  refine Finset.strongInductionOn subset ?_
  intro subset ih hsub hne
  by_cases hempty : subset = ∅
  · subst subset
    simp [graphicRank, componentCount_empty]
  have hnonempty : subset.Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
  obtain ⟨edge, hedge, leaf, hends, hunique⟩ :=
    hc.properLeaf subset hsub hne hnonempty
  have heraseSub : subset.erase edge ⊆ edges := by
    exact (Finset.erase_subset edge subset).trans hsub
  have heraseNe : subset.erase edge ≠ edges := by
    intro heq
    apply hne
    exact Finset.Subset.antisymm hsub
      (heq ▸ Finset.erase_subset edge subset)
  have hih := ih (subset.erase edge)
    (Finset.erase_ssubset hedge) heraseSub heraseNe
  have hrank := graph.graphicRank_insert_eq_add_one_of_degreeOne
    subset edge leaf hends hunique
    (subset.erase edge) (Finset.Subset.refl _)
  rw [Finset.insert_erase hedge, hih] at hrank
  have hcard := Finset.card_erase_add_one hedge
  omega

/-- The full circuit has exactly one rank deficiency, including a
loop and a two-edge parallel circuit. -/
theorem GraphicCircuit.full_rank
    (graph : EdgeOccurrenceGraph V E) (edges : Finset E)
    (hc : graph.GraphicCircuit edges) :
    graph.graphicRank edges + 1 = edges.card := by
  obtain ⟨edge, hedge, hrelated⟩ := hc.closing
  have heraseNe : edges.erase edge ≠ edges := by
    intro heq
    have hnot : edge ∉ edges.erase edge := by simp
    rw [heq] at hnot
    exact hnot hedge
  have hproper := hc.proper_rank graph edges
    (edges.erase edge) (Finset.erase_subset edge edges) heraseNe
  have hfull := graph.graphicRank_insert_eq_of_related
    (edges.erase edge) edge hrelated
  rw [Finset.insert_erase hedge] at hfull
  have hcard := Finset.card_erase_add_one hedge
  omega

/-- A list of graphic circuits whose vertices are separated component
by component. The separating predicate can be the vertex set of the
head component; it need not be decidable. -/
inductive GraphicCircuitFamily (graph : EdgeOccurrenceGraph V E) :
    List (Finset E) → Prop
  | nil : GraphicCircuitFamily graph []
  | cons (cycle : Finset E) (rest : List (Finset E))
      (circuit : graph.GraphicCircuit cycle)
      (P : V → Prop)
      (headSide : ∀ edge ∈ cycle,
        P (graph.source edge) ∧ P (graph.target edge))
      (tailSide : ∀ edge ∈ flowCycleFamilyEdges rest,
        ¬ P (graph.source edge) ∧ ¬ P (graph.target edge))
      (tail : GraphicCircuitFamily graph rest) :
      GraphicCircuitFamily graph (cycle :: rest)

/-- Vertex-separated circuits satisfy all the rank and nullity facts
required by `FlowCycleFamily`. -/
theorem GraphicCircuitFamily.to_flowCycleFamily
    (graph : EdgeOccurrenceGraph V E)
    (cycles : List (Finset E))
    (hfamily : graph.GraphicCircuitFamily cycles) :
    FlowCycleFamily graph.graphicRank cycles := by
  induction hfamily with
  | nil => exact FlowCycleFamily.nil
  | cons cycle rest hc P hhead htail _ ih =>
      have hdisjoint : Disjoint cycle (flowCycleFamilyEdges rest) := by
        apply Finset.disjoint_left.mpr
        intro edge hcycle hrest
        exact (htail edge hrest).1 (hhead edge hcycle).1
      have hnullity : ∀ a ⊆ cycle,
          ∀ b ⊆ flowCycleFamilyEdges rest,
          (a ∪ b).card - graph.graphicRank (a ∪ b) =
            (a.card - graph.graphicRank a) +
              (b.card - graph.graphicRank b) := by
        intro a ha b hb
        have hsepA : ∀ edge ∈ a,
            P (graph.source edge) ∧ P (graph.target edge) := by
          intro edge hedge
          exact hhead edge (ha hedge)
        have hsepB : ∀ edge ∈ b,
            ¬ P (graph.source edge) ∧ ¬ P (graph.target edge) := by
          intro edge hedge
          exact htail edge (hb hedge)
        have hrank := graph.graphicRank_union_of_separated
          a b P hsepA hsepB
        have hcard := Finset.card_union_of_disjoint
          (hdisjoint.mono ha hb)
        have haBound := graph.graphicRank_le_selectedCard a
        have hbBound := graph.graphicRank_le_selectedCard b
        omega
      exact FlowCycleFamily.cons cycle rest
        hc.nonempty (hc.proper_rank graph cycle)
        (hc.full_rank graph cycle) hdisjoint hnullity ih

/-- Each vertex-separated 2-regular circuit component contributes
one factor `q - 1`, even for a loop or a parallel pair. -/
theorem flowSupportCoefficient_graphicCircuitFamily
    (graph : EdgeOccurrenceGraph V E) (q : ℤ)
    (cycles : List (Finset E))
    (hfamily : graph.GraphicCircuitFamily cycles) :
    flowSupportCoefficient q graph.graphicRank
      (flowCycleFamilyEdges cycles) =
      (q - 1) ^ cycles.length := by
  exact flowSupportCoefficient_cycleFamily q graph.graphicRank
    cycles (hfamily.to_flowCycleFamily graph cycles)

theorem flowSupportCoefficient_of_graphicCircuitDecomposition
    (graph : EdgeOccurrenceGraph V E) (q : ℤ)
    (selected : Finset E) (cycles : List (Finset E))
    (hselected : selected = flowCycleFamilyEdges cycles)
    (hfamily : graph.GraphicCircuitFamily cycles) :
    flowSupportCoefficient q graph.graphicRank selected =
      (q - 1) ^ cycles.length := by
  rw [hselected]
  exact graph.flowSupportCoefficient_graphicCircuitFamily q cycles hfamily

end Undec.Core.Holant.Problem.EdgeOccurrenceGraph
