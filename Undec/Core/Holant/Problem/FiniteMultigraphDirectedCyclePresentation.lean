module

public import Undec.Core.Holant.Problem.FiniteMultigraphFlowCycleRank

/-!
# Directed presentations of finite multigraph cycles

An edge set is presented as a connected oriented cycle by a successor
on its edge occurrences. Sources are distinct, and the target of each
edge is the source of its successor. This represents a loop with one
edge and two parallel occurrences with two edges. The successor's
finite orbit condition is stated as absence of nonempty proper closed
subsets, avoiding any choice of a starting edge.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.EdgeOccurrenceGraph

open scoped Classical

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

/-- A finite connected oriented cycle on named edge occurrences.
`source_injective` says each vertex has one outgoing occurrence;
`next_injective` says it has one incoming occurrence. The orbit
condition gives connectedness, including at cycle lengths one and two. -/
structure DirectedCyclePresentation (graph : EdgeOccurrenceGraph V E)
    (edges : Finset E) : Type _ where
  nonempty : edges.Nonempty
  next : E → E
  next_mem : ∀ edge ∈ edges, next edge ∈ edges
  next_injective : Set.InjOn next (↑edges : Set E)
  source_injective : Set.InjOn graph.source (↑edges : Set E)
  target_eq_next_source : ∀ edge ∈ edges,
    graph.target edge = graph.source (next edge)
  orbit : ∀ subset ⊆ edges, subset.Nonempty →
    (∀ edge ∈ subset, next edge ∈ subset) → subset = edges

omit [Fintype V] [Fintype E] [DecidableEq E] in
/-- All vertices used by a directed cycle lie in one selected-edge
component. -/
theorem DirectedCyclePresentation.connected_sources
    (graph : EdgeOccurrenceGraph V E) (edges : Finset E)
    (hp : graph.DirectedCyclePresentation edges)
    (start finish : E) (hstart : start ∈ edges)
    (hfinish : finish ∈ edges) :
    (graph.selectedSetoid edges)
      (graph.source start) (graph.source finish) := by
  let R := graph.selectedSetoid edges
  let reachable : Finset E := edges.filter fun candidate =>
    R (graph.source start) (graph.source candidate)
  have hstartReachable : start ∈ reachable := by
    exact Finset.mem_filter.mpr ⟨hstart, Setoid.refl _⟩
  have hreachNonempty : reachable.Nonempty := ⟨start, hstartReachable⟩
  have hreachSub : reachable ⊆ edges := Finset.filter_subset _ _
  have hclosed : ∀ candidate ∈ reachable,
      hp.next candidate ∈ reachable := by
    intro candidate hcand
    have hcandFull := (Finset.mem_filter.mp hcand).1
    have hbefore := (Finset.mem_filter.mp hcand).2
    have hstep : R (graph.source candidate)
        (graph.target candidate) := by
      apply Relation.EqvGen.rel
      exact ⟨candidate, hcandFull, rfl, rfl⟩
    have hafter : R (graph.source start)
        (graph.source (hp.next candidate)) := by
      rw [← hp.target_eq_next_source candidate hcandFull]
      exact R.iseqv.trans hbefore hstep
    exact Finset.mem_filter.mpr
      ⟨hp.next_mem candidate hcandFull, hafter⟩
  have hall := hp.orbit reachable hreachSub hreachNonempty hclosed
  have hmem : finish ∈ reachable := by rw [hall]; exact hfinish
  exact (Finset.mem_filter.mp hmem).2

omit [Fintype V] [Fintype E] in
/-- The cycle successor reaches every named occurrence from a
predecessor. -/
theorem DirectedCyclePresentation.exists_predecessor
    (graph : EdgeOccurrenceGraph V E) (edges : Finset E)
    (hp : graph.DirectedCyclePresentation edges)
    (edge : E) (hedge : edge ∈ edges) :
    ∃ previous ∈ edges, hp.next previous = edge := by
  let image : Finset E := edges.image hp.next
  have himageSub : image ⊆ edges := by
    intro candidate hcand
    obtain ⟨previous, hprev, rfl⟩ := Finset.mem_image.mp hcand
    exact hp.next_mem previous hprev
  have himageNonempty : image.Nonempty := by
    obtain ⟨seed, hseed⟩ := hp.nonempty
    exact ⟨hp.next seed, Finset.mem_image.mpr ⟨seed, hseed, rfl⟩⟩
  have himageClosed : ∀ candidate ∈ image,
      hp.next candidate ∈ image := by
    intro candidate hcand
    exact Finset.mem_image.mpr
      ⟨candidate, himageSub hcand, rfl⟩
  have hall := hp.orbit image himageSub himageNonempty himageClosed
  have hmem : edge ∈ image := by rw [hall]; exact hedge
  exact Finset.mem_image.mp hmem

/-- Degree counts edge ends, so a loop contributes two. -/
noncomputable def selectedHalfEdgeDegree (graph : EdgeOccurrenceGraph V E)
    (edges : Finset E) (vertex : V) : ℕ :=
  (edges.filter fun edge => graph.source edge = vertex).card +
    (edges.filter fun edge => graph.target edge = vertex).card

omit [Fintype V] [Fintype E] in
/-- Every vertex that is the source of a cycle occurrence has degree
two, counting both ends of a loop separately. -/
theorem DirectedCyclePresentation.degree_two_at_source
    (graph : EdgeOccurrenceGraph V E) (edges : Finset E)
    (hp : graph.DirectedCyclePresentation edges)
    (edge : E) (hedge : edge ∈ edges) :
    graph.selectedHalfEdgeDegree edges (graph.source edge) = 2 := by
  obtain ⟨previous, hprevious, hnextEq⟩ :=
    hp.exists_predecessor graph edges edge hedge
  have hout :
      edges.filter (fun candidate =>
        graph.source candidate = graph.source edge) = {edge} := by
    ext candidate
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · intro ⟨hcand, hsource⟩
      exact hp.source_injective hcand hedge hsource
    · intro heq
      subst candidate
      exact ⟨hedge, rfl⟩
  have hin :
      edges.filter (fun candidate =>
        graph.target candidate = graph.source edge) = {previous} := by
    ext candidate
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · intro ⟨hcand, htarget⟩
      have hnextFull := hp.next_mem candidate hcand
      have hnextSame : hp.next candidate = edge :=
        hp.source_injective hnextFull hedge (by
          rw [← hp.target_eq_next_source candidate hcand]
          exact htarget)
      exact hp.next_injective hcand hprevious
        (hnextSame.trans hnextEq.symm)
    · intro heq
      subst candidate
      refine ⟨hprevious, ?_⟩
      rw [hp.target_eq_next_source previous hprevious, hnextEq]
  simp [selectedHalfEdgeDegree, hout, hin]

omit [Fintype V] [Fintype E] in
/-- Every vertex incident to the presented cycle has edge-end
degree two. In particular this statement covers loops and parallel
edges without suppressing their multiplicity. -/
theorem DirectedCyclePresentation.two_regular
    (graph : EdgeOccurrenceGraph V E) (edges : Finset E)
    (hp : graph.DirectedCyclePresentation edges)
    (vertex : V)
    (hincident : ∃ edge ∈ edges,
      graph.source edge = vertex ∨ graph.target edge = vertex) :
    graph.selectedHalfEdgeDegree edges vertex = 2 := by
  obtain ⟨edge, hedge, hends⟩ := hincident
  rcases hends with hsource | htarget
  · rw [← hsource]
    exact hp.degree_two_at_source graph edges edge hedge
  · have hnext := hp.next_mem edge hedge
    rw [← htarget, hp.target_eq_next_source edge hedge]
    exact hp.degree_two_at_source graph edges (hp.next edge) hnext

omit [Fintype V] [Fintype E] in
/-- A proper nonempty edge selection in a directed cycle has a
boundary edge whose successor is absent. -/
theorem DirectedCyclePresentation.exists_boundary
    (graph : EdgeOccurrenceGraph V E) (edges subset : Finset E)
    (hp : graph.DirectedCyclePresentation edges)
    (hsub : subset ⊆ edges) (hne : subset ≠ edges)
    (hnonempty : subset.Nonempty) :
    ∃ edge ∈ subset, hp.next edge ∉ subset := by
  by_contra hnone
  have hclosed : ∀ edge ∈ subset, hp.next edge ∈ subset := by
    intro edge hedge
    by_contra hnot
    exact hnone ⟨edge, hedge, hnot⟩
  exact hne (hp.orbit subset hsub hnonempty hclosed)

omit [Fintype V] [Fintype E] in
/-- The boundary edge is the unique selected incidence at its target.
The proof counts loop incidences correctly: a boundary edge cannot
be a loop. -/
theorem DirectedCyclePresentation.proper_leaf
    (graph : EdgeOccurrenceGraph V E) (edges subset : Finset E)
    (hp : graph.DirectedCyclePresentation edges)
    (hsub : subset ⊆ edges) (hne : subset ≠ edges)
    (hnonempty : subset.Nonempty) :
    ∃ edge ∈ subset, ∃ leaf : V,
      ((graph.source edge = leaf ∧ graph.target edge ≠ leaf) ∨
        (graph.target edge = leaf ∧ graph.source edge ≠ leaf)) ∧
      (∀ other ∈ subset,
        graph.source other = leaf ∨ graph.target other = leaf →
          other = edge) := by
  obtain ⟨edge, hedge, hnextNot⟩ :=
    hp.exists_boundary graph edges subset hsub hne hnonempty
  have hedgeFull : edge ∈ edges := hsub hedge
  have hnextFull : hp.next edge ∈ edges := hp.next_mem edge hedgeFull
  refine ⟨edge, hedge, graph.target edge, Or.inr ⟨rfl, ?_⟩, ?_⟩
  · intro hsource
    have heq : edge = hp.next edge := hp.source_injective
      hedgeFull hnextFull (by
        rw [← hp.target_eq_next_source edge hedgeFull]
        exact hsource)
    rw [← heq] at hnextNot
    exact hnextNot hedge
  · intro other hother hincident
    have hotherFull : other ∈ edges := hsub hother
    rcases hincident with hsource | htarget
    · have heq : other = hp.next edge := hp.source_injective
        hotherFull hnextFull (by
          rw [← hp.target_eq_next_source edge hedgeFull]
          exact hsource)
      exact False.elim (hnextNot (heq ▸ hother))
    · have hnextOtherFull : hp.next other ∈ edges :=
        hp.next_mem other hotherFull
      have hnextEq : hp.next other = hp.next edge :=
        hp.source_injective hnextOtherFull hnextFull (by
          rw [← hp.target_eq_next_source other hotherFull,
            ← hp.target_eq_next_source edge hedgeFull]
          exact htarget)
      exact hp.next_injective hotherFull hedgeFull hnextEq

omit [Fintype V] [Fintype E] in
/-- Removing one occurrence leaves its endpoints connected along
the rest of the directed cycle. For a loop this is reflexivity. -/
theorem DirectedCyclePresentation.closing_edge
    (graph : EdgeOccurrenceGraph V E) (edges : Finset E)
    (hp : graph.DirectedCyclePresentation edges) :
    ∃ edge ∈ edges,
      (graph.selectedSetoid (edges.erase edge))
        (graph.source edge) (graph.target edge) := by
  obtain ⟨edge, hedge⟩ := hp.nonempty
  let R := graph.selectedSetoid (edges.erase edge)
  let reachable : Finset E := edges.filter fun candidate =>
    R (graph.target edge) (graph.source candidate)
  have hnextFull : hp.next edge ∈ edges := hp.next_mem edge hedge
  have hnextReachable : hp.next edge ∈ reachable := by
    apply Finset.mem_filter.mpr
    constructor
    · exact hnextFull
    · rw [hp.target_eq_next_source edge hedge]
  have hreachNonempty : reachable.Nonempty := ⟨hp.next edge, hnextReachable⟩
  have hreachSub : reachable ⊆ edges := Finset.filter_subset _ _
  by_cases hedgeReachable : edge ∈ reachable
  · refine ⟨edge, hedge, ?_⟩
    have hback : R (graph.target edge) (graph.source edge) :=
      (Finset.mem_filter.mp hedgeReachable).2
    exact (graph.selectedSetoid (edges.erase edge)).iseqv.symm hback
  · have hclosed : ∀ candidate ∈ reachable,
        hp.next candidate ∈ reachable := by
      intro candidate hcand
      have hcandFull : candidate ∈ edges :=
        (Finset.mem_filter.mp hcand).1
      have hcandNe : candidate ≠ edge := by
        intro heq
        exact hedgeReachable (heq ▸ hcand)
      have hcandSelected : candidate ∈ edges.erase edge :=
        Finset.mem_erase.mpr ⟨hcandNe, hcandFull⟩
      have hstep : R (graph.source candidate)
          (graph.target candidate) := by
        apply Relation.EqvGen.rel
        exact ⟨candidate, hcandSelected, rfl, rfl⟩
      have hbefore : R (graph.target edge)
          (graph.source candidate) :=
        (Finset.mem_filter.mp hcand).2
      have hafter : R (graph.target edge)
          (graph.source (hp.next candidate)) := by
        rw [← hp.target_eq_next_source candidate hcandFull]
        exact R.iseqv.trans hbefore hstep
      exact Finset.mem_filter.mpr
        ⟨hp.next_mem candidate hcandFull, hafter⟩
    have hall := hp.orbit reachable hreachSub hreachNonempty hclosed
    exact False.elim (hedgeReachable (hall ▸ hedge))

omit [Fintype V] [Fintype E] in
/-- A directed cycle presentation provides the graph-theoretic
circuit certificate used by the flow factorization theorem. -/
theorem DirectedCyclePresentation.toGraphicCircuit
    (graph : EdgeOccurrenceGraph V E) (edges : Finset E)
    (hp : graph.DirectedCyclePresentation edges) :
    graph.GraphicCircuit edges := by
  refine ⟨hp.nonempty, ?_, hp.closing_edge graph edges⟩
  intro subset hsub hne hnonempty
  exact hp.proper_leaf graph edges subset hsub hne hnonempty

/-- The factor `q - 1` for one connected 2-regular component,
including loops and two-edge parallel cycles. -/
theorem flowSupportCoefficient_directedCycle
    (graph : EdgeOccurrenceGraph V E) (q : ℤ)
    (edges : Finset E)
    (hp : graph.DirectedCyclePresentation edges) :
    flowSupportCoefficient q graph.graphicRank edges = q - 1 := by
  let hc := hp.toGraphicCircuit graph edges
  exact flowSupportCoefficient_singleCycle q graph.graphicRank
    edges hc.nonempty (hc.proper_rank graph edges)
    (hc.full_rank graph edges)

/-- Vertex-separated connected oriented cycle components. A one-edge
loop and a two-edge parallel cycle are both valid members. -/
inductive DirectedCycleFamily (graph : EdgeOccurrenceGraph V E) :
    List (Finset E) → Prop
  | nil : DirectedCycleFamily graph []
  | cons (cycle : Finset E) (rest : List (Finset E))
      (presentation : graph.DirectedCyclePresentation cycle)
      (P : V → Prop)
      (headSide : ∀ edge ∈ cycle,
        P (graph.source edge) ∧ P (graph.target edge))
      (tailSide : ∀ edge ∈ flowCycleFamilyEdges rest,
        ¬ P (graph.source edge) ∧ ¬ P (graph.target edge))
      (tail : DirectedCycleFamily graph rest) :
      DirectedCycleFamily graph (cycle :: rest)

omit [Fintype V] [Fintype E] in
theorem DirectedCycleFamily.toGraphicCircuitFamily
    (graph : EdgeOccurrenceGraph V E)
    (cycles : List (Finset E))
    (hfamily : graph.DirectedCycleFamily cycles) :
    graph.GraphicCircuitFamily cycles := by
  induction hfamily with
  | nil => exact GraphicCircuitFamily.nil
  | cons cycle rest hp P hhead htail _ ih =>
      exact GraphicCircuitFamily.cons cycle rest
        (hp.toGraphicCircuit graph cycle) P hhead htail ih

/-- A selected graph given as vertex-separated connected directed
cycle components has one `q - 1` factor per component. -/
theorem flowSupportCoefficient_directedCycleDecomposition
    (graph : EdgeOccurrenceGraph V E) (q : ℤ)
    (selected : Finset E) (cycles : List (Finset E))
    (hselected : selected = flowCycleFamilyEdges cycles)
    (hfamily : graph.DirectedCycleFamily cycles) :
    flowSupportCoefficient q graph.graphicRank selected =
      (q - 1) ^ cycles.length := by
  exact graph.flowSupportCoefficient_of_graphicCircuitDecomposition
    q selected cycles hselected
    (hfamily.toGraphicCircuitFamily graph cycles)

end Undec.Core.Holant.Problem.EdgeOccurrenceGraph

namespace Undec.Core.Holant.Problem.EdgeOccurrenceGraph

/-- The one-edge cycle is a loop. -/
def unitLoop : EdgeOccurrenceGraph Unit Unit where
  source := fun _ => ()
  target := fun _ => ()

def unitLoop_directedCycle :
    unitLoop.DirectedCyclePresentation (Finset.univ : Finset Unit) := by
  classical
  refine {
    nonempty := by simp
    next := id
    next_mem := by simp
    next_injective := ?_
    source_injective := ?_
    target_eq_next_source := by simp [unitLoop]
    orbit := ?_ }
  · intro a _ b _ _
    cases a
    cases b
    rfl
  · intro a _ b _ _
    cases a
    cases b
    rfl
  · intro subset _ hnonempty _
    obtain ⟨edge, hedge⟩ := hnonempty
    cases edge
    apply Finset.eq_univ_iff_forall.mpr
    intro candidate
    cases candidate
    exact hedge

theorem unitLoop_flowSupportCoefficient (q : ℤ) :
    flowSupportCoefficient q unitLoop.graphicRank
      (Finset.univ : Finset Unit) = q - 1 :=
  unitLoop.flowSupportCoefficient_directedCycle q Finset.univ
    unitLoop_directedCycle

/-- Two differently named edges with the same unordered endpoints. -/
def boolParallelPair : EdgeOccurrenceGraph Bool Bool where
  source := id
  target := Bool.not

def boolParallelPair_directedCycle :
    boolParallelPair.DirectedCyclePresentation
      (Finset.univ : Finset Bool) := by
  classical
  refine {
    nonempty := by simp
    next := Bool.not
    next_mem := by simp
    next_injective := ?_
    source_injective := ?_
    target_eq_next_source := by simp [boolParallelPair]
    orbit := ?_ }
  · intro a _ b _ h
    cases a <;> cases b <;> simp_all
  · intro a _ b _ h
    exact h
  · intro subset _ hnonempty hclosed
    obtain ⟨seed, hseed⟩ := hnonempty
    have hnext := hclosed seed hseed
    apply Finset.eq_univ_iff_forall.mpr
    intro candidate
    cases seed <;> cases candidate <;> simp_all

theorem boolParallelPair_flowSupportCoefficient (q : ℤ) :
    flowSupportCoefficient q boolParallelPair.graphicRank
      (Finset.univ : Finset Bool) = q - 1 :=
  boolParallelPair.flowSupportCoefficient_directedCycle q Finset.univ
    boolParallelPair_directedCycle

end Undec.Core.Holant.Problem.EdgeOccurrenceGraph
