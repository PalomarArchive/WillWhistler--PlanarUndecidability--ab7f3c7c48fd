module

public import Undec.Core.Holant.Problem.FiniteMultigraphFlowCycleRank

/-!
# Flow factors of connected 2-regular edge-occurrence components

Degree counts edge ends, so loops contribute two and parallel edges
remain distinct. We prove directly that every proper nonempty edge
subset of a connected 2-regular component has a leaf. The degree sum
and selected-component quotient then give rank `|E| - 1` on the full
component. Separated components therefore meet `FlowCycleFamily` and
contribute one factor `q - 1` each.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.EdgeOccurrenceGraph

open scoped Classical

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

def endAt (graph : EdgeOccurrenceGraph V E)
    (dart : E × Bool) : V :=
  if dart.2 then graph.target dart.1 else graph.source dart.1

noncomputable def selectedDartsAt
    (graph : EdgeOccurrenceGraph V E) (selected : Finset E)
    (vertex : V) : Finset (E × Bool) :=
  Finset.univ.filter fun dart =>
    dart.1 ∈ selected ∧ graph.endAt dart = vertex

omit [Fintype V] in
theorem mem_selectedDartsAt_iff
    (graph : EdgeOccurrenceGraph V E) (selected : Finset E)
    (vertex : V) (edge : E) (side : Bool) :
    (edge, side) ∈ graph.selectedDartsAt selected vertex ↔
      edge ∈ selected ∧
        (if side then graph.target edge else graph.source edge) = vertex := by
  constructor
  · intro h
    have h' := Finset.mem_filter.mp h
    simpa [selectedDartsAt, endAt] using h'.2
  · intro h
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, by simpa [endAt] using h⟩

omit [Fintype V] in
private theorem selectedDartsAt_mono
    (graph : EdgeOccurrenceGraph V E)
    {selected larger : Finset E} (hsub : selected ⊆ larger)
    (vertex : V) :
    graph.selectedDartsAt selected vertex ⊆
      graph.selectedDartsAt larger vertex := by
  intro ⟨edge, side⟩ h
  exact (graph.mem_selectedDartsAt_iff larger vertex edge side).mpr
    ⟨hsub ((graph.mem_selectedDartsAt_iff selected vertex edge side).mp h).1,
      ((graph.mem_selectedDartsAt_iff selected vertex edge side).mp h).2⟩

def incidentTo (graph : EdgeOccurrenceGraph V E)
    (selected : Finset E) (vertex : V) : Prop :=
  ∃ edge ∈ selected,
    graph.source edge = vertex ∨ graph.target edge = vertex

omit [Fintype V] in
private theorem selectedDartsAt_nonempty_iff
    (graph : EdgeOccurrenceGraph V E)
    (selected : Finset E) (vertex : V) :
    (graph.selectedDartsAt selected vertex).Nonempty ↔
      graph.incidentTo selected vertex := by
  constructor
  · rintro ⟨⟨edge, side⟩, hdart⟩
    have h := (graph.mem_selectedDartsAt_iff selected vertex edge side).mp hdart
    refine ⟨edge, h.1, ?_⟩
    cases side with
    | false => exact Or.inl (by simpa using h.2)
    | true => exact Or.inr (by simpa using h.2)
  · rintro ⟨edge, hedge, hends⟩
    rcases hends with hs | ht
    · exact ⟨(edge, false),
        (graph.mem_selectedDartsAt_iff selected vertex edge false).mpr
          ⟨hedge, hs⟩⟩
    · exact ⟨(edge, true),
        (graph.mem_selectedDartsAt_iff selected vertex edge true).mpr
          ⟨hedge, ht⟩⟩

omit [Fintype V] in
private theorem saturate_at_vertex
    (graph : EdgeOccurrenceGraph V E)
    (full selected : Finset E) (hsub : selected ⊆ full)
    (vertex : V)
    (hfull : (graph.selectedDartsAt full vertex).card = 2)
    (hselected : graph.incidentTo selected vertex)
    (hnotOne : (graph.selectedDartsAt selected vertex).card ≠ 1)
    (edge : E) (hedge : edge ∈ full)
    (hends : graph.source edge = vertex ∨
      graph.target edge = vertex) :
    edge ∈ selected := by
  by_contra hnot
  have hsubD : graph.selectedDartsAt selected vertex ⊆
      graph.selectedDartsAt full vertex :=
    graph.selectedDartsAt_mono hsub vertex
  have hproperD : graph.selectedDartsAt selected vertex ≠
      graph.selectedDartsAt full vertex := by
    intro heq
    rcases hends with hs | ht
    · have hd : (edge, false) ∈ graph.selectedDartsAt full vertex :=
        (graph.mem_selectedDartsAt_iff full vertex edge false).mpr
          ⟨hedge, hs⟩
      rw [← heq] at hd
      exact hnot ((graph.mem_selectedDartsAt_iff selected vertex edge false).mp hd).1
    · have hd : (edge, true) ∈ graph.selectedDartsAt full vertex :=
        (graph.mem_selectedDartsAt_iff full vertex edge true).mpr
          ⟨hedge, ht⟩
      rw [← heq] at hd
      exact hnot ((graph.mem_selectedDartsAt_iff selected vertex edge true).mp hd).1
  have hstrict : graph.selectedDartsAt selected vertex ⊂
      graph.selectedDartsAt full vertex :=
    Finset.ssubset_iff_subset_ne.mpr ⟨hsubD, hproperD⟩
  have hlt := Finset.card_lt_card hstrict
  have hpos : 0 < (graph.selectedDartsAt selected vertex).card :=
    Finset.card_pos.mpr
      ((graph.selectedDartsAt_nonempty_iff selected vertex).mpr hselected)
  omega

omit [Fintype V] in
private theorem degree_one_gives_leaf
    (graph : EdgeOccurrenceGraph V E)
    (selected : Finset E) (vertex : V)
    (hone : (graph.selectedDartsAt selected vertex).card = 1) :
    ∃ edge ∈ selected,
      ((graph.source edge = vertex ∧ graph.target edge ≠ vertex) ∨
        (graph.target edge = vertex ∧ graph.source edge ≠ vertex)) ∧
      (∀ other ∈ selected,
        graph.source other = vertex ∨ graph.target other = vertex →
          other = edge) := by
  obtain ⟨⟨edge, side⟩, hsingle⟩ := Finset.card_eq_one.mp hone
  have hmem : (edge, side) ∈ graph.selectedDartsAt selected vertex := by
    rw [hsingle]
    simp
  have he := (graph.mem_selectedDartsAt_iff selected vertex edge side).mp hmem
  have hunique : ∀ other ∈ selected,
      graph.source other = vertex ∨ graph.target other = vertex →
        other = edge := by
    intro other hother hends
    rcases hends with hs | ht
    · have hd : (other, false) ∈ graph.selectedDartsAt selected vertex :=
        (graph.mem_selectedDartsAt_iff selected vertex other false).mpr
          ⟨hother, hs⟩
      rw [hsingle] at hd
      exact congrArg Prod.fst (Finset.mem_singleton.mp hd)
    · have hd : (other, true) ∈ graph.selectedDartsAt selected vertex :=
        (graph.mem_selectedDartsAt_iff selected vertex other true).mpr
          ⟨hother, ht⟩
      rw [hsingle] at hd
      exact congrArg Prod.fst (Finset.mem_singleton.mp hd)
  refine ⟨edge, he.1, ?_, hunique⟩
  cases side with
  | false =>
      have hsource : graph.source edge = vertex := by simpa using he.2
      refine Or.inl ⟨hsource, ?_⟩
      intro htarget
      have hd : (edge, true) ∈ graph.selectedDartsAt selected vertex :=
        (graph.mem_selectedDartsAt_iff selected vertex edge true).mpr
          ⟨he.1, htarget⟩
      rw [hsingle] at hd
      have hpair := Finset.mem_singleton.mp hd
      cases hpair
  | true =>
      have htarget : graph.target edge = vertex := by simpa using he.2
      refine Or.inr ⟨htarget, ?_⟩
      intro hsource
      have hd : (edge, false) ∈ graph.selectedDartsAt selected vertex :=
        (graph.mem_selectedDartsAt_iff selected vertex edge false).mpr
          ⟨he.1, hsource⟩
      rw [hsingle] at hd
      have hpair := Finset.mem_singleton.mp hd
      cases hpair

structure RawTwoRegularConnected
    (graph : EdgeOccurrenceGraph V E) (full : Finset E) : Prop where
  nonempty : full.Nonempty
  regular : ∀ vertex : V, graph.incidentTo full vertex →
    (graph.selectedDartsAt full vertex).card = 2
  connected : ∀ u v : V,
    graph.incidentTo full u → graph.incidentTo full v →
      (graph.selectedSetoid full) u v

theorem RawTwoRegularConnected.proper_degree_one
    (graph : EdgeOccurrenceGraph V E) (full selected : Finset E)
    (hc : graph.RawTwoRegularConnected full)
    (hsub : selected ⊆ full) (hne : selected ≠ full)
    (hnonempty : selected.Nonempty) :
    ∃ vertex : V,
      (graph.selectedDartsAt selected vertex).card = 1 := by
  by_contra hnone
  have hnotOne : ∀ vertex : V,
      (graph.selectedDartsAt selected vertex).card ≠ 1 := by
    intro vertex hdegree
    exact hnone ⟨vertex, hdegree⟩
  let P : V → Prop := graph.incidentTo selected
  have hsaturate : ∀ vertex : V, P vertex →
      ∀ edge ∈ full,
        graph.source edge = vertex ∨ graph.target edge = vertex →
          edge ∈ selected := by
    intro vertex hP edge hedge hends
    exact graph.saturate_at_vertex full selected hsub vertex
      (hc.regular vertex (by
        rcases hP with ⟨seed, hseed, hseedEnds⟩
        exact ⟨seed, hsub hseed, hseedEnds⟩))
      hP (hnotOne vertex) edge hedge hends
  have hstepP : ∀ edge ∈ full,
      P (graph.source edge) ↔ P (graph.target edge) := by
    intro edge hedge
    constructor
    · intro hP
      have hselected := hsaturate (graph.source edge) hP edge hedge (Or.inl rfl)
      exact ⟨edge, hselected, Or.inr rfl⟩
    · intro hP
      have hselected := hsaturate (graph.target edge) hP edge hedge (Or.inr rfl)
      exact ⟨edge, hselected, Or.inl rfl⟩
  have hpreserve : ∀ u v : V,
      (graph.selectedSetoid full) u v → (P u ↔ P v) := by
    intro u v h
    induction h with
    | rel u v hstep =>
        obtain ⟨edge, hedge, rfl, rfl⟩ := hstep
        exact hstepP edge hedge
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  obtain ⟨seed, hseed⟩ := hnonempty
  have hstrict : selected ⊂ full :=
    Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
  obtain ⟨missing, hmissing, hmissingNot⟩ := Finset.exists_of_ssubset hstrict
  have hseedP : P (graph.source seed) :=
    ⟨seed, hseed, Or.inl rfl⟩
  have hseedFull : seed ∈ full := hsub hseed
  have hconnected : (graph.selectedSetoid full)
      (graph.source seed) (graph.source missing) :=
    hc.connected (graph.source seed) (graph.source missing)
      ⟨seed, hseedFull, Or.inl rfl⟩
      ⟨missing, hmissing, Or.inl rfl⟩
  have hmissingP : P (graph.source missing) :=
    (hpreserve _ _ hconnected).mp hseedP
  exact hmissingNot
    (hsaturate (graph.source missing) hmissingP missing hmissing (Or.inl rfl))

theorem RawTwoRegularConnected.proper_leaf
    (graph : EdgeOccurrenceGraph V E) (full selected : Finset E)
    (hc : graph.RawTwoRegularConnected full)
    (hsub : selected ⊆ full) (hne : selected ≠ full)
    (hnonempty : selected.Nonempty) :
    ∃ edge ∈ selected, ∃ leaf : V,
      ((graph.source edge = leaf ∧ graph.target edge ≠ leaf) ∨
        (graph.target edge = leaf ∧ graph.source edge ≠ leaf)) ∧
      (∀ other ∈ selected,
        graph.source other = leaf ∨ graph.target other = leaf →
          other = edge) := by
  obtain ⟨leaf, hdegree⟩ :=
    hc.proper_degree_one graph full selected hsub hne hnonempty
  obtain ⟨edge, hedge, hends, hunique⟩ :=
    graph.degree_one_gives_leaf selected leaf hdegree
  exact ⟨edge, hedge, leaf, hends, hunique⟩

theorem RawTwoRegularConnected.active_rank
    (graph : EdgeOccurrenceGraph V E) (full : Finset E)
    (hc : graph.RawTwoRegularConnected full) :
    graph.graphicRank full + 1 =
      Fintype.card {vertex : V // graph.incidentTo full vertex} := by
  classical
  let P : V → Prop := graph.incidentTo full
  let R := graph.selectedSetoid full
  obtain ⟨seed, hseed⟩ := hc.nonempty
  have hbase : P (graph.source seed) :=
    ⟨seed, hseed, Or.inl rfl⟩
  have hpreserve : ∀ u v : V, R u v → (P u ↔ P v) := by
    intro u v h
    induction h with
    | rel u v hstep =>
        obtain ⟨edge, hedge, rfl, rfl⟩ := hstep
        exact ⟨fun _ => ⟨edge, hedge, Or.inr rfl⟩,
          fun _ => ⟨edge, hedge, Or.inl rfl⟩⟩
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have houtside_eq : ∀ u v : V, R u v → ¬ P u → u = v := by
    intro u v h hnot
    by_contra hne
    have hisolated : ∀ edge ∈ full,
        graph.source edge ≠ u ∧ graph.target edge ≠ u := by
      intro edge hedge
      constructor
      · intro hs
        exact hnot ⟨edge, hedge, Or.inl hs⟩
      · intro ht
        exact hnot ⟨edge, hedge, Or.inr ht⟩
    exact (graph.selectedSetoid_not_related_of_isolated
      full u v hisolated (fun h => hne h.symm)) h
  let classify : V → Option {vertex : V // ¬ P vertex} := fun vertex =>
    if h : P vertex then none else some ⟨vertex, h⟩
  have hclassify : ∀ u v : V, R u v → classify u = classify v := by
    intro u v h
    by_cases hu : P u
    · have hv := (hpreserve u v h).mp hu
      simp [classify, hu, hv]
    · have hv : ¬ P v := fun hp => hu ((hpreserve u v h).mpr hp)
      have heq := houtside_eq u v h hu
      subst v
      rfl
  let equiv : Quotient R ≃ Option {vertex : V // ¬ P vertex} := {
    toFun := Quotient.lift classify hclassify
    invFun := fun result => match result with
      | none => Quotient.mk R (graph.source seed)
      | some vertex => Quotient.mk R vertex.1
    left_inv := by
      intro component
      induction component using Quotient.inductionOn with
      | _ vertex =>
        by_cases hv : P vertex
        · have hconn : R (graph.source seed) vertex :=
            hc.connected (graph.source seed) vertex hbase hv
          simp only [Quotient.lift_mk]
          simp [classify, hv]
          exact Quotient.sound hconn
        · simp [classify, hv]
    right_inv := by
      intro result
      cases result with
      | none => simp [classify, hbase]
      | some vertex => simp [classify, vertex.property] }
  have hquotient : graph.componentCount full =
      1 + Fintype.card {vertex : V // ¬ P vertex} := by
    unfold componentCount
    rw [Fintype.card_congr equiv]
    rw [Fintype.card_option]
    omega
  have hsplit := Fintype.card_subtype_compl P
  have hactiveLE := Fintype.card_subtype_le P
  have hactivePos : 0 < Fintype.card {vertex : V // P vertex} :=
    Fintype.card_pos_iff.mpr ⟨⟨graph.source seed, hbase⟩⟩
  unfold graphicRank
  dsimp [P] at hquotient hsplit hactiveLE hactivePos
  omega

theorem RawTwoRegularConnected.edge_card_eq_active_card
    (graph : EdgeOccurrenceGraph V E) (full : Finset E)
    (hc : graph.RawTwoRegularConnected full) :
    full.card = Fintype.card {vertex : V // graph.incidentTo full vertex} := by
  classical
  let P : V → Prop := graph.incidentTo full
  let allDarts : Finset (E × Bool) :=
    full.product (Finset.univ : Finset Bool)
  have hfiber (vertex : V) :
      (allDarts.filter fun dart => graph.endAt dart = vertex) =
        graph.selectedDartsAt full vertex := by
    ext ⟨edge, side⟩
    constructor
    · intro h
      obtain ⟨hprod, hend⟩ := Finset.mem_filter.mp h
      have hedge := (Finset.mem_product.mp hprod).1
      exact (graph.mem_selectedDartsAt_iff full vertex edge side).mpr
        ⟨hedge, by simpa [endAt] using hend⟩
    · intro h
      obtain ⟨hedge, hend⟩ :=
        (graph.mem_selectedDartsAt_iff full vertex edge side).mp h
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_product.mpr ⟨hedge, Finset.mem_univ _⟩, ?_⟩
      simpa [endAt] using hend
  have hsum : allDarts.card =
      ∑ vertex : V, (graph.selectedDartsAt full vertex).card := by
    have h := Finset.card_eq_sum_card_fiberwise
      (s := allDarts) (t := (Finset.univ : Finset V))
      (f := graph.endAt) (by intro dart hd; simp)
    simpa only [hfiber] using h
  have hdegree (vertex : V) :
      (graph.selectedDartsAt full vertex).card =
        if P vertex then 2 else 0 := by
    by_cases hv : P vertex
    · simp [hv, hc.regular vertex hv]
    · have hempty : graph.selectedDartsAt full vertex = ∅ := by
        apply Finset.not_nonempty_iff_eq_empty.mp
        intro hnonempty
        exact hv ((graph.selectedDartsAt_nonempty_iff full vertex).mp hnonempty)
      simp [hv, hempty]
  have hcount :
      (∑ vertex : V, (graph.selectedDartsAt full vertex).card) =
        2 * Fintype.card {vertex : V // P vertex} := by
    simp_rw [hdegree]
    simp [Finset.sum_ite, Fintype.card_subtype, Nat.mul_comm]
  have hproduct : allDarts.card = 2 * full.card := by
    simp [allDarts, Nat.mul_comm]
  dsimp [P] at hcount
  omega

theorem RawTwoRegularConnected.full_rank
    (graph : EdgeOccurrenceGraph V E) (full : Finset E)
    (hc : graph.RawTwoRegularConnected full) :
    graph.graphicRank full + 1 = full.card := by
  rw [hc.edge_card_eq_active_card graph full]
  exact hc.active_rank graph full

/-- Every proper edge subset is independent in the graphic matroid.
The proof deletes a degree-one edge until the subset is empty. -/
theorem RawTwoRegularConnected.proper_rank
    (graph : EdgeOccurrenceGraph V E) (full : Finset E)
    (hc : graph.RawTwoRegularConnected full) :
    ∀ subset ⊆ full, subset ≠ full →
      graph.graphicRank subset = subset.card := by
  intro subset
  refine Finset.strongInductionOn subset ?_
  intro subset ih hsub hne
  by_cases hempty : subset = ∅
  · subst subset
    simp [graphicRank, componentCount_empty]
  have hnonempty : subset.Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
  obtain ⟨edge, hedge, leaf, hends, hunique⟩ :=
    hc.proper_leaf graph full subset hsub hne hnonempty
  have heraseSub : subset.erase edge ⊆ full :=
    (Finset.erase_subset edge subset).trans hsub
  have heraseNe : subset.erase edge ≠ full := by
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

/-- Every connected 2-regular component has a redundant closing
occurrence. This follows from the full and proper rank equations. -/
theorem RawTwoRegularConnected.closing_edge
    (graph : EdgeOccurrenceGraph V E) (full : Finset E)
    (hc : graph.RawTwoRegularConnected full) :
    ∃ edge ∈ full,
      (graph.selectedSetoid (full.erase edge))
        (graph.source edge) (graph.target edge) := by
  obtain ⟨edge, hedge⟩ := hc.nonempty
  refine ⟨edge, hedge, ?_⟩
  have heraseNe : full.erase edge ≠ full := by
    intro heq
    have hnot : edge ∉ full.erase edge := by simp
    rw [heq] at hnot
    exact hnot hedge
  have hproper := hc.proper_rank graph full
    (full.erase edge) (Finset.erase_subset edge full) heraseNe
  have hfull := hc.full_rank graph full
  by_contra hnotRelated
  have hbridge := graph.graphicRank_insert_eq_add_one_of_unrelated
    (full.erase edge) edge hnotRelated
  rw [Finset.insert_erase hedge, hproper] at hbridge
  have hcard := Finset.card_erase_add_one hedge
  omega

/-- The raw connected 2-regular hypothesis yields the orientation-free
graphic circuit certificate. -/
theorem RawTwoRegularConnected.toGraphicCircuit
    (graph : EdgeOccurrenceGraph V E) (full : Finset E)
    (hc : graph.RawTwoRegularConnected full) :
    graph.GraphicCircuit full := by
  exact ⟨hc.nonempty,
    (fun subset hsub hne hnonempty =>
      hc.proper_leaf graph full subset hsub hne hnonempty),
    hc.closing_edge graph full⟩

/-- The intrinsic flow coefficient of a connected 2-regular selected
component is `q - 1`. -/
theorem flowSupportCoefficient_twoRegularConnected
    (graph : EdgeOccurrenceGraph V E) (q : ℤ)
    (full : Finset E) (hc : graph.RawTwoRegularConnected full) :
    flowSupportCoefficient q graph.graphicRank full = q - 1 := by
  exact flowSupportCoefficient_singleCycle q graph.graphicRank full
    hc.nonempty (hc.proper_rank graph full) (hc.full_rank graph full)

/-- A list of pairwise vertex-separated connected 2-regular
components, with every edge occurrence in the selected graph named
in exactly one component. -/
inductive TwoRegularConnectedFamily (graph : EdgeOccurrenceGraph V E) :
    List (Finset E) → Prop
  | nil : TwoRegularConnectedFamily graph []
  | cons (cycle : Finset E) (rest : List (Finset E))
      (regularConnected : graph.RawTwoRegularConnected cycle)
      (P : V → Prop)
      (headSide : ∀ edge ∈ cycle,
        P (graph.source edge) ∧ P (graph.target edge))
      (tailSide : ∀ edge ∈ flowCycleFamilyEdges rest,
        ¬ P (graph.source edge) ∧ ¬ P (graph.target edge))
      (tail : TwoRegularConnectedFamily graph rest) :
      TwoRegularConnectedFamily graph (cycle :: rest)

theorem TwoRegularConnectedFamily.toGraphicCircuitFamily
    (graph : EdgeOccurrenceGraph V E)
    (cycles : List (Finset E))
    (hfamily : graph.TwoRegularConnectedFamily cycles) :
    graph.GraphicCircuitFamily cycles := by
  induction hfamily with
  | nil => exact GraphicCircuitFamily.nil
  | cons cycle rest hc P hhead htail _ ih =>
      exact GraphicCircuitFamily.cons cycle rest
        (hc.toGraphicCircuit graph cycle) P hhead htail ih

/-- Raw connected 2-regular components supply all hypotheses of
`FlowCycleFamily`, including nullity additivity. -/
theorem TwoRegularConnectedFamily.to_flowCycleFamily
    (graph : EdgeOccurrenceGraph V E)
    (cycles : List (Finset E))
    (hfamily : graph.TwoRegularConnectedFamily cycles) :
    FlowCycleFamily graph.graphicRank cycles := by
  exact (hfamily.toGraphicCircuitFamily graph cycles).to_flowCycleFamily
    graph cycles

/-- Generic flow factor theorem for a selected finite multigraph
decomposed into vertex-separated connected 2-regular components.
Loops and parallel pairs are allowed by the edge-end degree count. -/
theorem flowSupportCoefficient_twoRegularDecomposition
    (graph : EdgeOccurrenceGraph V E) (q : ℤ)
    (selected : Finset E) (cycles : List (Finset E))
    (hselected : selected = flowCycleFamilyEdges cycles)
    (hfamily : graph.TwoRegularConnectedFamily cycles) :
    flowSupportCoefficient q graph.graphicRank selected =
      (q - 1) ^ cycles.length := by
  exact graph.flowSupportCoefficient_of_graphicCircuitDecomposition
    q selected cycles hselected
    (hfamily.toGraphicCircuitFamily graph cycles)

end Undec.Core.Holant.Problem.EdgeOccurrenceGraph
