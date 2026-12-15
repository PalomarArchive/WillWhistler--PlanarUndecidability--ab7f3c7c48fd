module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Undec.Network.Pictures

/-! Connectedness of an open network before its boundary is joined at the
outer vertex. -/

@[expose] public section

namespace Undec.Code

open Undec.Core.Holant.Source (PermutationSystem)

/-- A constraint or a structural vertex of the network. -/
abbrev InternalVertex (c : Code) := Fin c.left.length ⊕ Fin c.right.length

/-- The darts occurring at an internal vertex. -/
def internalVertexDarts (c : Code) : c.InternalVertex → List (Dart c)
  | .inl row => (c.left.get row).ports.map (tagDart false)
  | .inr row => (c.right.get row).ports.map (tagDart true)

/-- The underlying graph of the internal vertices. Two vertices are adjacent
when an edge joins their rows. Dangling edges do not create adjacencies. -/
def internalGraph (c : Code) : SimpleGraph c.InternalVertex where
  Adj
    | .inl l, .inr r => ∃ e, e ∈ (c.left.get l).ports ∧ e ∈ (c.right.get r).ports
    | .inr r, .inl l => ∃ e, e ∈ (c.left.get l).ports ∧ e ∈ (c.right.get r).ports
    | _, _ => False
  symm := ⟨by intro u v h; cases u <;> cases v <;> exact h⟩
  loopless := ⟨by intro v h; cases v <;> exact h⟩

/-- In a connected gadget with a constraint, each structural vertex has an
edge whose other end is at a constraint. -/
theorem internalGraph_connected_touchesConstraint {c : Code} {q : ℕ} {p : Palette Qbar q}
    (wf : c.WellFormed p) (connected : c.internalGraph.Connected) (active : 0 < c.left.length) :
    ∀ row ∈ c.right, ∃ e ∈ row.ports, (e, false) ∉ c.legs := by
  intro row hrow
  obtain ⟨r, rfl⟩ := List.mem_iff_get.mp hrow
  let l : Fin c.left.length := ⟨0, active⟩
  have adjacent : ∃ v, c.internalGraph.Adj (.inr r) v := by
    obtain ⟨walk⟩ := connected (.inr r) (.inl l)
    cases walk with
    | cons step _ => exact ⟨_, step⟩
  obtain ⟨v, adjacent⟩ := adjacent
  rcases v with l' | r'
  · obtain ⟨e, leftPort, rightPort⟩ := adjacent
    refine ⟨e, rightPort, fun dangling => ?_⟩
    have leftCount : 0 < (sidePorts c.left).count e :=
      List.count_pos_iff.mpr (List.mem_flatMap.mpr ⟨_, List.get_mem c.left l', leftPort⟩)
    have boundaryCount := List.count_pos_iff.mpr dangling
    have units := (wf.2.2 e).1
    omega
  · exact adjacent.elim

private theorem internalVertexDarts_mem (c : Code) (v : c.InternalVertex) :
    c.internalVertexDarts v ∈ c.vertexDartRows := by
  rcases v with l | r
  · exact List.mem_append_left _ (List.mem_map_of_mem (List.get_mem c.left l))
  · exact List.mem_append_right _ (List.mem_map_of_mem (List.get_mem c.right r))

private theorem internalVertexDarts_cover {c : Code} {q : ℕ} {p : Palette Qbar q}
    (wf : c.WellFormed p) {d : Dart c} (internal : d ∉ c.legs) :
    ∃ v, d ∈ c.internalVertexDarts v := by
  obtain ⟨row, hrow, hd⟩ := List.mem_flatten.mp ((c.closedDartRows_vertexRows wf).covers d)
  rcases List.mem_cons.mp hrow with rfl | hrow
  · exact (internal (List.mem_reverse.mp hd)).elim
  rcases List.mem_append.mp hrow with left | right
  · obtain ⟨source, hs, rfl⟩ := List.mem_map.mp left
    obtain ⟨l, rfl⟩ := List.mem_iff_get.mp hs
    exact ⟨.inl l, hd⟩
  · obtain ⟨source, hs, rfl⟩ := List.mem_map.mp right
    obtain ⟨r, rfl⟩ := List.mem_iff_get.mp hs
    exact ⟨.inr r, hd⟩

private theorem adjacent_darts {c : Code} {u v : c.InternalVertex}
    (adjacent : c.internalGraph.Adj u v) :
    ∃ d ∈ c.internalVertexDarts u, flipPerm c d ∈ c.internalVertexDarts v := by
  rcases u with l | r <;> rcases v with l' | r'
  · exact adjacent.elim
  · obtain ⟨e, hl, hr⟩ := adjacent
    exact ⟨(e, false), List.mem_map_of_mem hl, List.mem_map_of_mem hr⟩
  · obtain ⟨e, hl, hr⟩ := adjacent
    exact ⟨(e, true), List.mem_map_of_mem hr, List.mem_map_of_mem hl⟩
  · exact adjacent.elim

private theorem flip_not_boundary_of_boundary {c : Code} {q : ℕ} {p : Palette Qbar q}
    (wf : c.WellFormed p) {d : Dart c} (boundary : d ∈ c.legs) : flipPerm c d ∉ c.legs := by
  rcases d with ⟨e, side⟩
  have units := (wf.2.2 e).2.2
  cases side
  · change (e, true) ∉ c.legs
    intro also
    have left := List.count_pos_iff.mpr boundary
    have right := List.count_pos_iff.mpr also
    omega
  · change (e, false) ∉ c.legs
    intro also
    have left := List.count_pos_iff.mpr also
    have right := List.count_pos_iff.mpr boundary
    omega

/-- Joining the boundary at the outer vertex preserves the connectedness of
a gadget with at least one edge. -/
theorem internalGraph_connected_toMapCode_componentCount {c : Code} {q : ℕ} {p : Palette Qbar q}
    (wf : c.WellFormed p) (connected : c.internalGraph.Connected) (hasEdge : 0 < c.edgeCount) :
    (c.toMapCode wf).componentCount = 1 := by
  classical
  let system : PermutationSystem (Dart c) := ⟨c.canonicalRotation wf, flipPerm c⟩
  have pairPath (d : Dart c) : system.Connected d (flipPerm c d) :=
    system.connected_of_right_sameCycle ⟨1, by simp [system]⟩
  have sameVertex (v : c.InternalVertex) {d e : Dart c}
      (hd : d ∈ c.internalVertexDarts v) (he : e ∈ c.internalVertexDarts v) :
      system.Connected d e :=
    system.connected_of_left_sameCycle (Network.sameCycle_of_mem_vertexRow
      (c.closedDartRows_vertexRows wf) (List.mem_cons_of_mem _ (internalVertexDarts_mem c v)) hd he)
  have walkPath {u v : c.InternalVertex} (walk : c.internalGraph.Walk u v)
      {d e : Dart c} (hd : d ∈ c.internalVertexDarts u) (he : e ∈ c.internalVertexDarts v) :
      system.Connected d e := by
    induction walk generalizing d with
    | nil => exact sameVertex _ hd he
    | cons adj _ ih =>
      obtain ⟨f, hf, hf'⟩ := adjacent_darts adj
      exact Relation.EqvGen.trans _ _ _ (sameVertex _ hd hf)
        (Relation.EqvGen.trans _ _ _ (pairPath f) (ih hf' he))
  have reachesInternal (d : Dart c) :
      ∃ v e, e ∈ c.internalVertexDarts v ∧ system.Connected d e := by
    by_cases outer : d ∈ c.legs
    · obtain ⟨v, hv⟩ := internalVertexDarts_cover wf (flip_not_boundary_of_boundary wf outer)
      exact ⟨v, flipPerm c d, hv, pairPath d⟩
    · obtain ⟨v, hv⟩ := internalVertexDarts_cover wf outer
      exact ⟨v, d, hv, Relation.EqvGen.refl _⟩
  have allDarts (d e : Dart c) : system.Connected d e := by
    obtain ⟨u, d', hd', hd⟩ := reachesInternal d
    obtain ⟨v, e', he', he⟩ := reachesInternal e
    obtain ⟨walk⟩ := connected u v
    exact Relation.EqvGen.trans _ _ _ hd
      (Relation.EqvGen.trans _ _ _ (walkPath walk hd' he') (Relation.EqvGen.symm _ _ he))
  let dart : Dart c := (⟨0, hasEdge⟩, false)
  have count : system.componentCount = 1 := by
    unfold PermutationSystem.componentCount
    apply Nat.card_eq_one_iff_unique.mpr
    refine ⟨⟨fun a b => ?_⟩, ⟨Quotient.mk _ dart⟩⟩
    exact Quotient.inductionOn₂ a b fun d e => Quotient.sound (allDarts d e)
  let map := c.toMapCode wf
  let well := c.toMapCode_wellFormed wf
  have iso : system.Isomorphism (map.componentPermutationSystem well) :=
    ⟨c.dartNumber, fun d => (c.toMapCode_rotation wf d).symm,
      fun d => (c.toMapCode_pairing wf d).symm⟩
  rw [← map.componentPermutationSystem_componentCount well, ← iso.componentCount_eq]
  exact count

end Undec.Code
