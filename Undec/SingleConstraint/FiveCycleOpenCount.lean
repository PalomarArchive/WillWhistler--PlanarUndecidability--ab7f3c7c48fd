module

public import Undec.Network.InternalConnectivity
public import Undec.Network.RankOneCSP
public import Undec.SingleConstraint.FiveCyclePowerCount

/-! A copy bound for open networks of the cube of the five-cycle tensor. -/

@[expose] public section

namespace Undec.SingleConstraint

open Undec.Core.Holant.Source (MapCode)
open scoped BigOperators

private theorem sidePorts_length_eq_sum {e : ℕ} (rows : List (Row e)) :
    (sidePorts rows).length = ∑ r : Fin rows.length, (rows.get r).ports.length := by
  rw [sidePorts, List.length_flatMap]
  exact (Fin.sum_univ_fun_getElem rows fun row => row.ports.length).symm

private theorem port_and_boundary_count {c : Code} {q : ℕ} {p : Palette Qbar q}
    (wf : c.WellFormed p) :
    (sidePorts c.left).length + (sidePorts c.right).length + c.legs.length = 2 * c.edgeCount := by
  let rows := c.legs.reverse :: c.vertexDartRows
  have complete := c.closedDartRows_vertexRows wf
  have allDarts : rows.flatten.toFinset = Finset.univ := by
    ext d
    exact ⟨fun _ => Finset.mem_univ _, fun _ => List.mem_toFinset.mpr (complete.covers d)⟩
  have count := List.toFinset_card_of_nodup complete.nodup
  change rows.flatten.toFinset.card = rows.flatten.length at count
  rw [allDarts, Finset.card_univ] at count
  change Fintype.card (Fin c.edgeCount × Bool) =
    (c.legs.reverse :: c.vertexDartRows).flatten.length at count
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, List.flatten_cons,
    c.flatten_vertexDartRows, List.length_append, List.length_append, List.length_reverse,
    List.length_map, List.length_map] at count
  omega

private theorem copy_bound_with_excess
    {c : Code} {q : ℕ} {p : Palette Qbar q} (wf : c.WellFormed p)
    (plane : c.IsPlane) (components : 0 < (c.toMapCode wf).componentCount)
    (leftArity : ∀ row ∈ c.left, row.ports.length = 15)
    {excess : ℕ} (rightPorts : 2 * c.right.length ≤ (sidePorts c.right).length + excess)
    (a : Fin c.edgeCount → ZMod 5)
    (constant : ∀ row ∈ c.right, ∀ e ∈ row.ports, ∀ e' ∈ row.ports, a e = a e')
    (support : ∀ row ∈ c.left, ∀ i : Fin row.ports.length,
      a (row.ports.get i) = (i.val : ZMod 5) ∨ a (row.ports.get i) = (i.val : ZMod 5) + 2) :
    c.left.length + 2 ≤ c.legs.length + excess := by
  have faces := five_mul_faceCount_le_of_open_cycle_support wf 15 (by decide)
    leftArity a constant support
  have incidences := port_and_boundary_count wf
  have leftPorts : (sidePorts c.left).length = 15 * c.left.length := by
    rw [sidePorts_length_eq_sum]
    simp_rw [fun r : Fin c.left.length => leftArity _ (List.get_mem c.left r)]
    simp [Nat.mul_comm]
  have vertices : (c.toMapCode wf).vertexCount ≤ c.left.length + c.right.length + 1 := by
    rw [c.toMapCode_vertexCount wf]
    unfold Code.vertexCount
    refine Nat.add_le_add
      (Nat.add_le_add (List.length_filter_le _ c.left) (List.length_filter_le _ c.right)) ?_
    split <;> decide
  have euler := ((c.isPlane_iff_toMapCode wf).mp plane).2
  rw [MapCode.eulerCharacteristic, c.toMapCode_edgeCount wf] at euler
  omega

/-- Euler's formula bounds the number of arity-fifteen constraints in a
connected plane gadget when every variable has degree at least two. -/
theorem cube_gadget_copy_bound_of_cycle_support
    {c : Code} {q : ℕ} {p : Palette Qbar q} (wf : c.WellFormed p)
    (plane : c.IsPlane) (connected : (c.toMapCode wf).componentCount = 1)
    (leftArity : ∀ row ∈ c.left, row.ports.length = 15)
    (degree : ∀ row ∈ c.right, 2 ≤ row.ports.length)
    (a : Fin c.edgeCount → ZMod 5)
    (constant : ∀ row ∈ c.right, ∀ e ∈ row.ports, ∀ e' ∈ row.ports, a e = a e')
    (support : ∀ row ∈ c.left, ∀ i : Fin row.ports.length,
      a (row.ports.get i) = (i.val : ZMod 5) ∨ a (row.ports.get i) = (i.val : ZMod 5) + 2) :
    c.left.length + 2 ≤ c.legs.length := by
  have components : 0 < (c.toMapCode wf).componentCount := connected.symm ▸ Nat.one_pos
  have rightPorts : 2 * c.right.length ≤ (sidePorts c.right).length + 0 := by
    rw [add_zero, sidePorts_length_eq_sum]
    calc
      _ = ∑ _r : Fin c.right.length, 2 := by simp [Nat.mul_comm]
      _ ≤ _ := Finset.sum_le_sum (fun r _ => degree _ (List.get_mem c.right r))
  simpa only [add_zero] using
    copy_bound_with_excess wf plane components leftArity rightPorts a constant support

private noncomputable abbrev cubeFactor (i : Fin 15) := cycleDifference (i.val : ZMod 5)

private theorem cube_left_arity {c : Code} (wf : c.WellFormed (cspPalette (fiveCyclePower 3)))
    {row : Row c.edgeCount} (hr : row ∈ c.left) : row.ports.length = 15 :=
  Code.rankOneCSP_left_arity cubeFactor wf hr

private theorem cube_edgeCount_pos {c : Code} (wf : c.WellFormed (cspPalette (fiveCyclePower 3)))
    (active : 0 < c.left.length) : 0 < c.edgeCount := by
  let row := c.left.get ⟨0, active⟩
  have len : row.ports.length = 15 := cube_left_arity wf (List.get_mem c.left ⟨0, active⟩)
  exact Nat.zero_lt_of_lt (row.ports.get ⟨0, by omega⟩).isLt

private theorem cube_supported_residues {c : Code} (wf : c.WellFormed (cspPalette (fiveCyclePower 3)))
    (x : Fin c.legs.length → Fin 5) (value : gadgetValue (cspPalette (fiveCyclePower 3)) c x ≠ 0) :
    ∃ a : Fin c.edgeCount → ZMod 5,
      (∀ row ∈ c.right, ∀ e ∈ row.ports, ∀ e' ∈ row.ports, a e = a e') ∧
      (∀ row ∈ c.left, ∀ i : Fin row.ports.length,
        a (row.ports.get i) = (i.val : ZMod 5) ∨ a (row.ports.get i) = (i.val : ZMod 5) + 2) := by
  obtain ⟨a, _, constant, support⟩ := Code.rankOneCSP_gadget_exists_supported cubeFactor wf x value
  refine ⟨fun e => (a e).val, fun row hr e he e' he' => congrArg (fun b : Fin 5 => (b.val : ZMod 5))
    (constant row hr e he e' he'), ?_⟩
  intro row hr i
  have nonzero : cycleDifference (i.val : ZMod 5) (a (row.ports.get i)) ≠ 0 := support row hr i
  exact (cycleDifference_ne_zero_iff _ _).1 nonzero

/-- A nonzero pinned cube gadget has at most `n - 2` copies when the closed
rotation map is connected and every variable meets a constraint. -/
theorem fiveCycleCube_gadget_copy_bound {c : Code}
    (wf : c.WellFormed (cspPalette (fiveCyclePower 3))) (plane : c.IsPlane)
    (connected : (c.toMapCode wf).componentCount = 1)
    (touchesConstraint : ∀ row ∈ c.right, ∃ e ∈ row.ports, (e, false) ∉ c.legs)
    (x : Fin c.legs.length → Fin 5) (value : gadgetValue (cspPalette (fiveCyclePower 3)) c x ≠ 0) :
    c.left.length + 2 ≤ c.legs.length := by
  obtain ⟨a, constant, support⟩ := cube_supported_residues wf x value
  have degree := Code.rankOneCSP_gadget_right_degree cubeFactor wf x
    (fun i => cycleDifference_sum (i.val : ZMod 5)) touchesConstraint value
  exact cube_gadget_copy_bound_of_cycle_support wf plane connected
    (fun _ hr => cube_left_arity wf hr) degree a constant support

/-- A connected gadget with a nonzero pinned value and at least one cube
constraint has at most `n - 2` copies, where `n` is its boundary length. -/
theorem fiveCycleCube_connected_gadget_copy_bound {c : Code}
    (wf : c.WellFormed (cspPalette (fiveCyclePower 3))) (plane : c.IsPlane)
    (connected : c.internalGraph.Connected) (active : 0 < c.left.length)
    (x : Fin c.legs.length → Fin 5) (value : gadgetValue (cspPalette (fiveCyclePower 3)) c x ≠ 0) :
    c.left.length + 2 ≤ c.legs.length := by
  exact fiveCycleCube_gadget_copy_bound wf plane
    (Code.internalGraph_connected_toMapCode_componentCount wf connected (cube_edgeCount_pos wf active))
    (Code.internalGraph_connected_touchesConstraint wf connected active) x value

private def atBoundary (c : Code) (e : Fin c.edgeCount) : Bool := decide ((e, false) ∈ c.legs)

private theorem right_boundary_ports_le {c : Code} {q : ℕ} {p : Palette Qbar q}
    (wf : c.WellFormed p) : (sidePorts c.right).countP (atBoundary c) ≤ c.legs.length := by
  let dangling := ((sidePorts c.right).filter (atBoundary c)).map (Code.tagDart false)
  have unique : (sidePorts c.right).Nodup := by
    refine List.nodup_iff_count_le_one.mpr fun e => ?_
    have count := (wf.2.2 e).2.1
    omega
  have nodup : dangling.Nodup := (unique.filter _).map (fun _ _ h => congrArg Prod.fst h)
  have subset : dangling ⊆ c.legs := by
    intro d hd
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd
    exact of_decide_eq_true (List.mem_filter.mp he).2
  have bound := (List.subperm_of_subset nodup subset).length_le
  simpa only [dangling, List.length_map, List.countP_eq_length_filter] using bound

private theorem port_excess_sum {e : ℕ} (rows : List (Row e)) (boundary : Fin e → Bool)
    (perRow : ∀ row ∈ rows, 2 ≤ row.ports.length + row.ports.countP boundary) :
    2 * rows.length ≤ (sidePorts rows).length + (sidePorts rows).countP boundary := by
  induction rows with
  | nil => simp [sidePorts]
  | cons row rest ih =>
    have head := perRow row List.mem_cons_self
    have tail := ih (fun r hr => perRow r (List.mem_cons_of_mem _ hr))
    simp only [sidePorts, List.flatMap_cons, List.length_append, List.countP_append, List.length_cons]
      at tail ⊢
    omega

private theorem cube_right_ports_with_boundary {c : Code}
    (wf : c.WellFormed (cspPalette (fiveCyclePower 3)))
    (x : Fin c.legs.length → Fin 5) (value : gadgetValue (cspPalette (fiveCyclePower 3)) c x ≠ 0) :
    2 * c.right.length ≤ (sidePorts c.right).length + c.legs.length := by
  have perRow (row : Row c.edgeCount) (hr : row ∈ c.right) :
      2 ≤ row.ports.length + row.ports.countP (atBoundary c) := by
    by_cases degree : 2 ≤ row.ports.length
    · omega
    have positive : 0 < row.ports.length := by
      rcases wf.2.1 row hr with ⟨label, _⟩ | equality
      · change row.label < 0 at label
        omega
      · exact List.length_pos_of_ne_nil equality.2.2
    have unary : row.ports.length = 1 := by omega
    obtain ⟨e, ports⟩ := List.length_eq_one_iff.mp unary
    have external : (e, false) ∈ c.legs := by
      by_contra internal
      have lower := Code.rankOneCSP_gadget_right_degree_of_touch cubeFactor wf x
        (fun i => cycleDifference_sum (i.val : ZMod 5)) hr
        ⟨e, ports.symm ▸ List.mem_singleton_self e, internal⟩ value
      omega
    simp [ports, atBoundary, external]
  exact (port_excess_sum c.right (atBoundary c) perRow).trans
    (Nat.add_le_add_left (right_boundary_ports_le wf) _)

/-- Even in a disconnected gadget, a nonzero pinned value bounds the number
of cube copies by twice the boundary length. A unary variable in such a
gadget contributes a distinct boundary incidence. -/
theorem fiveCycleCube_gadget_linear_bound {c : Code}
    (wf : c.WellFormed (cspPalette (fiveCyclePower 3))) (plane : c.IsPlane)
    (x : Fin c.legs.length → Fin 5) (value : gadgetValue (cspPalette (fiveCyclePower 3)) c x ≠ 0) :
    c.left.length ≤ 2 * c.legs.length := by
  by_cases active : 0 < c.left.length
  · have components : 0 < (c.toMapCode wf).componentCount := by
      rw [c.toMapCode_componentCount wf]
      let component := MulAction.orbitRel.Quotient
        (Subgroup.closure {c.canonicalRotation wf, flipPerm c}) (Dart c)
      let dart : Dart c := (⟨0, cube_edgeCount_pos wf active⟩, false)
      let : Nonempty component := ⟨Quotient.mk _ dart⟩
      change 0 < Nat.card component
      exact Nat.card_pos
    obtain ⟨a, constant, support⟩ := cube_supported_residues wf x value
    have bound := copy_bound_with_excess wf plane components (fun _ hr => cube_left_arity wf hr)
      (cube_right_ports_with_boundary wf x value) a constant support
    omega
  · omega

/-- The cube vanishes in closed networks and has a linear copy bound on all
nonzero planar gadgets. -/
theorem fiveCycleCube_inert : (cspPalette (fiveCyclePower 3)).Inert (fun i => i == 0) := by
  constructor
  · intro i _ c network present
    obtain ⟨row, hr, _⟩ := present
    have active : 0 < c.left.length := List.length_pos_of_ne_nil (List.ne_nil_of_mem hr)
    exact fiveCyclePower_vanishes (m := 3) (by decide) network active
  · refine ⟨2, by norm_num, fun c wf plane x value => ?_⟩
    have bound := fiveCycleCube_gadget_linear_bound wf plane x value
    exact_mod_cast List.countP_le_length.trans bound

end Undec.SingleConstraint
