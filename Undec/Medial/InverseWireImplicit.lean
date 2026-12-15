module

public import Undec.Medial.InverseWireCorollary
public import Undec.Network.FiniteEqualityHardness

/-! Inverse-wire hardness for structural palettes with implicit equalities. -/

@[expose] public section

namespace Undec.Medial

open scoped Matrix

/-- Corollary 4.6, allowing equality vertices of every positive arity.
When the wire is available as an implicit equality, it is the binary one. -/
theorem inverseWire_cap_results_of_availableWire {q : ℕ} (domain : 2 ≤ q) {S : Palette Qbar q}
    (B : Matrix (Fin q) (Fin q) Qbar) (symmetric : B.transpose = B) (invertible : IsUnit B.det)
    (wire : matrixWire B ∈ S.right ∨ (S.equalities = true ∧ matrixWire B = equality Qbar q 2))
    {c : Code} {factor : Qbar} (nonzero : factor ≠ 0)
    (cap : c.Realizes S (fun a => factor * (inverseLoopTensor B).table a)) :
    (∃ label : ℕ, let t := (c.closeBoundaryTail 2 label).closeBoundaryTail 0 label
      t.IsNetwork S ∧ holant S t ≠ 0) ∧ S.SharpPHard ∧ ¬S.FiniteType := by
  cases mode : S.equalities with
  | false =>
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp (wire.resolve_right (by simp [mode]))
    obtain ⟨network, _, value, hard, infinite⟩ :=
      inverseWire_cap_results domain mode B symmetric invertible j hj nonzero cap
    exact ⟨⟨j.val, network, value⟩, hard, infinite⟩
  | true =>
    let arities := c.right.map fun row => row.ports.length
    let bound := max 2 arities.sum
    let p := S.listEqualities bound
    let g := c.listEqualities S.right.length
    have width (r : Row c.edgeCount) (mem : r ∈ c.right) : r.ports.length ≤ bound := by
      have arity : r.ports.length ∈ arities := List.mem_map.mpr ⟨r, mem, rfl⟩
      exact (List.le_sum_of_mem arity).trans (le_max_right _ _)
    have listed : g.Realizes p (fun a => factor * (inverseLoopTensor B).table a) := cap.listEqualities width
    have available : ∃ j : Fin p.right.length, p.right.get j = matrixWire B := by
      rcases wire with mem | ⟨_, binary⟩
      · obtain ⟨i, hi⟩ := List.mem_iff_get.mp mem
        obtain ⟨h, same⟩ := S.listEqualities_get_listed bound i.isLt
        exact ⟨⟨i.val, h⟩, same.trans hi⟩
      · have range : 1 < bound := lt_of_lt_of_le (by decide : 1 < 2) (le_max_left _ _)
        obtain ⟨h, same⟩ := S.listEqualities_get_equality bound range
        exact ⟨⟨_, h⟩, same.trans binary.symm⟩
    obtain ⟨j, hj⟩ := available
    let t := (g.closeBoundaryTail 2 j.val).closeBoundaryTail 0 j.val
    obtain ⟨network, _, value, _, infinite⟩ :=
      inverseWire_cap_results domain rfl B symmetric invertible j hj nonzero listed
    obtain ⟨network', same⟩ := Code.unlistEqualities_results (c := t) mode network
    refine ⟨⟨min j.val S.right.length, ?_⟩, ⟨S.presented, ?_⟩,
      fun finite => infinite (finite.listEqualities bound mode)⟩
    · simpa only [t, g, Code.unlistEqualities_closeBoundaryTail,
        Code.unlistEqualities_listEqualities cap.wellFormed] using And.intro network' (same.trans_ne value)
    intro P denotes
    have denotation : (P.listEqualities bound).denotation = p := by
      change (P.palette.listEqualities bound).map P.intoQbar = _
      rw [Palette.map_listEqualities]
      exact congrArg (fun S : Palette Qbar q => S.listEqualities bound) denotes
    have hard := inverseWire_truthTableHard_of_cap (P.listEqualities bound) denotation rfl domain
      B symmetric invertible (hj ▸ List.get_mem p.right j) nonzero listed
    have implicit : P.palette.equalities = true := (congrArg Palette.equalities denotes).trans mode
    exact (hard.of_listEqualities implicit).isTuringHard

end Undec.Medial
