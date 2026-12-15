module

public import Undec.Network.Tameness

/-! The unpinned edges of a gadget whose background constraints are tiles. -/

@[expose] public section

namespace Undec

namespace Lettering

variable {q : ℕ} {Γ : Type} (L : Lettering q Γ)

/-- All constraints outside the chosen labels are tiles. -/
def TiledOutside (p : Palette Qbar q) (selected : ℕ → Bool) : Prop :=
  ∀ j : Fin p.left.length, ¬selected j.val → Nonempty (L.TileCertificate (p.left.get j))

end Lettering

namespace Code

variable (c : Code) {q : ℕ} {Γ : Type} (L : Lettering q Γ) (p : Palette Qbar q)

/-- Edges whose constraint end is on the boundary or is at a selected constraint. -/
noncomputable def freeEdges (selected : ℕ → Bool) : Finset (Fin c.edgeCount) := by
  classical
  exact Finset.univ.filter fun e => ¬∃ r ∈ c.left, ¬selected r.label ∧ e ∈ r.ports

theorem mem_freeEdges_iff (selected : ℕ → Bool) (e : Fin c.edgeCount) :
    e ∈ c.freeEdges selected ↔ ¬∃ r ∈ c.left, ¬selected r.label ∧ e ∈ r.ports := by
  classical
  simp [freeEdges]

theorem supported_agree_of_not_free (h : c.WellFormed p) {selected : ℕ → Bool}
    (tiles : L.TiledOutside p selected) {a b : Fin c.edgeCount → Fin q}
    (ha : c.Supported L p a) (hb : c.Supported L p b)
    (e : Fin c.edgeCount) (he : e ∉ c.freeEdges selected) : a e = b e := by
  classical
  obtain ⟨r, hr, hlabel, hm⟩ := by
    simpa only [mem_freeEdges_iff, not_not] using he
  obtain ⟨hl, harity⟩ := h.1 r hr
  have rowTile : Nonempty (L.TileCertificate (r.listedTensor p.left)) := by
    rw [r.listedTensor_eq p.left hl harity]
    exact tiles ⟨r.label, hl⟩ hlabel
  obtain ⟨T⟩ := rowTile
  have agree : r.onPorts a = r.onPorts b :=
    ((T.coefficient_ne_zero_iff L _).mp (ha.1 r hr)).trans
      ((T.coefficient_ne_zero_iff L _).mp (hb.1 r hr)).symm
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hm
  exact congrFun agree i

/-- The sum of listed constraint arities bounds the arity of each constraint. -/
def constraintPortBound : ℕ := (p.left.map Signature.arity).sum

theorem freeEdges_card_le (h : c.WellFormed p) (selected : ℕ → Bool) :
    (c.freeEdges selected).card ≤ c.left.countP (selected ∘ Row.label) * constraintPortBound p +
      c.legs.length := by
  classical
  let chosen := c.left.filter (selected ∘ Row.label)
  let candidates := sidePorts chosen ++ c.legs.map Prod.fst
  have cover : c.freeEdges selected ⊆ candidates.toFinset := by
    intro e he
    rw [List.mem_toFinset]
    by_cases hm : e ∈ sidePorts c.left
    · obtain ⟨r, hr, hport⟩ := List.mem_flatMap.mp hm
      have hp : selected r.label := by
        by_contra no
        exact (c.mem_freeEdges_iff selected e).mp he ⟨r, hr, no, hport⟩
      exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨r, List.mem_filter.mpr ⟨hr, hp⟩, hport⟩)
    · have hc := (h.2.2 e).1
      rw [List.count_eq_zero_of_not_mem hm, zero_add] at hc
      have hd : (e, false) ∈ c.legs := List.count_pos_iff.mp (by rw [hc]; decide)
      exact List.mem_append_right _ (List.mem_map_of_mem hd)
  apply (Finset.card_le_card cover).trans
  apply (List.toFinset_card_le candidates).trans
  have ports : (sidePorts chosen).length ≤ chosen.length * constraintPortBound p := by
    rw [sidePorts, List.length_flatMap]
    have sizes := List.sum_le_length_nsmul (chosen.map (fun r => r.ports.length)) (constraintPortBound p)
      (by
        rintro _ hm
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hm
        obtain ⟨hlabel, arity⟩ := h.1 r (List.mem_filter.mp hr).1
        rw [arity]
        exact List.single_le_sum (fun _ _ => Nat.zero_le _) _
          (List.mem_map_of_mem (f := Signature.arity) (List.get_mem p.left ⟨r.label, hlabel⟩)))
    simpa only [List.length_map, nsmul_eq_mul, Nat.cast_id] using sizes
  simpa only [candidates, List.length_append, List.length_map, chosen, List.countP_eq_length_filter]
    using Nat.add_le_add_right ports c.legs.length

/-- The structural rows that meet an unpinned edge. -/
noncomputable def freeRight (selected : ℕ → Bool) : Finset (Fin c.right.length) := by
  classical
  exact Finset.univ.filter fun i => ∃ e ∈ (c.right.get i).ports, e ∈ c.freeEdges selected

theorem mem_freeRight_iff (selected : ℕ → Bool) (i : Fin c.right.length) :
    i ∈ c.freeRight selected ↔ ∃ e ∈ (c.right.get i).ports, e ∈ c.freeEdges selected := by
  classical
  simp [freeRight]

theorem freeRight_card_le (h : c.WellFormed p) (selected : ℕ → Bool) :
    (c.freeRight selected).card ≤ (c.freeEdges selected).card := by
  classical
  have nodup : (sidePorts c.right).Nodup :=
    List.nodup_iff_count_le_one.mpr fun e => Nat.le_of_add_right_le (h.2.2 e).2.1.le
  have disjoint (i j : Fin c.right.length) (hi : i < j) :
      (c.right.get i).ports.Disjoint (c.right.get j).ports :=
    List.pairwise_iff_get.mp (List.nodup_flatMap.mp nodup).2 i j hi
  let Rows := {i : Fin c.right.length // i ∈ c.freeRight selected}
  have existsEdge (i : Rows) :
      ∃ e ∈ (c.right.get i.val).ports, e ∈ c.freeEdges selected :=
    (c.mem_freeRight_iff selected i.val).mp i.property
  let edge (i : Rows) : Fin c.edgeCount := (existsEdge i).choose
  have atPort (i : Rows) : edge i ∈ (c.right.get i.val).ports :=
    (existsEdge i).choose_spec.1
  have free (i : Rows) : edge i ∈ c.freeEdges selected :=
    (existsEdge i).choose_spec.2
  let pick (i : Rows) : {e : Fin c.edgeCount // e ∈ c.freeEdges selected} :=
    ⟨edge i, free i⟩
  have injective : Function.Injective pick := by
    intro i j heq
    have same : edge i = edge j := congrArg Subtype.val heq
    apply Subtype.ext
    rcases lt_trichotomy i.val j.val with lo | eq | hi
    · exact (disjoint _ _ lo (atPort i) (same.symm ▸ atPort j)).elim
    · exact eq
    · exact (disjoint _ _ hi (atPort j) (same ▸ atPort i)).elim
  simpa only [Rows, Fintype.card_coe] using Fintype.card_le_of_injective pick injective

end Code

end Undec
