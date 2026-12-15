module

public import Mathlib.SetTheory.Cardinal.NatCard

/-! Match a set of labelled indices so that the two labels in each pair differ. -/

public section

namespace Undec.SingleConstraint

private theorem matchFinset {α β : Type*} [DecidableEq α] [DecidableEq β]
    (label : α → β) (n : ℕ) (s : Finset α)
    (hs : s.card = 2 * n)
    (hbound : ∀ x ∈ s, ((s.filter fun y => label y = label x).card) ≤ n) :
    ∃ e : Fin n × Fin 2 ≃ ↥s, ∀ i : Fin n, label (e (i, 0)).val ≠ label (e (i, 1)).val := by
  classical
  induction n generalizing s with
  | zero =>
      have he : Fintype.card (Fin 0 × Fin 2) = Fintype.card ↥s := by simp [hs]
      exact ⟨Fintype.equivOfCardEq he, fun i => Fin.elim0 i⟩
  | succ n ih =>
      let C (x : α) := s.filter fun y => label y = label x
      let saturated (x : α) := (C x).card = n + 1
      have hm (x y : α) : y ∈ C x ↔ y ∈ s ∧ label y = label x := Finset.mem_filter
      have bound (x : α) (hx : x ∈ s) : (C x).card ≤ n + 1 := hbound x hx
      obtain ⟨x, hx, hxSat⟩ : ∃ x ∈ s, (∃ z ∈ s, saturated z) → saturated x := by
        by_cases h : ∃ z ∈ s, saturated z
        · obtain ⟨z, hz, hp⟩ := h
          exact ⟨z, hz, fun _ => hp⟩
        · have hnonempty : s.Nonempty := Finset.card_pos.mp (by omega)
          obtain ⟨z, hz⟩ := hnonempty
          exact ⟨z, hz, fun he => (h he).elim⟩
      have second : ∃ y ∈ s, label y ≠ label x := by
        by_contra! h
        have hclass : C x = s := by
          ext z
          exact (hm x z).trans ⟨And.left, fun hz => ⟨hz, h z hz⟩⟩
        have hb := bound x hx
        rw [hclass] at hb
        omega
      obtain ⟨y, hy, hdiff, hySat⟩ : ∃ y ∈ s, label y ≠ label x ∧
          ((∃ z ∈ s, label z ≠ label x ∧ saturated z) → saturated y) := by
        by_cases h : ∃ z ∈ s, label z ≠ label x ∧ saturated z
        · obtain ⟨z, hz, hd, hp⟩ := h
          exact ⟨z, hz, hd, fun _ => hp⟩
        · obtain ⟨z, hz, hd⟩ := second
          exact ⟨z, hz, hd, fun he => (h he).elim⟩
      have saturated_removed {z : α} (hz : z ∈ s) (hSat : saturated z) :
          label x = label z ∨ label y = label z := by
        by_contra! miss
        have hxFull := hxSat ⟨z, hz, hSat⟩
        have hyFull := hySat ⟨z, hz, miss.1.symm, hSat⟩
        have hdisjoint : Disjoint (C x) (C y) := by
          rw [Finset.disjoint_left]
          intro w hw₁ hw₂
          exact hdiff (((hm y w).mp hw₂).2.symm.trans ((hm x w).mp hw₁).2)
        have hc : C x ∪ C y = s := by
          apply Finset.eq_of_subset_of_card_le
          · intro w hw
            rcases Finset.mem_union.mp hw with hw | hw
            · exact ((hm x w).mp hw).1
            · exact ((hm y w).mp hw).1
          · change (C x).card = n + 1 at hxFull
            change (C y).card = n + 1 at hyFull
            rw [Finset.card_union_of_disjoint hdisjoint, hxFull, hyFull, hs]
            omega
        rcases Finset.mem_union.mp (hc.symm ▸ hz) with h | h
        · exact miss.1 (((hm x z).mp h).2.symm)
        · exact miss.2 (((hm y z).mp h).2.symm)
      let t := (s.erase x).erase y
      have hyx : y ≠ x := fun he => hdiff (congrArg label he)
      have hm' (z : α) : z ∈ t ↔ z ≠ y ∧ z ≠ x ∧ z ∈ s := by simp only [t, Finset.mem_erase]
      have ht : t.card = 2 * n := by
        change ((s.erase x).erase y).card = _
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hyx, hy⟩), Finset.card_erase_of_mem hx, hs]
        omega
      have htbound (z : α) (hz : z ∈ t) : (t.filter fun u => label u = label z).card ≤ n := by
        have hzs := ((hm' z).mp hz).2.2
        by_cases hSat : saturated z
        · have shrink (r : α) (hr : r ∈ C z) (notMem : r ∉ t) :
              (t.filter fun u => label u = label z).card ≤ n := by
            calc
              _ ≤ ((C z).erase r).card := by
                apply Finset.card_le_card
                intro u hu
                obtain ⟨hut, hlabel⟩ := Finset.mem_filter.mp hu
                exact Finset.mem_erase.mpr
                  ⟨fun he => notMem (he ▸ hut), (hm z u).mpr ⟨((hm' u).mp hut).2.2, hlabel⟩⟩
              _ = n := (Finset.card_erase_of_mem hr).trans (by simp [show (C z).card = n + 1 from hSat])
          rcases saturated_removed hzs hSat with he | he
          · exact shrink x ((hm z x).mpr ⟨hx, he⟩) (fun h => ((hm' x).mp h).2.1 rfl)
          · exact shrink y ((hm z y).mpr ⟨hy, he⟩) (fun h => ((hm' y).mp h).1 rfl)
        · have sub : t.filter (fun u => label u = label z) ⊆ C z := by
            intro u hu
            obtain ⟨hut, hlabel⟩ := Finset.mem_filter.mp hu
            exact (hm z u).mpr ⟨((hm' u).mp hut).2.2, hlabel⟩
          have hb := bound z hzs
          change (C z).card ≠ n + 1 at hSat
          exact (Finset.card_le_card sub).trans (by omega)
      obtain ⟨e, hlabels⟩ := ih t ht htbound
      let step (i : Fin (n + 1)) (b : Fin 2) : ↥s :=
        Fin.cases (Fin.cases ⟨x, hx⟩ (fun _ => ⟨y, hy⟩) b)
          (fun j => ⟨(e (j, b)).val, ((hm' _).mp (e (j, b)).prop).2.2⟩) i
      have onto : Function.Surjective (fun i : Fin (n + 1) × Fin 2 => step i.1 i.2) := by
        rintro ⟨z, hz⟩
        by_cases hzx : z = x
        · subst z
          exact ⟨(0, 0), rfl⟩
        by_cases hzy : z = y
        · subst z
          exact ⟨(0, 1), rfl⟩
        obtain ⟨⟨i, j⟩, he⟩ := e.surjective ⟨z, (hm' z).mpr ⟨hzy, hzx, hz⟩⟩
        exact ⟨(i.succ, j), Subtype.ext (congrArg (Subtype.val : ↥t → α) he)⟩
      have hcard : Fintype.card (Fin (n + 1) × Fin 2) = Fintype.card ↥s := by simp [hs, Nat.mul_comm]
      let E := Equiv.ofBijective _ ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨onto, hcard⟩)
      refine ⟨E, fun i => ?_⟩
      refine Fin.cases ?_ (fun j => ?_) i
      · exact hdiff.symm
      · exact hlabels j

/-- When each label accounts for at most half the indices, a full matching can use
distinct labels in every pair. -/
theorem balancedMatching {β : Type*} (j : ℕ) (label : Fin (2 * j) → β)
    (balanced : ∀ i, Nat.card {l // label l = label i} ≤ j) :
    ∃ e : Fin j × Fin 2 ≃ Fin (2 * j), ∀ i : Fin j, label (e (i, 0)) ≠ label (e (i, 1)) := by
  classical
  have bound (i : Fin (2 * j)) : (Finset.univ.filter fun l => label l = label i).card ≤ j := by
    have h := balanced i
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
    exact h
  obtain ⟨e, separated⟩ := matchFinset label j Finset.univ (by simp) (fun i _ => bound i)
  let E : (↥(Finset.univ : Finset (Fin (2 * j)))) ≃ Fin (2 * j) :=
    ⟨Subtype.val, fun z => ⟨z, Finset.mem_univ z⟩, fun _ => rfl, fun _ => rfl⟩
  exact ⟨e.trans E, separated⟩

end Undec.SingleConstraint
