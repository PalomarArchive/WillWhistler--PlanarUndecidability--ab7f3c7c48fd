module

public import Undec.Network.FourierLettering
public import Undec.Network.Tameness

/-! Finite libraries for the equalities in the two-block Fourier lettering. -/

@[expose] public section

namespace Undec.Fourier

variable {m n : ℕ} [NeZero m] [NeZero n] {Γ : Type} [Group Γ]

/-- Equalities with arbitrarily many pinned legs use a finite library of actual factors. -/
theorem lettering_tame (r s : Qbar) (hr : IsPrimitiveRoot r m) (hs : IsPrimitiveRoot s n)
    (first : Multiplicative (ZMod m) →* Γ) (second : Multiplicative (ZMod n) →* Γ)
    (p : Palette Qbar (m + n)) (right : p.right = []) (equalities : p.equalities = true) :
    (lettering r s hr hs first second).Tame p := by
  classical
  intro k
  let e := blockNumber m n
  let L := lettering r s hr hs first second
  let patterns : Set (Blocks m n → Qbar) := Set.range (blockLetter r s) ∪ {0, 1}
  let decode (pair : (Blocks m n → Qbar) × Finset (Fin k)) (state : Fin k → Fin (m + n)) :=
    ∑ x : Fin (m + n), pair.1 (e.symm x) *
      ∏ j ∈ pair.2, blockLetter r s (e.symm (state j)) (e.symm x)
  let names := patterns ×ˢ (Set.univ : Set (Finset (Fin k)))
  have finitePatterns : patterns.Finite := (Set.finite_range _).union (Set.toFinite _)
  have finiteNames : names.Finite := finitePatterns.prod (Set.toFinite _)
  refine ⟨decode '' names, finiteNames.image _, ?_⟩
  intro edgeCount row valid ports present distinct
  have onlyEquality : p.equalities = true ∧ row.label = p.right.length ∧ row.ports ≠ [] := by
    rcases valid with listed | equality
    · simp [Row.Valid, right] at listed
    · exact equality
  have positive : 0 < row.ports.length := List.length_pos_iff.mpr onlyEquality.2.2
  obtain ⟨_, fallback, _⟩ := present
  let isPinned (i : Fin row.ports.length) : Prop := ∃ a, ports i = .inl a
  let pinned := Finset.univ.filter isPinned
  let unbound := Finset.univ.filter (fun i => ¬ isPinned i)
  let pin (i : Fin row.ports.length) : Blocks m n := (ports i).elim e.symm (fun _ => .inl 0)
  let free (i : Fin row.ports.length) : Fin k := (ports i).elim (fun _ => fallback) id
  let word := pinned.toList.map pin
  let pattern (x : Blocks m n) := (word.map (fun a => blockLetter r s a x)).prod
  have freePort (i : Fin row.ports.length) (hi : i ∈ unbound) : ports i = .inr (free i) := by
    have hp := (Finset.mem_filter.mp hi).2
    cases he : ports i with
    | inl a => exact (hp ⟨a, he⟩).elim
    | inr j => simp [free, he]
  have free_injective : Set.InjOn free (↑unbound : Set (Fin row.ports.length)) := by
    intro i hi j hj he
    exact distinct i j (free j) ((freePort i hi).trans (congrArg Sum.inr he)) (freePort j hj)
  refine ⟨decode (pattern, unbound.image free), ?_, 1, ?_⟩
  · exact ⟨(pattern, unbound.image free), ⟨prod_blockLetter_mem r s hr.pow_eq_one hs.pow_eq_one word,
      Set.mem_univ _⟩, rfl⟩
  intro state
  rw [one_mul]
  let value (x : Fin (m + n)) (i : Fin row.ports.length) :=
    L.letter ((ports i).elim id state) x
  have evaluate : L.partialFactor (row.structuralTensor p) ports state = ∑ x, ∏ i, value x i := by
    have labels : p.equalities = true ∧ row.label = p.right.length := ⟨equalities, onlyEquality.2.1⟩
    calc
      _ = (equality Qbar (m + n) row.ports.length).onLetters (fun i x => value x i) := by
        simp only [Lettering.partialFactor, Signature.onLetters, Row.structuralTensor, ite_eq_left labels, value]
        rfl
      _ = _ := Lettering.equality_onLetters positive _
  change L.partialFactor (row.structuralTensor p) ports state = _
  rw [evaluate]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hpin : pattern (e.symm x) = ∏ i ∈ pinned, value x i := by
    calc
      _ = ∏ i ∈ pinned, blockLetter r s (pin i) (e.symm x) := by
        simpa only [pattern, word, List.map_map, Finset.toList_toFinset, Function.comp_def] using
          (List.prod_toFinset (fun i => blockLetter r s (pin i) (e.symm x)) pinned.nodup_toList).symm
      _ = _ := by
        refine Finset.prod_congr rfl fun i hi => ?_
        obtain ⟨a, ha⟩ := (Finset.mem_filter.mp hi).2
        simp [pin, value, ha, L, e, lettering]
  have hfree : (∏ j ∈ unbound.image free, blockLetter r s (e.symm (state j)) (e.symm x)) =
      ∏ i ∈ unbound, value x i := by
    rw [Finset.prod_image free_injective]
    refine Finset.prod_congr rfl fun i hi => ?_
    simp [value, freePort i hi, L, e, lettering]
  change (∏ i, value x i) = pattern (e.symm x) *
    ∏ j ∈ unbound.image free, blockLetter r s (e.symm (state j)) (e.symm x)
  rw [hpin, hfree]
  exact (Finset.prod_filter_mul_prod_filter_not Finset.univ isPinned (value x)).symm

end Undec.Fourier
