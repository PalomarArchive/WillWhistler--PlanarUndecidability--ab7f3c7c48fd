module

public import Undec.Statement.Defs

/-! Extension by zero transports a three-value network to the original domain. -/

@[expose] public section

namespace Undec.SingleConstraint

open scoped Classical BigOperators

variable {d b : ℕ}

/-- Extend a tensor by zero whenever a port uses a colour outside the original domain. -/
noncomputable def padToThree (F : Signature Qbar d) : Signature Qbar 3 where
  arity := F.arity
  table := fun state => if h : ∀ i, (state i).val < d then
    F.table (fun i => ⟨(state i).val, h i⟩) else 0

@[simp] theorem padToThree_on_range (hd : d ≤ 3) (F : Signature Qbar d)
    (state : Fin F.arity → Fin d) : (padToThree F).table (Fin.castLE hd ∘ state) = F.table state := by
  have smaller (i : Fin F.arity) : ((Fin.castLE hd ∘ state) i).val < d := (state i).isLt
  change (if h : ∀ i, ((Fin.castLE hd ∘ state) i).val < d then
    F.table (fun i => ⟨((Fin.castLE hd ∘ state) i).val, h i⟩) else 0) = _
  rw [dite_eq_left smaller]
  rfl

theorem padToThree_nonzero (hd : d ≤ 3) (F : Signature Qbar d) (hF : F.table ≠ 0) :
    (padToThree F).table ≠ 0 := by
  intro zero
  apply hF
  funext state
  have entry := congrFun zero (Fin.castLE hd ∘ state)
  simpa only [padToThree_on_range, Pi.zero_apply] using entry

private theorem cspWellFormed_iff_pad (F : Signature Qbar d) (c : Code) :
    c.WellFormed (cspPalette (padToThree F)) ↔ c.WellFormed (cspPalette F) := by
  have rowValid (row : Row c.edgeCount) :
      row.Valid (cspPalette (padToThree F)).left ↔ row.Valid (cspPalette F).left := by
    refine ⟨fun ⟨label, len⟩ => ⟨label, ?_⟩, fun ⟨label, len⟩ => ⟨label, ?_⟩⟩
    all_goals
      have zero : row.label = 0 := by simpa [cspPalette, Nat.lt_one_iff] using label
      simpa [cspPalette, zero, padToThree] using len
  have rightValid {q : ℕ} (G : Signature Qbar q) (row : Row c.edgeCount) :
      row.ValidStructural (cspPalette G) ↔ row.label = 0 ∧ row.ports ≠ [] := by
    constructor
    · rintro (⟨label, _⟩ | ⟨_, h, nonempty⟩)
      · change row.label < 0 at label
        omega
      · exact ⟨h, nonempty⟩
    · rintro ⟨label, nonempty⟩
      exact Or.inr ⟨rfl, label, nonempty⟩
  simp only [Code.WellFormed, rowValid, rightValid]

/-- In a single-constraint palette, each valid constraint row has the tensor's arity. -/
theorem singleton_valid_arity (F : Signature Qbar d) {e : ℕ} (row : Row e)
    (valid : row.Valid (cspPalette F).left) : row.ports.length = F.arity := by
  obtain ⟨label, len⟩ := valid
  have table : (cspPalette F).left.get ⟨row.label, label⟩ = F :=
    List.mem_singleton.mp (List.get_mem _ _)
  exact len.trans (congrArg Signature.arity table)

/-- A valid row for the single-constraint palette reads the tensor at its ordered ports. -/
theorem rowValue_singleton (F : Signature Qbar d) {e : ℕ} (row : Row e)
    (valid : row.Valid (cspPalette F).left) (s : Fin e → Fin d) :
    rowValue (cspPalette F).left s row =
      F.table (fun i => s (row.ports.get (i.cast (singleton_valid_arity F row valid).symm))) := by
  obtain ⟨label, len⟩ := valid
  have table : (cspPalette F).left.get ⟨row.label, label⟩ = F :=
    List.mem_singleton.mp (List.get_mem _ _)
  have h : ∀ (G : Signature Qbar d) (hg : G = F) (arity : row.ports.length = G.arity),
      (if len : row.ports.length = G.arity then
        G.table (fun i => s (row.ports.get (i.cast len.symm))) else 0) =
        F.table (fun i => s (row.ports.get (i.cast (arity.trans (congrArg Signature.arity hg)).symm))) := by
    intro G hg arity
    subst G
    rw [dite_eq_left arity]
  unfold rowValue
  rw [dite_eq_left label]
  exact h _ table len

private theorem left_weight_pad (hd : d ≤ 3) (F : Signature Qbar d) {e : ℕ}
    (row : Row e) (valid : row.Valid (cspPalette F).left) (s : Fin e → Fin d) :
    rowValue (cspPalette (padToThree F)).left (Fin.castLE hd ∘ s) row =
      rowValue (cspPalette F).left s row := by
  have hp : row.Valid (cspPalette (padToThree F)).left := by
    obtain ⟨label, len⟩ := valid
    have table : (cspPalette (padToThree F)).left.get ⟨row.label, label⟩ = padToThree F :=
      List.mem_singleton.mp (List.get_mem _ _)
    exact ⟨label, (singleton_valid_arity F row ⟨label, len⟩).trans
      (congrArg Signature.arity table).symm⟩
  rw [rowValue_singleton _ _ hp, rowValue_singleton _ _ valid]
  exact padToThree_on_range hd F _

private theorem right_weight_pad (hd : d ≤ 3) (F : Signature Qbar d) {e : ℕ}
    (row : Row e) (s : Fin e → Fin d) :
    structuralValue (cspPalette (padToThree F)) (Fin.castLE hd ∘ s) row =
      structuralValue (cspPalette F) s row := by
  simp [structuralValue, cspPalette, rowValue, Function.comp_apply, Fin.castLE_inj]

private theorem bad_left_weight_zero (F : Signature Qbar d) {e : ℕ} (row : Row e)
    (valid : row.Valid (cspPalette (padToThree F)).left) (s : Fin e → Fin 3)
    (a : Fin e) (ha : a ∈ row.ports) (bad : ¬ (s a).val < d) :
    rowValue (cspPalette (padToThree F)).left s row = 0 := by
  rw [rowValue_singleton _ _ valid]
  have arity : row.ports.length = F.arity := singleton_valid_arity (padToThree F) row valid
  obtain ⟨port, hport⟩ := List.mem_iff_get.mp ha
  change (if h : ∀ i : Fin F.arity, (s (row.ports.get (i.cast arity.symm))).val < d then
    F.table (fun i => ⟨(s (row.ports.get (i.cast arity.symm))).val, h i⟩) else 0) = 0
  refine dite_eq_right fun h => bad ?_
  have eq : (port.cast arity).cast arity.symm = port := Fin.ext rfl
  simpa only [eq, hport] using h (port.cast arity)

private theorem code_weight_pad (hd : d ≤ 3) (F : Signature Qbar d) (c : Code)
    (well : c.WellFormed (cspPalette F)) (s : Fin c.edgeCount → Fin d) :
    c.weight (cspPalette (padToThree F)) (Fin.castLE hd ∘ s) = c.weight (cspPalette F) s := by
  unfold Code.weight
  congr 2
  · exact List.map_congr_left (fun row mem => left_weight_pad hd F row (well.1 row mem) s)
  · exact List.map_congr_left (fun row _ => right_weight_pad hd F row s)

private theorem code_weight_bad_zero (F : Signature Qbar d) (c : Code)
    (net : c.IsNetwork (cspPalette (padToThree F))) (s : Fin c.edgeCount → Fin 3)
    (a : Fin c.edgeCount) (bad : ¬ (s a).val < d) :
    c.weight (cspPalette (padToThree F)) s = 0 := by
  have count : (sidePorts c.left).count a = 1 := by simpa [net.1] using (net.2.1.2.2 a).1
  have present : a ∈ sidePorts c.left := List.count_pos_iff.mp (by rw [count]; decide)
  obtain ⟨row, mem, port⟩ := List.mem_flatMap.mp present
  have zero := bad_left_weight_zero F row (net.2.1.1 row mem) s a port bad
  have weight : (c.left.map (rowValue (cspPalette (padToThree F)).left s)).prod = 0 := by
    apply List.prod_eq_zero
    rw [List.mem_map]
    exact ⟨row, mem, zero⟩
  rw [Code.weight, weight, zero_mul]

/-- The same network instance on the unextended tensor has the same value. -/
theorem holant_padToThree (hd : d ≤ 3) (F : Signature Qbar d) (c : Code)
    (net : c.IsNetwork (cspPalette (padToThree F))) :
    holant (cspPalette (padToThree F)) c = holant (cspPalette F) c := by
  classical
  let good (s : Fin c.edgeCount → Fin 3) : Prop := ∀ a, (s a).val < d
  let reindex : (Fin c.edgeCount → Fin d) ≃ {s : Fin c.edgeCount → Fin 3 // good s} :=
    ⟨fun s => ⟨Fin.castLE hd ∘ s, fun a => (s a).isLt⟩,
     fun s a => ⟨(s.val a).val, s.property a⟩,
     fun _ => rfl, fun _ => rfl⟩
  let w := c.weight (cspPalette (padToThree F))
  have well := (cspWellFormed_iff_pad F c).mp net.2.1
  calc
    holant (cspPalette (padToThree F)) c = ∑ s, if good s then w s else 0 := by
      apply Finset.sum_congr rfl
      intro s _
      split_ifs with h
      · rfl
      · obtain ⟨a, bad⟩ := not_forall.mp h
        exact code_weight_bad_zero F c net s a bad
    _ = ∑ s ∈ Finset.univ.filter good, w s := (Finset.sum_filter ..).symm
    _ = ∑ s : {s : Fin c.edgeCount → Fin 3 // good s}, w s.val :=
      Finset.sum_subtype (p := good) (Finset.univ.filter good) (fun s => by simp) w
    _ = ∑ s : Fin c.edgeCount → Fin d, w (reindex s).val :=
      (Equiv.sum_comp reindex (fun s => w s.val)).symm
    _ = holant (cspPalette F) c := by
      apply Finset.sum_congr rfl
      intro s _
      exact code_weight_pad hd F c well s

/-- A network witness for the zero extension is a witness for the original tensor. -/
theorem hasNetwork_of_padToThree (hd : d ≤ 3) (F : Signature Qbar d)
    (network : HasNetwork (padToThree F) b) : HasNetwork F b := by
  obtain ⟨c, net, pos, bound, ne⟩ := network
  exact ⟨c, ⟨net.1, (cspWellFormed_iff_pad F c).mp net.2.1, net.2.2⟩, pos, bound,
    holant_padToThree hd F c net ▸ ne⟩

end Undec.SingleConstraint
