module

public import Undec.SingleConstraint.NoncrossingGeometry
public import Undec.SingleConstraint.ParametricOpenDrawing

/-! Plane equality drawings give noncrossing partition tensors after contraction. -/

@[expose] public section

namespace Undec.SingleConstraint

open Core.Holant.Source Core.Holant.Diagram Network

private theorem reverse_noncrossing {α : Type} {labels : List α}
    (noncrossing : NoncrossingLabels labels.reverse) : NoncrossingLabels labels := by
  intro a b different bad
  exact noncrossing b a different.symm (by simpa using bad.reverse)

/-- With no constraint vertices, each edge has exactly one missing end
and belongs to exactly one structural row. -/
private theorem equalityOnly_counts {q : ℕ} {F : Signature Qbar q} {c : Code}
    (h : c.WellFormed (cspPalette F)) (empty : c.left = []) (e : Fin c.edgeCount) :
    c.legs.count (e, false) = 1 ∧ c.legs.count (e, true) = 0 ∧ (sidePorts c.right).count e = 1 := by
  obtain ⟨left, right, bound⟩ := h.2.2 e
  simp [empty, sidePorts] at left
  omega

private theorem equalityOnly_leg_false {q : ℕ} {F : Signature Qbar q} {c : Code}
    (h : c.WellFormed (cspPalette F)) (empty : c.left = []) {dart : Dart c} (hd : dart ∈ c.legs) :
    dart.2 = false := by
  obtain ⟨e, side⟩ := dart
  cases side
  · rfl
  · have pos := List.count_pos_iff.mpr hd
    rw [(equalityOnly_counts h empty e).2.1] at pos
    exact (Nat.lt_irrefl 0 pos).elim

private theorem equalityOnly_edges {q : ℕ} {F : Signature Qbar q} {c : Code}
    (h : c.WellFormed (cspPalette F)) (empty : c.left = []) :
    Function.Bijective (fun i : Fin c.legs.length => (c.legs.get i).1) := by
  refine ⟨?_, ?_⟩
  · intro i j eq
    have nodup : c.legs.Nodup := List.nodup_reverse.mp (List.nodup_append.mp (c.closedDartRows_vertexRows h).nodup).1
    exact nodup.injective_get (Prod.ext eq
      ((equalityOnly_leg_false h empty (List.get_mem _ i)).trans
        (equalityOnly_leg_false h empty (List.get_mem _ j)).symm))
  · intro e
    have mem : (e, false) ∈ c.legs := List.count_pos_iff.mp (by rw [(equalityOnly_counts h empty e).1]; decide)
    obtain ⟨i, get⟩ := List.mem_iff_get.mp mem
    exact ⟨i, congrArg Prod.fst get⟩

private theorem equalityOnly_noncrossing {q : ℕ} {F : Signature Qbar q} {c : Code}
    (h : c.WellFormed (cspPalette F)) (plane : c.IsPlane) (empty : c.left = [])
    (block : Fin c.edgeCount → List (Fin c.edgeCount))
    (ports : ∀ e, block e ∈ c.right.map Row.ports ∧ e ∈ block e) :
    NoncrossingLabels (List.ofFn fun i : Fin c.legs.length => block (c.legs.get i).1) := by
  let M := c.toMapCode h
  let num : Dart c ≃ Fin M.dartCount := c.dartNumber
  let outer := c.legs.reverse.map num
  let rows := (c.legs.reverse :: c.vertexDartRows).map (List.map num)
  have valid : VertexRows M.rotation rows :=
    (c.closedDartRows_vertexRows h).map_equiv num (fun d => (c.toMapCode_rotation h d).symm)
  let label (d : Fin M.dartCount) := block (num.symm d).1
  let vertex (row : List (Fin c.edgeCount)) := row.map (fun e => num (e, true))
  have mem : outer ∈ rows := List.mem_cons_self
  have stable : Function.Injective vertex :=
    List.map_injective_iff.mpr (fun a b eq => congrArg Prod.fst (num.injective eq))
  have nc := noncrossing_of_boundary_partition M ((c.isPlane_iff_toMapCode h).mp plane) valid mem label vertex
    (fun x hx => by
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
      have side := equalityOnly_leg_false h empty (List.mem_reverse.mp hd)
      have mate : M.pairing (num d) = num (d.1, true) := by
        refine (c.toMapCode_pairing h d).trans (congrArg num (Prod.ext rfl ?_))
        change (!d.2) = true
        rw [side]
        rfl
      have dval : label (num d) = block d.1 := congrArg (block ∘ Prod.fst) (num.symm_apply_apply d)
      have pairedMem : num (d.1, true) ∈ vertex (label (num d)) := by
        rw [dval]
        exact List.mem_map_of_mem ((ports d.1).2)
      have outside : num (d.1, true) ∉ outer := by
        rintro hbad
        obtain ⟨dd, hdd, eq⟩ := List.mem_map.mp hbad
        exact Bool.false_ne_true ((equalityOnly_leg_false h empty (List.mem_reverse.mp hdd)).symm.trans
          (congrArg Prod.snd (num.injective eq)))
      obtain ⟨row, hr, hports⟩ := List.mem_map.mp (ports d.1).1
      have slot : vertex (label (num d)) ∈ rows := by
        rw [dval, ← hports]
        apply List.mem_cons_of_mem
        refine List.mem_map.mpr ⟨row.ports.map (Code.tagDart true), ?_, List.map_map⟩
        exact List.mem_append_right _ (List.mem_map_of_mem hr)
      exact ⟨slot, fun eq => outside (eq ▸ pairedMem), mate.symm ▸ pairedMem⟩) stable.injOn
  have eq : outer.map label = (List.ofFn fun i : Fin c.legs.length => block (c.legs.get i).1).reverse := by
    change (c.legs.reverse.map num).map label = _
    rw [List.map_map, List.map_reverse]
    congr 1
    calc
      _ = c.legs.map (fun d => block d.1) :=
        List.map_congr_left (fun d _ => congrArg (block ∘ Prod.fst) (num.symm_apply_apply d))
      _ = _ := by simpa only [List.ofFn_get, Function.comp_def] using
        (List.map_ofFn (f := c.legs.get) (g := fun d => block d.1))
  exact reverse_noncrossing (eq ▸ nc)

/-- A plane equality-only code is the indicator of a noncrossing
partition of its boundary, with its given port order. -/
theorem equalityOnlyCode_partition {q : ℕ} {F : Signature Qbar q} {c : Code}
    (h : c.WellFormed (cspPalette F)) (plane : c.IsPlane) (empty : c.left = []) :
    ∃ blocks : Fin c.legs.length → List (Fin c.edgeCount), NoncrossingLabels (List.ofFn blocks) ∧
      ∀ x, gadgetValue (cspPalette F) c x = if ∀ i j, blocks i = blocks j → x i = x j then 1 else 0 := by
  classical
  let rows := c.right.map Row.ports
  have flat : rows.flatten = sidePorts c.right := by simp [rows, sidePorts, List.flatMap_def]
  have nodup : rows.flatten.Nodup := by
    rw [flat]
    exact List.nodup_iff_count_le_one.mpr fun e => by rw [(equalityOnly_counts h empty e).2.2]
  have someRow (e : Fin c.edgeCount) : ∃ row ∈ rows, e ∈ row := by
    apply List.mem_flatten.mp
    rw [flat]
    exact List.count_pos_iff.mp (by rw [(equalityOnly_counts h empty e).2.2]; decide)
  let block (e : Fin c.edgeCount) := Classical.choose (someRow e)
  have belongs (e : Fin c.edgeCount) : block e ∈ rows ∧ e ∈ block e := Classical.choose_spec (someRow e)
  have unique {e : Fin c.edgeCount} {row : Row c.edgeCount} (hr : row ∈ c.right) (he : e ∈ row.ports) :
      block e = row.ports := by
    by_contra ne
    exact List.disjoint_left.mp ((List.nodup_flatten.mp nodup).2.forall (belongs e).1
      (List.mem_map_of_mem hr) ne) (belongs e).2 he
  let legs := Equiv.ofBijective _ (equalityOnly_edges h empty)
  let blocks (i : Fin c.legs.length) := block (legs i)
  refine ⟨blocks, equalityOnly_noncrossing h plane empty block belongs, ?_⟩
  intro x
  let state : Fin c.edgeCount → Fin q := x ∘ legs.symm
  have pinned (i : Fin c.legs.length) : state (legs i) = x i :=
    congrArg x (legs.symm_apply_apply i)
  have eval : gadgetValue (cspPalette F) c x = c.weight (cspPalette F) state := by
    unfold gadgetValue
    rw [Finset.sum_eq_single state]
    · exact ite_eq_left pinned
    · intro other _ ne
      apply ite_eq_right
      intro hpin
      apply ne
      funext e
      obtain ⟨i, rfl⟩ := legs.surjective e
      exact (hpin i).trans (pinned i).symm
    · simp
  have structural (row : Row c.edgeCount) (hr : row ∈ c.right) :
      structuralValue (cspPalette F) state row =
        if ∀ a ∈ row.ports, ∀ b ∈ row.ports, state a = state b then 1 else 0 := by
    rcases h.2.1 row hr with hbad | heq
    · simp [Row.Valid, cspPalette] at hbad
    · exact ite_eq_left ⟨heq.1, heq.2.1⟩
  have correct : (∀ row ∈ c.right, Monochromatic row.ports state) ↔
      ∀ i j, blocks i = blocks j → x i = x j := by
    constructor
    · intro same i j eq
      have mi := belongs (legs i)
      have mj := belongs (legs j)
      obtain ⟨row, hr, ports⟩ := List.mem_map.mp mi.1
      have source : row.ports = blocks i := ports
      have dest : row.ports = blocks j := source.trans eq
      exact (pinned i).symm.trans ((same row hr _ (source.symm ▸ mi.2)
        _ (dest.symm ▸ mj.2)).trans (pinned j))
    · intro same row hr e he f hf
      change x (legs.symm e) = x (legs.symm f)
      apply same
      change block (legs (legs.symm e)) = block (legs (legs.symm f))
      rw [legs.apply_symm_apply, legs.apply_symm_apply, unique hr he, unique hr hf]
  calc
    _ = _ := eval
    _ = if ∀ row ∈ c.right, Monochromatic row.ports state then 1 else 0 := by
      simp only [Code.weight, empty, List.map_nil, List.prod_nil, one_mul]
      split_ifs with all
      · apply List.prod_eq_one
        intro a ha
        obtain ⟨row, hr, rfl⟩ := List.mem_map.mp ha
        exact (structural row hr).trans (ite_eq_left (all row hr))
      · push Not at all
        obtain ⟨row, hr, bad⟩ := all
        exact List.prod_eq_zero (List.mem_map.mpr ⟨row, hr, (structural row hr).trans (ite_eq_right bad)⟩)
    _ = _ := ite_congr (propext correct) (fun _ => rfl) (fun _ => rfl)

private theorem ofFn_revPerm {α : Type} {n : ℕ} (f : Fin n → α) :
    List.ofFn (f ∘ Fin.revPerm) = (List.ofFn f).reverse := by
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  rw [List.getElem_reverse, List.getElem_ofFn, List.getElem_ofFn]
  apply congrArg f
  apply Fin.ext
  simp only [List.length_ofFn, Fin.revPerm_apply, Fin.val_rev]
  omega

/-- An equality drawing evaluates to a scalar multiple of the indicator
of the noncrossing partition formed by its boundary components. -/
theorem equalityDrawing_partition {q n : ℕ} (G : OrderedGadget Qbar q n)
    (plane : G.IsComponentwiseOuterPlane)
    (tables : ∀ v, G.signature v = (equality Qbar q (G.shape.arity v)).table) :
    ∃ (m : ℕ) (blocks : Fin n → List (Fin m)) (scalar : Qbar), NoncrossingLabels (List.ofFn blocks) ∧
      ∀ x, G.evaluate x = scalar * (if ∀ i j, blocks i = blocks j → x i = x j then 1 else 0) := by
  have allEq : ∀ S ∈ ([] : List (Signature Qbar q)) ++ vertexContents G, S = equality Qbar q S.arity := by
    intro S hS
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hS
    exact congrArg (Signature.mk (G.shape.arity v)) (tables v)
  obtain ⟨c, hc, count, width, scalar, codes⟩ := exists_uniform_code_of_openDrawing (n := 0) (k := 0)
    (fun _ => G) (fun _ => rfl) plane [] (vertexContents G) (fun _ => rfl) allEq
  obtain ⟨legal, value⟩ := codes 0
  obtain ⟨b, nc, tensor⟩ := equalityOnlyCode_partition legal hc (List.length_eq_zero_iff.mp count)
  let E : Fin n ≃ Fin c.legs.length := Fin.revPerm.trans (finCongr width.symm)
  let blocks := b ∘ E
  refine ⟨c.edgeCount, blocks, scalar, ?_, fun x => ?_⟩
  · have rotation : List.ofFn blocks = (List.ofFn b).reverse :=
      (ofFn_revPerm (b ∘ Fin.cast width.symm)).trans (congrArg List.reverse (List.ofFn_congr width b).symm)
    rw [rotation]
    exact reverse_noncrossing (by simpa using nc)
  · let a := (x ∘ Fin.revPerm) ∘ Fin.cast width
    have pin (i : Fin n) : a (E i) = x i := by
      change x ((Fin.cast width (Fin.cast width.symm i.rev)).rev) = x i
      simp
    have eq : (∀ i j, b i = b j → a i = a j) ↔ ∀ i j, blocks i = blocks j → x i = x j := by
      constructor
      · intro h i j same
        exact (pin i).symm.trans ((h (E i) (E j) same).trans (pin j))
      · intro h i j same
        obtain ⟨i, rfl⟩ := E.surjective i
        obtain ⟨j, rfl⟩ := E.surjective j
        exact (pin i).trans ((h i j same).trans (pin j).symm)
    have revrev : (x ∘ Fin.revPerm) ∘ Fin.revPerm = x := funext fun i => congrArg x (Fin.rev_rev i)
    calc
      G.evaluate x = G.evaluate ((x ∘ Fin.revPerm) ∘ Fin.revPerm) := congrArg G.evaluate revrev.symm
      _ = scalar * gadgetValue (cspPalette ⟨0, 0⟩) c a := value (x ∘ Fin.revPerm)
      _ = _ := congrArg (scalar * ·) ((tensor a).trans (ite_congr (propext eq) (fun _ => rfl) (fun _ => rfl)))

end Undec.SingleConstraint
