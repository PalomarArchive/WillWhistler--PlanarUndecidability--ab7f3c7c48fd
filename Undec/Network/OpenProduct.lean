module

public import Undec.Network.CloseBoundary

/-! Product and cyclic rotation of actual open plane codes. -/

@[expose] public section

namespace Undec.Code

open Undec.Core.Holant.Source
open Undec.Network (VertexRows)

variable (c d : Code)

/-- Renumber a dart's edge while retaining its side. -/
abbrev mapDart {e f : ℕ} (g : Fin e → Fin f) (dart : Fin e × Bool) : Fin f × Bool :=
  (g dart.1, dart.2)

/-- Place two open codes next to one another, keeping their boundary blocks in order. -/
abbrev product : Code where
  edgeCount := c.edgeCount + d.edgeCount
  left := c.left.map (Row.mapEdges (Fin.castAdd d.edgeCount)) ++ d.left.map (Row.mapEdges (Fin.natAdd c.edgeCount))
  right := c.right.map (Row.mapEdges (Fin.castAdd d.edgeCount)) ++ d.right.map (Row.mapEdges (Fin.natAdd c.edgeCount))
  legs := c.legs.map (mapDart (Fin.castAdd d.edgeCount)) ++ d.legs.map (mapDart (Fin.natAdd c.edgeCount))

private def productDarts : Dart c ⊕ Dart d ≃ Dart (c.product d) :=
  (Equiv.sumProdDistrib _ _ Bool).symm.trans (Equiv.prodCongr finSumFinEquiv (Equiv.refl Bool))

private theorem productRows_perm :
    ((d.legs.reverse.map Sum.inr ++ c.legs.reverse.map Sum.inl) ::
      (c.vertexDartRows.map (List.map Sum.inl) ++ d.vertexDartRows.map (List.map Sum.inr))).map
        (List.map (c.productDarts d)) |>.Perm ((c.product d).legs.reverse :: (c.product d).vertexDartRows) := by
  have head : (d.legs.reverse.map Sum.inr ++ c.legs.reverse.map Sum.inl).map (c.productDarts d) =
      (c.product d).legs.reverse := by
    simp only [product, List.map_append, List.map_map, List.reverse_append, ← List.map_reverse]
    rfl
  rw [List.map_cons, head]
  apply List.Perm.cons
  simp only [Code.vertexDartRows, List.map_append, List.map_map]
  have he₁ (side : Bool) :
      (fun (row : Row c.edgeCount) => ((row.ports.map (tagDart side)).map Sum.inl).map (c.productDarts d)) =
      (fun (row : Row c.edgeCount) => (row.mapEdges (Fin.castAdd d.edgeCount)).ports.map (tagDart side)) := by
    funext row
    simp only [List.map_map]
    rfl
  have he₂ (side : Bool) :
      (fun (row : Row d.edgeCount) => ((row.ports.map (tagDart side)).map Sum.inr).map (c.productDarts d)) =
      (fun (row : Row d.edgeCount) => (row.mapEdges (Fin.natAdd c.edgeCount)).ports.map (tagDart side)) := by
    funext row
    simp only [List.map_map]
    rfl
  simp only [he₁, he₂, Function.comp_def, List.append_assoc]
  apply List.Perm.append_left
  rw [← List.append_assoc, ← List.append_assoc]
  apply List.Perm.append_right
  exact List.perm_append_comm

private theorem productRows {K : Type} {q : ℕ} {p : Palette K q}
    (hc : c.WellFormed p) (hd : d.WellFormed p) :
    ∃ J : PermutationSystem (Dart c ⊕ Dart d), J.right = ((c.codeSystem hc).sum (d.codeSystem hd)).right ∧
      J.eulerPotential = (c.codeSystem hc).eulerPotential + (d.codeSystem hd).eulerPotential ∧
      VertexRows ((c.productDarts d).permCongr J.left)
        ((c.product d).legs.reverse :: (c.product d).vertexDartRows) := by
  let S := (c.codeSystem hc).sum (d.codeSystem hd)
  let B₁ : List (Dart c ⊕ Dart d) := c.legs.reverse.map Sum.inl
  let B₂ : List (Dart c ⊕ Dart d) := d.legs.reverse.map Sum.inr
  let R₁ : List (List (Dart c ⊕ Dart d)) := c.vertexDartRows.map (List.map Sum.inl)
  let R₂ : List (List (Dart c ⊕ Dart d)) := d.vertexDartRows.map (List.map Sum.inr)
  have hrows : VertexRows S.left (B₁ :: (R₁ ++ B₂ :: R₂)) :=
    (c.closedDartRows_vertexRows hc).sum (d.closedDartRows_vertexRows hd)
  have hr := (hrows.perm ((List.perm_middle (a := B₂) (l₁ := R₁) (l₂ := R₂)).cons B₁)).perm
    (List.Perm.swap B₂ B₁ (R₁ ++ R₂))
  have hsep : ∀ a ∈ B₂, ∀ b ∈ B₁, ¬S.Connected a b := by
    intro a ha b hb hab
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hb
    exact (PermutationSystem.sum_connected_iff (c.codeSystem hc) (d.codeSystem hd) _ _).mp hab
  obtain ⟨J, hpair, hEuler, hJ⟩ := attach_vertex_rows S hr hsep
  let e := c.productDarts d
  have he (x : Dart c ⊕ Dart d) : e (J.left x) = e.permCongr J.left (e x) := by simp
  exact ⟨J, hpair, hEuler.trans (PermutationSystem.eulerPotential_sum _ _),
    (hJ.map_equiv e he).perm (c.productRows_perm d)⟩

private theorem product_structural (hc : ∀ x ∈ c.legs, (x : Dart c).2 = true)
    (hd : ∀ x ∈ d.legs, (x : Dart d).2 = true) : ∀ x ∈ (c.product d).legs, x.2 = true := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact hc y hy
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact hd y hy

theorem product_wellFormed {K : Type} {q : ℕ} {p : Palette K q}
    (hc : c.WellFormed p) (hd : d.WellFormed p)
    (sc : ∀ x ∈ c.legs, x.2 = true) (sd : ∀ x ∈ d.legs, x.2 = true) :
    (c.product d).WellFormed p := by
  obtain ⟨J, _, _, rows⟩ := c.productRows d hc hd
  apply (c.product d).wellFormed_of_vertexRows rows true
  · intro i
    exact c.product_structural d sc sd _ (List.get_mem _ _)
  · intro row hr
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨r, hm, rfl⟩ := List.mem_map.mp hr
      obtain ⟨l, arity⟩ := hc.1 r hm
      exact ⟨l, (List.length_map _).trans arity⟩
    · obtain ⟨r, hm, rfl⟩ := List.mem_map.mp hr
      obtain ⟨l, arity⟩ := hd.1 r hm
      exact ⟨l, (List.length_map _).trans arity⟩
  · intro row hr
    have map_valid {e f : ℕ} (g : Fin e → Fin f) {r : Row e} (h : r.ValidStructural p) :
        (r.mapEdges g).ValidStructural p := by
      rcases h with ⟨l, arity⟩ | ⟨flag, l, nonempty⟩
      · exact .inl ⟨l, (List.length_map _).trans arity⟩
      · exact .inr ⟨flag, l, fun hz => nonempty (List.map_eq_nil_iff.mp hz)⟩
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨r, hm, rfl⟩ := List.mem_map.mp hr
      exact map_valid _ (hc.2.1 r hm)
    · obtain ⟨r, hm, rfl⟩ := List.mem_map.mp hr
      exact map_valid _ (hd.2.1 r hm)

theorem product_isPlane {K : Type} {q : ℕ} {p : Palette K q}
    (hc : c.WellFormed p) (hd : d.WellFormed p) (pc : c.IsPlane) (pd : d.IsPlane)
    (ht : (c.product d).WellFormed p) : (c.product d).IsPlane := by
  let t := c.product d
  obtain ⟨J, hpair, hEuler, rows⟩ := c.productRows d hc hd
  let e := c.productDarts d
  have hr := rows.rotation_eq (t.closedDartRows_vertexRows ht)
  let map := t.toMapCode ht
  let hm := t.toMapCode_wellFormed ht
  let iso : J.Isomorphism (map.componentPermutationSystem hm) := by
    refine ⟨e.trans t.dartNumber, ?_, ?_⟩
    · intro x
      change t.dartNumber (e (J.left x)) = map.rotation (t.dartNumber (e x))
      rw [t.toMapCode_rotation ht, ← hr]
      simp [e]
    · intro x
      change t.dartNumber (e (J.right x)) = map.pairing (t.dartNumber (e x))
      rw [t.toMapCode_pairing ht, hpair]
      rcases x with ⟨x, b⟩ | ⟨x, b⟩ <;> cases b <;> rfl
  have h₁ := c.codeSystem_euler hc pc
  have h₂ := d.codeSystem_euler hd pd
  apply (t.isPlane_iff_toMapCode ht).mpr
  apply (map.isPlanar_iff_componentEulerMeasure_eq_zero hm).mpr
  rw [map.componentEulerMeasure_eq_eulerPotential_add_edgeCount hm, ← iso.eulerPotential_eq, hEuler,
    t.toMapCode_edgeCount ht]
  change (c.codeSystem hc).eulerPotential + (d.codeSystem hd).eulerPotential +
    ((c.edgeCount + d.edgeCount : ℕ) : ℤ) = 0
  omega

section Values

variable {K : Type} [CommSemiring K] {q : ℕ}

private theorem product_weight (p : Palette K q) (a : Fin (c.edgeCount + d.edgeCount) → Fin q) :
    (c.product d).weight p a = c.weight p (a ∘ Fin.castAdd d.edgeCount) * d.weight p (a ∘ Fin.natAdd c.edgeCount) := by
  simp only [Code.weight, product, List.map_append, List.map_map, Function.comp_def, rowValue_mapEdges,
    structuralValue_mapEdges, List.prod_append]
  ac_rfl

variable {c d}

theorem Realizes.product {n m : ℕ} {p : Palette K q} {V : (Fin n → Fin q) → K} {W : (Fin m → Fin q) → K}
    (h : c.Realizes p V) (h' : d.Realizes p W) : (c.product d).Realizes p
      (fun a => V (a ∘ Fin.castAdd m) * W (a ∘ Fin.natAdd n)) := by
  classical
  let t := c.product d
  have width : t.legs.length = n + m := by simp [t, h.width, h'.width]
  have hw := c.product_wellFormed d h.wellFormed h'.wellFormed h.structural h'.structural
  refine ⟨width, hw, c.product_isPlane d h.wellFormed h'.wellFormed h.plane h'.plane hw,
    c.product_structural d h.structural h'.structural, ?_⟩
  intro a
  let read₁ (i : Fin c.legs.length) : Fin t.legs.length :=
    Fin.cast width.symm (Fin.castAdd m (i.cast h.width))
  let read₂ (i : Fin d.legs.length) : Fin t.legs.length :=
    Fin.cast width.symm (Fin.natAdd n (i.cast h'.width))
  have pins₁ (i : Fin c.legs.length) : t.legs.get (read₁ i) =
      mapDart (Fin.castAdd d.edgeCount) (c.legs.get i) := by
    have hi : i.val < (c.legs.map (mapDart (Fin.castAdd d.edgeCount))).length := by simp
    change (c.legs.map (mapDart (Fin.castAdd d.edgeCount)) ++ _)[i.val] = _
    rw [List.getElem_append_left hi, List.getElem_map]
    rfl
  have pins₂ (i : Fin d.legs.length) : t.legs.get (read₂ i) =
      mapDart (Fin.natAdd c.edgeCount) (d.legs.get i) := by
    have hi : (c.legs.map (mapDart (Fin.castAdd d.edgeCount))).length ≤ n + i.val := by
      rw [List.length_map, h.width]
      exact Nat.le_add_right _ _
    have hbound : n + i.val < t.legs.length := by
      change n + i.val < (_ ++ d.legs.map (mapDart (Fin.natAdd c.edgeCount))).length
      rw [List.length_append, List.length_map, List.length_map, h.width]
      exact Nat.add_lt_add_left i.isLt n
    change (c.legs.map (mapDart (Fin.castAdd d.edgeCount)) ++ _)[n + i.val]'hbound = _
    simp only [List.getElem_append_right hi, List.length_map, h.width, Nat.add_sub_cancel_left, List.getElem_map]
    rfl
  let E := c.attachedAssignment (q := q) d.edgeCount
  have e₁ (b : (Fin c.edgeCount → Fin q) × (Fin d.edgeCount → Fin q)) :
      (E.symm b) ∘ Fin.castAdd d.edgeCount = b.1 := funext (c.attachedAssignment_old d.edgeCount b)
  have e₂ (b : (Fin c.edgeCount → Fin q) × (Fin d.edgeCount → Fin q)) :
      (E.symm b) ∘ Fin.natAdd c.edgeCount = b.2 := funext (c.attachedAssignment_new d.edgeCount b)
  let match₁ (b : Fin c.edgeCount → Fin q) := ∀ i : Fin c.legs.length, b (c.legs.get i).1 = a (read₁ i)
  let match₂ (b : Fin d.edgeCount → Fin q) := ∀ i : Fin d.legs.length, b (d.legs.get i).1 = a (read₂ i)
  have matchBoth (b : (Fin c.edgeCount → Fin q) × (Fin d.edgeCount → Fin q)) :
      (∀ i : Fin t.legs.length, E.symm b (t.legs.get i).1 = a i) ↔ match₁ b.1 ∧ match₂ b.2 := by
    constructor
    · intro hb
      constructor <;> intro i
      · simpa only [pins₁, mapDart, E, c.attachedAssignment_old] using hb (read₁ i)
      · simpa only [pins₂, mapDart, E, c.attachedAssignment_new] using hb (read₂ i)
    · intro hb i
      have hi : (i.cast width).cast width.symm = i := rfl
      rw [← hi]
      refine Fin.addCases (fun j => ?_) (fun k => ?_) (i.cast width)
      · have hj : (Fin.castAdd m j).cast width.symm = read₁ (j.cast h.width.symm) := rfl
        simpa only [hj, pins₁, mapDart, E, c.attachedAssignment_old] using hb.1 (j.cast h.width.symm)
      · have hk : (Fin.natAdd n k).cast width.symm = read₂ (k.cast h'.width.symm) := rfl
        simpa only [hk, pins₂, mapDart, E, c.attachedAssignment_new] using hb.2 (k.cast h'.width.symm)
  let term (state : Fin t.edgeCount → Fin q) :=
    if ∀ i : Fin t.legs.length, state (t.legs.get i).1 = a i then t.weight p state else 0
  calc
    _ = ∑ b, term (E.symm b) := (Equiv.sum_comp E.symm term).symm
    _ = ∑ b : (Fin c.edgeCount → Fin q) × (Fin d.edgeCount → Fin q),
        ((if match₁ b.1 then c.weight p b.1 else 0) * (if match₂ b.2 then d.weight p b.2 else 0)) := by
      apply Finset.sum_congr rfl
      intro b _
      unfold term
      have hw := (c.product_weight d p (E.symm b)).trans (congrArg₂ (· * ·)
        (congrArg (c.weight p) (e₁ b)) (congrArg (d.weight p) (e₂ b)))
      rw [ite_congr (propext (matchBoth b)) (fun _ => hw) (fun _ => rfl)]
      by_cases h₁ : match₁ b.1 <;> by_cases h₂ : match₂ b.2 <;> simp [h₁, h₂]
    _ = gadgetValue p c (a ∘ read₁) * gadgetValue p d (a ∘ read₂) := by
      rw [Fintype.sum_prod_type]
      simp only [gadgetValue, match₁, match₂, Function.comp_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
    _ = _ := by
      rw [h.value, h'.value]
      rfl

end Values

end Undec.Code
