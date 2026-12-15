module

public import Undec.Network.MapMoves
public import Undec.Network.Rotation
public import Undec.Core.Holant.Source.PermutationFormPermMappedWord
public import Undec.Core.Holant.Source.PermutationMarkedWordErasure

/-! Oriented vertex readings of group-labelled plane maps. -/

@[expose] public section

namespace Undec.Network

open Undec.Core.Holant.Source

variable {G : Type*} [Group G]

/-- The factors of the ordered product have exactly the conjugacy classes of
the given readings, with their multiplicities. -/
def ConjugateProduct (readings : List G) (value : G) : Prop :=
  ∃ factors : List G,
    (factors.map ConjClasses.mk).Perm (readings.map ConjClasses.mk) ∧ factors.prod = value

namespace ConjugateProduct

theorem of_perm {readings other : List G} {value : G}
    (h : ConjugateProduct readings value) (hp : readings.Perm other) :
    ConjugateProduct other value := by
  obtain ⟨factors, hclasses, hprod⟩ := h
  exact ⟨factors, hclasses.trans (hp.map _), hprod⟩

theorem congr_readings {readings other : List G} {value : G}
    (h : ConjugateProduct readings value)
    (hc : readings.map ConjClasses.mk = other.map ConjClasses.mk) :
    ConjugateProduct other value := by
  obtain ⟨factors, hclasses, hprod⟩ := h
  exact ⟨factors, hc ▸ hclasses, hprod⟩

private theorem conjugate_list_prod (g : G) (factors : List G) :
    (factors.map (fun x => g * x * g⁻¹)).prod = g * factors.prod * g⁻¹ := by
  induction factors with
  | nil => simp
  | cons a rest ih => simp only [List.map_cons, List.prod_cons, ih, conj_mul]

theorem of_isConj {readings : List G} {first second : G}
    (h : ConjugateProduct readings first) (hc : IsConj first second) :
    ConjugateProduct readings second := by
  obtain ⟨factors, hclasses, hprod⟩ := h
  obtain ⟨g, hg⟩ := isConj_iff.mp hc
  refine ⟨factors.map (fun x => g * x * g⁻¹), ?_, ?_⟩
  · have heq : (factors.map fun x => g * x * g⁻¹).map ConjClasses.mk =
        factors.map ConjClasses.mk := by
      rw [List.map_map]
      apply List.map_congr_left
      intro x _
      exact ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨g, rfl⟩).symm
    exact heq.symm ▸ hclasses
  · rw [conjugate_list_prod, hprod, hg]

theorem ordered {ι : Type*} (reading : ι → G) (vertices : List ι) {value : G}
    (h : ConjugateProduct (vertices.map reading) value) :
    ∃ order : List ι, order.Perm vertices ∧
      ∃ factors : List G, List.Forall₂ (fun i g => IsConj (reading i) g) order factors ∧
        factors.prod = value := by
  obtain ⟨factors, hclasses, hprod⟩ := h
  rw [List.map_map] at hclasses
  have hlift : ∀ (vertices : List ι) (factors : List G),
      (factors.map ConjClasses.mk).Perm (vertices.map (ConjClasses.mk ∘ reading)) →
      ∃ order : List ι, order.Perm vertices ∧
        List.Forall₂ (fun i g => IsConj (reading i) g) order factors := by
    intro vertices factors hp
    induction factors generalizing vertices with
    | nil =>
        have : vertices = [] := by simpa using hp.symm.length_eq
        subst vertices
        exact ⟨[], List.Perm.nil, List.Forall₂.nil⟩
    | cons a rest ih =>
        have ha : ConjClasses.mk a ∈ (a :: rest).map ConjClasses.mk := by simp
        obtain ⟨v, hv, heq⟩ := List.mem_map.mp (hp.mem_iff.mp ha)
        obtain ⟨before, after, rfl⟩ := List.append_of_mem hv
        have hp' : (v :: (before ++ after)).Perm (before ++ v :: after) :=
          List.perm_cons_append_cons _ (List.Perm.refl _)
        have htail := hp.trans (hp'.symm.map (ConjClasses.mk ∘ reading))
        rw [List.map_cons, List.map_cons, heq, List.perm_cons] at htail
        obtain ⟨order, horder, hterms⟩ := ih (before ++ after) htail
        exact ⟨v :: order, (horder.cons v).trans hp',
          List.Forall₂.cons (ConjClasses.mk_eq_mk_iff_isConj.mp heq) hterms⟩
  obtain ⟨order, horder, hterms⟩ := hlift vertices factors hclasses
  exact ⟨order, horder, factors, hterms, hprod⟩

private theorem split_head {head : G} {tail factors : List G}
    (hp : (factors.map ConjClasses.mk).Perm ((head :: tail).map ConjClasses.mk)) :
    ∃ (factor : G) (pre post : List G), factors = pre ++ factor :: post ∧
      ConjClasses.mk factor = ConjClasses.mk head ∧
      ((pre ++ post).map ConjClasses.mk).Perm (tail.map ConjClasses.mk) := by
  have hm : ConjClasses.mk head ∈ (head :: tail).map ConjClasses.mk := by simp
  obtain ⟨factor, hmem, hclass⟩ := List.mem_map.mp (hp.mem_iff.mpr hm)
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hmem
  have hmove : (factor :: (pre ++ post)).Perm (pre ++ factor :: post) := List.perm_middle.symm
  have hrest := (hmove.map ConjClasses.mk).trans hp
  rw [List.map_cons, List.map_cons, hclass, List.perm_cons] at hrest
  exact ⟨factor, pre, post, rfl, hclass, hrest⟩

theorem replace_head {head value : G} {tail pieces : List G}
    (h : ConjugateProduct (head :: tail) value) (hpieces : ConjugateProduct pieces head) :
    ConjugateProduct (pieces ++ tail) value := by
  obtain ⟨factors, hclasses, hprod⟩ := h
  obtain ⟨factor, pre, post, rfl, hclass, hrest⟩ := split_head hclasses
  obtain ⟨extra, hextra, hvalue⟩ := hpieces.of_isConj
    (ConjClasses.mk_eq_mk_iff_isConj.mp hclass).symm
  refine ⟨pre ++ extra ++ post, ?_, ?_⟩
  · simp only [List.map_append] at hrest ⊢
    rw [List.append_assoc]
    exact (List.perm_append_comm_assoc _ _ _).trans (hextra.append hrest)
  · simpa only [List.prod_append, List.prod_cons, hvalue, mul_assoc] using hprod

theorem boundary {outer : G} {inner : List G}
    (h : ConjugateProduct (outer :: inner) 1) : ConjugateProduct inner outer⁻¹ := by
  obtain ⟨factors, hclasses, hprod⟩ := h
  obtain ⟨factor, pre, post, rfl, hclass, hrest⟩ := split_head hclasses
  have hcyc : factor * (post.prod * pre.prod) = 1 := by
    simp only [List.prod_append, List.prod_cons] at hprod
    have h := congrArg (fun g => pre.prod⁻¹ * g * pre.prod) hprod
    simpa only [← mul_assoc, inv_mul_cancel_left, mul_one, one_mul, inv_mul_cancel] using h
  have hp : (post ++ pre).prod = factor⁻¹ := by
    rw [List.prod_append]
    exact eq_inv_of_mul_eq_one_right hcyc
  refine of_isConj ⟨post ++ pre, ?_, hp⟩ ?_
  · exact (List.perm_append_comm.map ConjClasses.mk).trans hrest
  obtain ⟨g, hg⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hclass)
  exact isConj_iff.mpr ⟨g, by rw [← conj_inv, hg]⟩

end ConjugateProduct

variable {α : Type*} [DecidableEq α]

/-- Each nonempty row lists one vertex's darts in cyclic order. Empty rows
carry the readings of isolated vertices, whose contributions are identities. -/
structure VertexRows (rotate : α → α) (rows : List (List α)) : Prop where
  nodup : rows.flatten.Nodup
  covers : ∀ dart, dart ∈ rows.flatten
  follows : ∀ row ∈ rows, ∀ dart ∈ row, row.formPerm dart = rotate dart

def vertexReading (label : α → G) (row : List α) : G := (row.map label).prod

omit [DecidableEq α] in
private theorem vertexReading_isConj_of_isRotated {label : α → G} {first second : List α}
    (h : first ~r second) : IsConj (vertexReading label first) (vertexReading label second) := by
  obtain ⟨n, rfl⟩ := h
  rw [List.rotate_eq_drop_append_take_mod]
  have hparts := congrArg (vertexReading label) (List.take_append_drop (n % first.length) first)
  refine isConj_iff.mpr ⟨(vertexReading label (first.take (n % first.length)))⁻¹, ?_⟩
  simp only [vertexReading, List.map_append, List.prod_append] at hparts ⊢
  rw [← hparts]
  rw [inv_mul_cancel_left, inv_inv]

omit [DecidableEq α] in
private theorem readings_eq_map_embedding {β : Type*}
    (embed : β → α) (label : α → G) (rows : List (List β)) :
    (rows.map (List.map embed)).map (vertexReading label) =
      rows.map (vertexReading (label ∘ embed)) := by
  simp [vertexReading, List.map_map, Function.comp_def]

namespace VertexRows

theorem perm {rotate : α → α} {rows other : List (List α)}
    (hr : VertexRows rotate rows) (hp : rows.Perm other) : VertexRows rotate other where
  nodup := hp.flatten.nodup_iff.mp hr.nodup
  covers x := hp.flatten.mem_iff.mp (hr.covers x)
  follows row hrow := hr.follows row (hp.mem_iff.mpr hrow)

/-- Choosing a different first dart in the first row preserves its rotation. -/
theorem rotate_head {rotate : α → α} {row : List α} {rest : List (List α)}
    (hr : VertexRows rotate (row :: rest)) {other : List α} (hc : row ~r other) :
    VertexRows rotate (other :: rest) where
  nodup := ((hc.perm.append_right rest.flatten).nodup_iff).mp hr.nodup
  covers x := (hc.perm.append_right rest.flatten).mem_iff.mp (hr.covers x)
  follows row' hrow' x hx := by
    rcases List.mem_cons.mp hrow' with rfl | hrest
    · rw [← List.formPerm_eq_of_isRotated ((List.nodup_append.mp hr.nodup).1) hc]
      exact hr.follows row (by simp) x (hc.perm.mem_iff.mpr hx)
    · exact hr.follows row' (by simp [hrest]) x hx

private theorem perm_extract {rotate : α → α} {rows : List (List α)}
    (hr : VertexRows rotate rows) (dart : α) :
    ∃ row rest, dart ∈ row ∧ rows.Perm (row :: rest) := by
  obtain ⟨row, hrow, hd⟩ := List.mem_flatten.mp (hr.covers dart)
  exact ⟨row, rows.erase row, hd, List.perm_cons_erase hrow⟩

omit [DecidableEq α] in
/-- A row can start at any one of its darts. -/
theorem rotate_to_first {l : List α} {dart : α} (hd : dart ∈ l) :
    ∃ tail, l ~r (dart :: tail) := by
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hd
  exact ⟨post ++ pre, List.isRotated_append (l := pre) (l' := dart :: post)⟩

omit [DecidableEq α] in
private theorem exists_map_eq {β : Type*} (f : β → α) (l : List α)
    (hrange : ∀ a ∈ l, a ∈ Set.range f) : ∃ raw : List β, raw.map f = l := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons a rest ih =>
      obtain ⟨b, rfl⟩ := hrange a (by simp)
      obtain ⟨raw, hraw⟩ := ih fun x hx => hrange x (by simp [hx])
      exact ⟨b :: raw, by simp [hraw]⟩

private theorem lift {β : Type*} [DecidableEq β]
    (e : β ↪ α) {rows : List (List α)} {rotate : β → β}
    (hcover : ∀ x, x ∈ rows.flatten ↔ x ∈ Set.range e) (hnodup : rows.flatten.Nodup)
    (hfollows : ∀ row ∈ rows, ∀ x : β, e x ∈ row → row.formPerm (e x) = e (rotate x)) :
    ∃ raw, raw.map (List.map e) = rows ∧ VertexRows rotate raw := by
  obtain ⟨raw, hraw⟩ := exists_map_eq (List.map e) rows (fun row hrow =>
    exists_map_eq e row fun x hx => (hcover x).mp (List.mem_flatten.mpr ⟨row, hrow, hx⟩))
  have hflat : raw.flatten.map e = rows.flatten := by rw [List.map_flatten, hraw]
  refine ⟨raw, hraw, (List.nodup_map_iff e.injective).mp (hflat ▸ hnodup), ?_, ?_⟩
  · intro x
    have hx : e x ∈ raw.flatten.map e := by rw [hflat]; exact (hcover _).mpr ⟨x, rfl⟩
    obtain ⟨y, hy, heq⟩ := List.mem_map.mp hx
    exact (e.injective heq) ▸ hy
  · intro row hrow x hx
    apply e.injective
    have hrow' : row.map e ∈ rows := hraw ▸ List.mem_map.mpr ⟨row, hrow, rfl⟩
    have hn := (List.nodup_flatten.mp hnodup).1 _ hrow'
    rw [← Permutation.formPerm_map_apply_of_mem row e hn x hx]
    exact hfollows _ hrow' x (List.mem_map.mpr ⟨x, hx, rfl⟩)

omit [DecidableEq α] in
private theorem head_rotate_readings {label : α → G} {a b : List α} {rest : List (List α)}
    (hc : a ~r b) {value : G}
    (h : ConjugateProduct ((b :: rest).map (vertexReading label)) value) :
    ConjugateProduct ((a :: rest).map (vertexReading label)) value := by
  apply h.congr_readings
  simp only [List.map_cons, List.cons.injEq, and_true]
  exact ConjClasses.mk_eq_mk_iff_isConj.mpr (vertexReading_isConj_of_isRotated hc).symm

omit [DecidableEq α] in
private theorem survives {a b : α} {l : List α} (hn : (a :: b :: l).Nodup)
    (hc : ∀ x, x ∈ a :: b :: l) : ∀ x, x ∈ l ↔ x ≠ a ∧ x ≠ b := by
  intro x
  have ha := (List.nodup_cons.mp hn).1
  have hb := (List.nodup_cons.mp (List.nodup_cons.mp hn).2).1
  refine ⟨fun hx => ⟨?_, ?_⟩, fun hx => ?_⟩
  · rintro rfl
    exact ha (List.mem_cons_of_mem _ hx)
  · rintro rfl
    exact hb hx
  · simpa [hx.1, hx.2] using hc x

end VertexRows

open Permutation Equiv.Perm

private theorem eraseReturn_apply_of_ne (p : Equiv.Perm α) {a x : α} (hne : x ≠ a) :
    eraseReturnPoint p a x = if p x = a then p a else p x := by
  rw [eraseReturnPoint, mul_apply]
  by_cases heq : p x = a
  · simp [heq]
  · rw [ite_eq_right heq, Equiv.swap_apply_of_ne_of_ne heq (fun h => hne (p.injective h))]

private theorem erasePair_apply_eraseReturn (p : Equiv.Perm α) {a b : α} (hab : a ≠ b)
    (x : PairSurvivor a b) : (erasePair p a b hab x).val =
      eraseReturnPoint (eraseReturnPoint p a) b x.val := by
  rw [erasePair_apply_val, eraseReturn_apply_of_ne _ x.prop.2,
    eraseReturn_apply_of_ne _ x.prop.1, eraseReturn_apply_of_ne _ hab.symm]
  have heq : erasePoint p a (pairSurvivorAfterFirst x) = secondAfterFirst hab ↔
      (erasePoint p a (pairSurvivorAfterFirst x)).val = b := Subtype.ext_iff
  simp only [heq, erasePoint_apply_val]
  rfl

private theorem eraseReturn_agrees {p q : Equiv.Perm α} {l : List α}
    (h : ∀ x ∈ l, p x = q x) (hc : ∀ x ∈ l, q x ∈ l) (a : α) :
    ∀ x ∈ l, eraseReturnPoint p a x = eraseReturnPoint q a x := by
  intro x hx
  by_cases hxa : x = a
  · subst x
    rw [eraseReturnPoint_fixed, eraseReturnPoint_fixed]
  · rw [eraseReturn_apply_of_ne _ hxa, eraseReturn_apply_of_ne _ hxa, h x hx]
    split
    · rename_i heq
      exact h a (heq ▸ hc x hx)
    · rfl

private theorem eraseReturn_closed {p : Equiv.Perm α} {l : List α}
    (hc : ∀ x ∈ l, p x ∈ l) (a : α) : ∀ x ∈ l, eraseReturnPoint p a x ∈ l := by
  intro x hx
  by_cases hxa : x = a
  · subst x
    simpa only [eraseReturnPoint_fixed] using hx
  · rw [eraseReturn_apply_of_ne _ hxa]
    split
    · rename_i heq
      exact hc a (heq ▸ hc x hx)
    · exact hc x hx

private theorem erasePair_agrees {p : Equiv.Perm α} {l : List α}
    (h : ∀ x ∈ l, p x = l.formPerm x) {a b : α} (hab : a ≠ b)
    (x : PairSurvivor a b) (hx : x.val ∈ l) :
    (erasePair p a b hab x).val = eraseReturnPoint (eraseReturnPoint l.formPerm a) b x.val := by
  rw [erasePair_apply_eraseReturn]
  exact eraseReturn_agrees (eraseReturn_agrees h (fun _ => List.formPerm_apply_mem_of_mem) a)
    (eraseReturn_closed (fun _ => List.formPerm_apply_mem_of_mem) a) b _ hx

private theorem deleteEdge_vertexRows (code : MapCode) (h : code.WellFormed)
    (a : Fin code.dartCount) {tail : List (Fin code.dartCount)} {rest : List (List (Fin code.dartCount))}
    (hr : VertexRows code.rotation ((a :: code.pairing a :: tail) :: rest)) :
    ∃ rows : List (List (Fin (code.deleteEdge h a).dartCount)),
      rows.map (List.map (code.deleteEdgeDart h a)) = tail :: rest ∧
      VertexRows (code.deleteEdge h a).rotation rows := by
  let b := code.pairing a
  let embed := code.deleteEdgeDart h a
  have hn : (a :: b :: (tail :: rest).flatten).Nodup := hr.nodup
  have hboth := VertexRows.survives hn hr.covers
  refine VertexRows.lift embed (fun x => (hboth x).trans
    (code.mem_range_deleteEdgeDart h a x).symm) (List.nodup_cons.mp (List.nodup_cons.mp hn).2).2 ?_
  intro row hrow x hx
  have hhead : a :: b :: tail ∈ (a :: code.pairing a :: tail) :: rest := List.mem_cons_self
  have hn' : (a :: b :: tail).Nodup := (List.nodup_flatten.mp hr.nodup).1 _ hhead
  rcases List.mem_cons.mp hrow with heq | hrest
  · subst row
    let survivor := code.deleteEdgeSurvivors h a x
    have hrot := congrArg Subtype.val (code.deleteEdge_rotation h a x)
    change embed ((code.deleteEdge h a).rotation x) =
      (erasePair (code.rotationPermutation h) a b (h.2.2 a).symm survivor).val at hrot
    rw [hrot, erasePair_agrees (l := a :: b :: tail)
      (fun y hy => (hr.follows _ hhead y hy).symm) _ survivor
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))]
    rw [eraseReturnPoint_formPerm_head _ _ hn',
      eraseReturnPoint_formPerm_head _ _ (List.nodup_cons.mp hn').2]
    rfl
  · have hmem : ∀ y ∈ row, y ≠ a ∧ y ≠ b := fun y hy =>
      (hboth y).mp (List.mem_flatten.mpr ⟨row, List.mem_cons_of_mem _ hrest, hy⟩)
    have hsucc := hr.follows row (by simp [hrest]) (embed x) hx
    have hnot := hmem _ (List.formPerm_apply_mem_of_mem hx)
    exact hsucc.trans (code.deleteEdge_rotation_of_successor_survives h a x
      (hsucc ▸ hnot.1) (hsucc ▸ hnot.2)).symm

/-- Deleting the two darts of a loop removes them from their common row and
retains the cyclic order of the remaining darts. -/
theorem deleteLoop_vertexRows (code : MapCode) (h : code.WellFormed)
    (a : Fin code.dartCount) {between after : List (Fin code.dartCount)}
    {rest : List (List (Fin code.dartCount))}
    (hr : VertexRows code.rotation ((a :: between ++ code.pairing a :: after) :: rest)) :
    ∃ rows : List (List (Fin (code.deleteEdge h a).dartCount)),
      rows.map (List.map (code.deleteEdgeDart h a)) = (between ++ after) :: rest ∧
      VertexRows (code.deleteEdge h a).rotation rows := by
  let b := code.pairing a
  let embed := code.deleteEdgeDart h a
  have hperm : ((a :: between ++ b :: after) :: rest).flatten.Perm
      (a :: b :: ((between ++ after) :: rest).flatten) := by
    simpa only [List.flatten_cons, List.cons_append, List.append_assoc] using
      (List.perm_middle (a := b) (l₁ := between) (l₂ := after ++ rest.flatten)).cons a
  have hn := hperm.nodup_iff.mp hr.nodup
  have hboth := VertexRows.survives hn (fun x => hperm.mem_iff.mp (hr.covers x))
  refine VertexRows.lift embed (fun x => (hboth x).trans (code.mem_range_deleteEdgeDart h a x).symm)
    (List.nodup_cons.mp (List.nodup_cons.mp hn).2).2 ?_
  intro row hrow x hx
  rcases List.mem_cons.mp hrow with rfl | hrest
  · have hhead : a :: between ++ b :: after ∈ (a :: between ++ b :: after) :: rest := List.mem_cons_self
    have hword := (List.nodup_flatten.mp hr.nodup).1 _ hhead
    let survivor := code.deleteEdgeSurvivors h a x
    have hrot := congrArg Subtype.val (code.deleteEdge_rotation h a x)
    change embed ((code.deleteEdge h a).rotation x) =
      (erasePair (code.rotationPermutation h) a b (h.2.2 a).symm survivor).val at hrot
    have hmem : survivor.val ∈ a :: between ++ b :: after := by
      rcases List.mem_append.mp hx with hi | hi
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ hi)
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ hi))
    rw [hrot, erasePair_agrees (l := a :: between ++ b :: after)
      (fun y hy => (hr.follows _ hhead y hy).symm) _ survivor hmem]
    simp only [List.cons_append] at hword ⊢
    rw [eraseReturnPoint_formPerm_head _ _ hword]
    have htail : (between ++ b :: after).Nodup := (List.nodup_cons.mp hword).2
    have hrotate : (between ++ b :: after) ~r (b :: after ++ between) := List.isRotated_append
    have hrotated := hrotate.perm.nodup_iff.mp htail
    rw [List.formPerm_eq_of_isRotated htail hrotate]
    simp only [List.cons_append] at hrotated ⊢
    rw [eraseReturnPoint_formPerm_head _ _ hrotated]
    have hrejoin : (after ++ between) ~r (between ++ after) := List.isRotated_append
    rw [List.formPerm_eq_of_isRotated (List.nodup_cons.mp hrotated).2 hrejoin]
    rfl
  · have hmem : ∀ y ∈ row, y ≠ a ∧ y ≠ b := fun y hy =>
      (hboth y).mp (List.mem_flatten.mpr ⟨row, List.mem_cons_of_mem _ hrest, hy⟩)
    have hsucc := hr.follows row (List.mem_cons_of_mem _ hrest) (embed x) hx
    have hnot := hmem _ (List.formPerm_apply_mem_of_mem hx)
    exact hsucc.trans (code.deleteEdge_rotation_of_successor_survives h a x
      (hsucc ▸ hnot.1) (hsucc ▸ hnot.2)).symm

private theorem formPerm_mapped_swap (l : List α) (hn : l.Nodup) (a b : α) :
    (l.map (Equiv.swap a b)).formPerm = Equiv.swap a b * l.formPerm * Equiv.swap a b := by
  let σ := Equiv.swap a b
  ext x
  obtain ⟨y, rfl⟩ := σ.surjective x
  change (l.map σ).formPerm (σ y) = σ (l.formPerm (σ (σ y)))
  simp only [σ, Equiv.swap_apply_self]
  by_cases hy : y ∈ l
  · exact formPerm_map_apply_of_mem l σ (hn.map σ.injective) y hy
  · have hmap : σ y ∉ l.map σ := by
      rintro hy'
      obtain ⟨z, hz, heq⟩ := List.mem_map.mp hy'
      exact hy (σ.injective heq ▸ hz)
    rw [List.formPerm_apply_of_notMem hmap, List.formPerm_apply_of_notMem hy]

private theorem swapped_vertex_words {a b : α} {left right : List α}
    (hnd : ((a :: left) ++ (b :: right)).Nodup)
    (hkeep : ∀ x ∈ left ++ right, x ≠ a ∧ x ≠ b) :
    ((b :: left) ++ (a :: right)).formPerm =
      ((a :: left).formPerm * (b :: right).formPerm) * Equiv.swap a b := by
  let σ := Equiv.swap a b
  have hleft : left.map σ = left := calc
    _ = left.map id := List.map_congr_left fun x hx =>
      Equiv.swap_apply_of_ne_of_ne (hkeep x (List.mem_append_left _ hx)).1
        (hkeep x (List.mem_append_left _ hx)).2
    _ = left := congrFun List.map_id_fun left
  have hright : right.map σ = right := calc
    _ = right.map id := List.map_congr_left fun x hx =>
      Equiv.swap_apply_of_ne_of_ne (hkeep x (List.mem_append_right _ hx)).1
        (hkeep x (List.mem_append_right _ hx)).2
    _ = right := congrFun List.map_id_fun right
  have hmap : ((a :: left) ++ (b :: right)).map σ = (b :: left) ++ (a :: right) := by
    simp only [List.map_append, List.map_cons, σ, Equiv.swap_apply_left, Equiv.swap_apply_right]
    rw [show Equiv.swap a b = σ from rfl, hleft, hright]
  rw [← hmap, formPerm_mapped_swap _ hnd, formPerm_merge_at_heads a b left right hnd]
  have hs : Equiv.swap a b * Equiv.swap a b = 1 := by
    ext x
    exact Equiv.swap_apply_self a b x
  simp only [← mul_assoc, hs, one_mul]

private theorem erase_swapped_words {a b : α} {left right : List α}
    (hn : ((b :: left) ++ (a :: right)).Nodup) :
    eraseReturnPoint (eraseReturnPoint ((b :: left) ++ (a :: right)).formPerm a) b =
      (left ++ right).formPerm := by
  have hn' := List.nodup_append_comm.mp hn
  have hn'' := (List.nodup_cons.mp hn').2
  have h1 : ((b :: left) ++ (a :: right)).formPerm = (a :: (right ++ b :: left)).formPerm :=
    List.formPerm_eq_of_isRotated hn List.isRotated_append
  have h2 : (right ++ b :: left).formPerm = (b :: (left ++ right)).formPerm :=
    List.formPerm_eq_of_isRotated hn'' List.isRotated_append
  rw [h1, eraseReturnPoint_formPerm_head a (right ++ (b :: left)) hn', h2,
    eraseReturnPoint_formPerm_head b (left ++ right) (List.nodup_append_comm.mp hn'')]

/-- Contracting an edge between two rows concatenates their remaining ports. -/
theorem contractEdge_vertexRows (code : MapCode) (h : code.WellFormed)
    (a : Fin code.dartCount) {left right : List (Fin code.dartCount)}
    {rest : List (List (Fin code.dartCount))}
    (hr : VertexRows code.rotation ((a :: left) :: (code.pairing a :: right) :: rest)) :
    ∃ rows : List (List (Fin (code.contractEdge h a).dartCount)),
      rows.map (List.map (code.contractEdgeDart h a)) = (left ++ right) :: rest ∧
      VertexRows (code.contractEdge h a).rotation rows := by
  let b := code.pairing a
  let r := code.rotationPermutation h
  let embed := code.contractEdgeDart h a
  have hab := (h.2.2 a).symm
  have hperm : (((a :: left) :: (b :: right) :: rest).flatten).Perm
      (a :: b :: ((left ++ right) :: rest).flatten) := by
    have h := (List.perm_middle (a := b) (l₁ := left) (l₂ := right ++ rest.flatten)).cons a
    simpa only [List.flatten_cons, List.cons_append, List.append_assoc] using h
  have hn := hperm.nodup_iff.mp hr.nodup
  have hboth := VertexRows.survives hn (fun x => hperm.mem_iff.mp (hr.covers x))
  refine VertexRows.lift embed (fun x => (hboth x).trans
    (code.mem_range_contractEdgeDart h a x).symm) (List.nodup_cons.mp (List.nodup_cons.mp hn).2).2 ?_
  intro row hrow x hx
  rcases List.mem_cons.mp hrow with heq | hrest
  · subst row
    have hsplit : (((a :: left) ++ (b :: right)) ++ rest.flatten).Nodup := by
      rw [List.append_assoc]
      exact hr.nodup
    have hwords := (List.nodup_append.mp hsplit).1
    have hdisj := List.disjoint_of_nodup_append hwords
    have hkeep : ∀ z ∈ left ++ right, z ≠ a ∧ z ≠ b := fun z hz =>
      (hboth z).mp (List.mem_flatten.mpr ⟨left ++ right, List.mem_cons_self, hz⟩)
    have hsplice := swapped_vertex_words hwords hkeep
    let σ := Equiv.swap a b
    have hagree (z : Fin code.dartCount) (hz : z ∈ (a :: left) ++ (b :: right)) :
        r z = ((a :: left).formPerm * (b :: right).formPerm) z := by
      rw [mul_apply]
      rcases List.mem_append.mp hz with hleft | hright
      · rw [List.formPerm_apply_of_notMem (fun hm => hdisj hleft hm)]
        exact (hr.follows (a :: left) List.mem_cons_self z hleft).symm
      · rw [List.formPerm_apply_of_notMem
          (fun hm => hdisj hm (List.formPerm_apply_mem_of_mem hright))]
        exact (hr.follows (b :: right) (List.mem_cons_of_mem _ List.mem_cons_self) z hright).symm
    have hswap : Equiv.swap (r a) (r b) * r = r * σ := by
      have hs : r * σ * r⁻¹ = Equiv.swap (r a) (r b) := Equiv.symm_trans_swap_trans a b r
      rw [← hs, mul_assoc, inv_mul_cancel, mul_one]
    have hlocal (z : Fin code.dartCount) (hz : z ∈ (b :: left) ++ (a :: right)) :
        (Equiv.swap (r a) (r b) * r) z = ((b :: left) ++ (a :: right)).formPerm z := by
      rw [hswap, hsplice, mul_apply, mul_apply]
      apply hagree (σ z)
      by_cases ha : z = a
      · subst z
        exact List.mem_append_right _ (by simp [σ])
      by_cases hb : z = b
      · subst z
        exact List.mem_append_left _ (by simp [σ])
      rw [show σ z = z from Equiv.swap_apply_of_ne_of_ne ha hb]
      simpa [ha, hb] using hz
    let survivor := code.contractEdgeSurvivors h a x
    have hrot := congrArg Subtype.val (code.contractEdge_rotation h a x)
    change embed ((code.contractEdge h a).rotation x) =
      (erasePair (Equiv.swap (r a) (r b) * r) a b hab survivor).val at hrot
    have hsurvivor : survivor.val ∈ (b :: left) ++ (a :: right) := by
      change embed x ∈ (b :: left) ++ (a :: right)
      rcases List.mem_append.mp hx with hl | hr
      · exact List.mem_append_left _ (List.mem_cons_of_mem _ hl)
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hr)
    have hfirst : ((a :: left) ++ (b :: right)).Perm (a :: b :: (left ++ right)) :=
      (List.perm_middle (a := b) (l₁ := left) (l₂ := right)).cons a
    have hsecond : ((b :: left) ++ (a :: right)).Perm (b :: a :: (left ++ right)) :=
      (List.perm_middle (a := a) (l₁ := left) (l₂ := right)).cons b
    have hswitch : (a :: b :: (left ++ right)).Perm (b :: a :: (left ++ right)) :=
      List.Perm.swap b a _
    have hwords' := ((hfirst.trans hswitch).trans hsecond.symm).nodup_iff.mp hwords
    rw [hrot, erasePair_agrees hlocal hab survivor hsurvivor, erase_swapped_words hwords']
    rfl
  · have hmem : ∀ y ∈ row, y ≠ a ∧ y ≠ b := fun y hy =>
      (hboth y).mp (List.mem_flatten.mpr ⟨row, List.mem_cons_of_mem _ hrest, hy⟩)
    have hsucc := hr.follows row (by simp [hrest]) (embed x) hx
    have hnot := hmem _ (List.formPerm_apply_mem_of_mem hx)
    exact hsucc.trans (code.contractEdge_rotation_of_successor_survives h a x
      (hsucc ▸ hnot.1) (hsucc ▸ hnot.2)).symm

/-- Two darts in a certified vertex row are in the same rotation cycle. -/
theorem sameCycle_of_mem_vertexRow {r : Equiv.Perm α} {rows : List (List α)}
    (hr : VertexRows r rows) {row : List α} (hrow : row ∈ rows)
    {a b : α} (ha : a ∈ row) (hb : b ∈ row) : r.SameCycle a b := by
  by_cases heq : a = b
  · exact heq ▸ Equiv.Perm.SameCycle.refl r a
  have hlen : 2 ≤ row.length := by
    rcases row with _ | ⟨x, _ | ⟨y, tail⟩⟩
    · simp at ha
    · simp at ha hb
      exact (heq (ha.trans hb.symm)).elim
    · simp
  have hret : FirstReturnOnMarked r {x | x ∈ row} row.formPerm := by
    intro x hx
    refine ⟨1, Nat.one_pos, ?_, fun n hn hlt => by omega⟩
    simpa only [pow_one] using (hr.follows row hrow x hx).symm
  exact hret.formPerm_sameCycle r row ((List.nodup_flatten.mp hr.nodup).1 row hrow) hlen a b ha hb

private theorem VertexRows.extract_adjacent {r : Equiv.Perm α} {rows : List (List α)}
    (hr : VertexRows r rows) (a : α) (hadj : r a ≠ a) :
    ∃ (row tail : List α) (rest : List (List α)), rows.Perm (row :: rest) ∧
      row ~r (a :: r a :: tail) := by
  obtain ⟨row, rest, ha, hp⟩ := hr.perm_extract a
  obtain ⟨tail, hrot⟩ := VertexRows.rotate_to_first ha
  have hr' := (hr.perm hp).rotate_head hrot
  have hf := hr'.follows (a :: tail) List.mem_cons_self a List.mem_cons_self
  rcases tail with _ | ⟨b, tail⟩
  · exact (hadj (by simpa using hf.symm)).elim
  · have hn := (List.nodup_flatten.mp hr'.nodup).1 (a :: b :: tail) List.mem_cons_self
    have heq : b = r a := (List.formPerm_apply_head a b tail hn).symm.trans hf
    exact ⟨row, tail, rest, hp, heq ▸ hrot⟩

private theorem VertexRows.extract_nonloop {r : Equiv.Perm α} {rows : List (List α)}
    (hr : VertexRows r rows) {a b : α} (hnonloop : ¬r.SameCycle a b) :
    ∃ (row₁ row₂ left right : List α) (rest : List (List α)),
      rows.Perm (row₁ :: row₂ :: rest) ∧ row₁ ~r (a :: left) ∧ row₂ ~r (b :: right) := by
  obtain ⟨row₁, remaining, ha, hp⟩ := hr.perm_extract a
  have hr' := hr.perm hp
  have hb : b ∈ remaining.flatten := by
    exact (List.mem_append.mp (hr'.covers b)).resolve_left
      (fun hm => hnonloop (sameCycle_of_mem_vertexRow hr' List.mem_cons_self ha hm))
  obtain ⟨row₂, hrow, hb⟩ := List.mem_flatten.mp hb
  obtain ⟨left, hleft⟩ := VertexRows.rotate_to_first ha
  obtain ⟨right, hright⟩ := VertexRows.rotate_to_first hb
  exact ⟨row₁, row₂, left, right, remaining.erase row₂,
    hp.trans ((List.perm_cons_erase hrow).cons row₁), hleft, hright⟩

/-- Choosing a different first dart in the second row preserves its rotation. -/
theorem VertexRows.rotate_second {rotate : α → α} {first second : List α}
    {rest : List (List α)} (hr : VertexRows rotate (first :: second :: rest))
    {other : List α} (hc : second ~r other) :
    VertexRows rotate (first :: other :: rest) := by
  have h1 := hr.perm (List.Perm.swap second first rest)
  exact (h1.rotate_head hc).perm (List.Perm.swap first other rest)

omit [DecidableEq α] in
private theorem VertexRows.second_rotate_readings {label : α → G} {first second other : List α}
    {rest : List (List α)} (hc : second ~r other) {value : G}
    (h : ConjugateProduct ((first :: other :: rest).map (vertexReading label)) value) :
    ConjugateProduct ((first :: second :: rest).map (vertexReading label)) value := by
  apply h.congr_readings
  simp only [List.map_cons, List.cons.injEq, and_true, true_and]
  exact ConjClasses.mk_eq_mk_iff_isConj.mpr (vertexReading_isConj_of_isRotated hc).symm

omit [DecidableEq α] in
private theorem conjugates_splice {label : α → G} {a b : α} (hpair : label b = (label a)⁻¹)
    (left right : List α) :
    ConjugateProduct [vertexReading label (a :: left), vertexReading label (b :: right)]
      (vertexReading label (left ++ right)) := by
  refine ⟨[vertexReading label (left ++ [a]), vertexReading label (b :: right)], ?_, ?_⟩
  · apply List.Perm.of_eq
    simp only [List.map_cons, List.cons.injEq, and_true]
    exact ConjClasses.mk_eq_mk_iff_isConj.mpr
      (vertexReading_isConj_of_isRotated List.isRotated_append).symm
  · simp only [vertexReading, List.map_cons, List.map_append, List.prod_cons, List.prod_nil,
      List.prod_append, List.map_nil, mul_one, hpair]
    rw [mul_assoc, mul_inv_cancel_left]

private def MapPictures (code : MapCode) (G : Type*) [Group G] : Prop :=
  code.IsPlanar → ∀ (label : Fin code.dartCount → G),
    (∀ dart, label (code.pairing dart) = (label dart)⁻¹) →
    ∀ rows, VertexRows code.rotation rows →
      ConjugateProduct (rows.map (vertexReading label)) 1

private theorem mapPictures_of_contract (code : MapCode) (hp : code.IsPlanar)
    (a : Fin code.dartCount) (hsep : ¬(code.rotationPermutation hp.1).SameCycle a (code.pairing a))
    (hsmall : MapPictures (code.contractEdge hp.1 a) G) :
    ∀ (label : Fin code.dartCount → G), (∀ dart, label (code.pairing dart) = (label dart)⁻¹) →
      ∀ rows, VertexRows code.rotation rows → ConjugateProduct (rows.map (vertexReading label)) 1 := by
  intro label hpair rows hr
  have hr' : VertexRows (code.rotationPermutation hp.1) rows := hr
  obtain ⟨first, second, left, right, rest, hperm, hleft, hright⟩ := hr'.extract_nonloop hsep
  have hr'' := ((hr.perm hperm).rotate_head hleft).rotate_second hright
  obtain ⟨newRows, hnew, hrot⟩ := contractEdge_vertexRows code hp.1 a hr''
  let smaller := code.contractEdge hp.1 a
  let embed := code.contractEdgeDart hp.1 a
  have hlabel : ∀ dart, (label ∘ embed) (smaller.pairing dart) = ((label ∘ embed) dart)⁻¹ := by
    intro dart
    exact (congrArg label (code.contractEdge_pairing hp.1 a dart)).trans (hpair (embed dart))
  have hprod := hsmall ((code.contractEdge_isPlanar_iff hp.1 a hsep).mpr hp)
    (label ∘ embed) hlabel newRows hrot
  rw [← readings_eq_map_embedding, hnew, List.map_cons] at hprod
  have hrestore := hprod.replace_head (conjugates_splice (hpair a) left right)
  change ConjugateProduct
    (((a :: left) :: (code.pairing a :: right) :: rest).map (vertexReading label)) 1 at hrestore
  exact (VertexRows.head_rotate_readings hleft (VertexRows.second_rotate_readings hright hrestore))
    |>.of_perm (hperm.symm.map _)

private theorem mapPictures_of_delete (code : MapCode) (hp : code.IsPlanar)
    (a : Fin code.dartCount) (hadj : code.rotation a = code.pairing a)
    (hsmall : MapPictures (code.deleteEdge hp.1 a) G) :
    ∀ (label : Fin code.dartCount → G), (∀ dart, label (code.pairing dart) = (label dart)⁻¹) →
      ∀ rows, VertexRows code.rotation rows → ConjugateProduct (rows.map (vertexReading label)) 1 := by
  intro label hpair rows hr
  have hr' : VertexRows (code.rotationPermutation hp.1) rows := hr
  have hne : code.rotationPermutation hp.1 a ≠ a := by
    change code.rotation a ≠ a
    rw [hadj]
    exact hp.1.2.2 a
  obtain ⟨row, tail, rest, hperm, hrow⟩ := hr'.extract_adjacent a hne
  change row ~r (a :: code.rotation a :: tail) at hrow
  rw [hadj] at hrow
  obtain ⟨newRows, hnew, hrot⟩ := deleteEdge_vertexRows code hp.1 a ((hr.perm hperm).rotate_head hrow)
  let smaller := code.deleteEdge hp.1 a
  let embed := code.deleteEdgeDart hp.1 a
  have hlabel : ∀ dart, (label ∘ embed) (smaller.pairing dart) = ((label ∘ embed) dart)⁻¹ := by
    intro dart
    exact (congrArg label (code.deleteEdge_pairing hp.1 a dart)).trans (hpair (embed dart))
  have hprod := hsmall ((code.deleteEdge_isPlanar_iff_adjacent hp.1 a hadj).mpr hp)
    (label ∘ embed) hlabel newRows hrot
  rw [← readings_eq_map_embedding, hnew] at hprod
  have hrestore : ConjugateProduct
      (((a :: code.pairing a :: tail) :: rest).map (vertexReading label)) 1 := by
    have hcancel : vertexReading label (a :: code.pairing a :: tail) = vertexReading label tail := by
      simp [vertexReading, hpair a]
    rwa [List.map_cons, hcancel, ← List.map_cons]
  exact (VertexRows.head_rotate_readings hrow hrestore).of_perm (hperm.symm.map _)

private theorem mapPictures (code : MapCode) : MapPictures code G := by
  intro hp
  by_cases hzero : code.dartCount = 0
  · intro label _ rows hrows
    clear hrows
    refine ⟨rows.map (vertexReading label), List.Perm.refl _, ?_⟩
    have hempty : IsEmpty (Fin code.dartCount) := ⟨fun dart =>
      Nat.not_lt_zero _ (lt_of_lt_of_le dart.isLt hzero.le)⟩
    induction rows with
    | nil => rfl
    | cons row rest ih =>
        rcases row with _ | ⟨dart, row⟩
        · simp [vertexReading, ih]
        · exact isEmptyElim dart
  by_cases h : ∃ dart, ¬(code.rotationPermutation hp.1).SameCycle dart (code.pairing dart)
  · obtain ⟨dart, hsep⟩ := h
    exact mapPictures_of_contract code hp dart hsep (mapPictures (code.contractEdge hp.1 dart))
  · push Not at h
    let dart : Fin code.dartCount := ⟨0, Nat.pos_of_ne_zero hzero⟩
    obtain ⟨a, ha⟩ := code.exists_adjacent_pair_of_planar_of_all_loops hp dart h
    exact mapPictures_of_delete code hp a ha (mapPictures (code.deleteEdge hp.1 a))
termination_by code.dartCount
decreasing_by
  · rw [MapCode.contractEdge_dartCount]
    omega
  · rw [MapCode.deleteEdge_dartCount]
    omega

/-- The oriented readings of a closed plane map multiply to the identity
after conjugating each reading once and choosing an order. -/
theorem pictures_closed (code : MapCode) (hp : code.IsPlanar) (label : Fin code.dartCount → G)
    (hpair : ∀ dart, label (code.pairing dart) = (label dart)⁻¹)
    (rows : List (List (Fin code.dartCount))) (hr : VertexRows code.rotation rows) :
    ConjugateProduct (rows.map (vertexReading label)) 1 :=
  mapPictures code hp label hpair rows hr

/-- Mark a row as the exterior vertex of a plane map. The inverse of its
reading is an ordered product of one conjugate of each internal reading. -/
theorem pictures_boundary (code : MapCode) (hp : code.IsPlanar) (label : Fin code.dartCount → G)
    (hpair : ∀ dart, label (code.pairing dart) = (label dart)⁻¹)
    (outer : List (Fin code.dartCount)) (internal : List (List (Fin code.dartCount)))
    (hr : VertexRows code.rotation (outer :: internal)) :
    ConjugateProduct (internal.map (vertexReading label)) (vertexReading label outer)⁻¹ :=
  (pictures_closed code hp label hpair _ hr).boundary

theorem VertexRows.map_equiv {β : Type*} [DecidableEq β]
    (e : α ≃ β) {r : α → α} {r' : β → β}
    {rows : List (List α)} (hr : VertexRows r rows) (hc : ∀ x, e (r x) = r' (e x)) :
    VertexRows r' (rows.map (List.map e)) where
  nodup := List.map_flatten ▸ hr.nodup.map e.injective
  covers y := by
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [← List.map_flatten]
    exact List.mem_map.mpr ⟨x, hr.covers x, rfl⟩
  follows row hrow y hy := by
    obtain ⟨source, hs, rfl⟩ := List.mem_map.mp hrow
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    have hn := ((List.nodup_flatten.mp hr.nodup).1 source hs).map e.injective
    rw [formPerm_map_apply_of_mem source e hn x hx, hr.follows source hs x hx, hc]

theorem VertexRows.rotation_eq {r s : α → α} {rows : List (List α)}
    (hr : VertexRows r rows) (hs : VertexRows s rows) : r = s := by
  funext d
  obtain ⟨row, hi, hd⟩ := List.mem_flatten.mp (hr.covers d)
  exact (hr.follows row hi d hd).symm.trans (hs.follows row hi d hd)

theorem VertexRows.sum {β : Type*} [DecidableEq β]
    {r : α → α} {s : β → β} {left : List (List α)} {right : List (List β)}
    (hl : VertexRows r left) (hr : VertexRows s right) :
    VertexRows (Sum.map r s) (left.map (List.map Sum.inl) ++ right.map (List.map Sum.inr)) := by
  have hflat : (left.map (List.map Sum.inl) ++ right.map (List.map Sum.inr)).flatten =
      left.flatten.map Sum.inl ++ right.flatten.map Sum.inr := by
    rw [List.flatten_append, ← List.map_flatten, ← List.map_flatten]
  refine ⟨?_, ?_, ?_⟩
  · rw [hflat, List.nodup_append]
    refine ⟨hl.nodup.map Sum.inl_injective, hr.nodup.map Sum.inr_injective, ?_⟩
    intro x hx y hy hxy
    subst y
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨b, _, hbad⟩ := List.mem_map.mp hy
    cases hbad
  · rw [hflat]
    rintro (a | b)
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨a, hl.covers a, rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨b, hr.covers b, rfl⟩)
  · intro row hrow x hx
    rcases List.mem_append.mp hrow with hrow | hrow
    · obtain ⟨old, hold, rfl⟩ := List.mem_map.mp hrow
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
      have hn : (old.map (Sum.inl : α → α ⊕ β)).Nodup :=
        ((List.nodup_flatten.mp hl.nodup).1 old hold).map Sum.inl_injective
      rw [formPerm_map_apply_of_mem old _ hn a ha, hl.follows old hold a ha]
      rfl
    · obtain ⟨old, hold, rfl⟩ := List.mem_map.mp hrow
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
      have hn : (old.map (Sum.inr : β → α ⊕ β)).Nodup :=
        ((List.nodup_flatten.mp hr.nodup).1 old hold).map Sum.inr_injective
      rw [formPerm_map_apply_of_mem old _ hn b hb, hr.follows old hold b hb]
      rfl

theorem VertexRows.join_heads {rotate : α → α} {a b : α} {left right : List α}
    {rest : List (List α)} (hr : VertexRows rotate ((a :: left) :: (b :: right) :: rest)) :
    VertexRows (fun d => Equiv.swap a b (rotate d)) (((a :: left) ++ (b :: right)) :: rest) := by
  have hflat : (((a :: left) ++ (b :: right)) :: rest).flatten =
      ((a :: left) :: (b :: right) :: rest).flatten := List.append_assoc _ _ _
  refine ⟨hflat ▸ hr.nodup, fun d => hflat ▸ hr.covers d, ?_⟩
  have hnodup : (((a :: left) ++ (b :: right)) ++ rest.flatten).Nodup := by
    rw [List.append_assoc]
    exact hr.nodup
  have hn := (List.nodup_append.mp hnodup).1
  have hd := List.disjoint_of_nodup_append hn
  intro row hrow dart hmem
  rcases List.mem_cons.mp hrow with hrow | hrow
  · subst row
    rw [formPerm_merge_at_heads a b left right hn, mul_apply, mul_apply]
    apply congrArg (Equiv.swap a b)
    rcases List.mem_append.mp hmem with ha | hb
    · rw [List.formPerm_apply_of_notMem (fun h => hd ha h)]
      exact hr.follows _ List.mem_cons_self dart ha
    · rw [List.formPerm_apply_of_notMem (fun hx => hd hx (List.formPerm_apply_mem_of_mem hb))]
      exact hr.follows _ (List.mem_cons_of_mem _ List.mem_cons_self) dart hb
  · have hrot := hr.follows row (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hrow)) dart hmem
    have himage : rotate dart ∈ row := hrot ▸ List.formPerm_apply_mem_of_mem hmem
    have hne (x : α) (hx : x ∈ (a :: left) ++ (b :: right)) : rotate dart ≠ x := fun h =>
      List.disjoint_of_nodup_append hnodup hx
        (List.mem_flatten.mpr ⟨row, hrow, h ▸ himage⟩)
    rw [hrot, Equiv.swap_apply_of_ne_of_ne
      (hne a (List.mem_append_left _ List.mem_cons_self))
      (hne b (List.mem_append_right _ List.mem_cons_self))]

theorem VertexRows.drop_empty_head {rotate : α → α} {rows : List (List α)}
    (h : VertexRows rotate ([] :: rows)) : VertexRows rotate rows where
  nodup := h.nodup
  covers := h.covers
  follows row hr := h.follows row (List.mem_cons_of_mem _ hr)

end Undec.Network

namespace Undec.Code

open Network
open Undec.Core.Holant.Source

variable {G : Type*} [Group G]

def tagDart {n : ℕ} (side : Bool) (e : Fin n) : Fin n × Bool := (e, side)

/-- Internal vertices in the code's order, with their darts in the specified
anticlockwise order. -/
def vertexDartRows (c : Code) : List (List (Dart c)) :=
  c.left.map (fun row => row.ports.map (tagDart false)) ++
    c.right.map (fun row => row.ports.map (tagDart true))

/-- Group readings of all internal vertices. -/
def vertexReadings (c : Code) (label : Dart c → G) : List G :=
  c.vertexDartRows.map (vertexReading label)

theorem count_tagDart {n : ℕ} (ports : List (Fin n)) (edge : Fin n) (tag side : Bool) :
    (ports.map (tagDart tag)).count (edge, side) =
      if tag = side then ports.count edge else 0 := by
  by_cases h : tag = side
  · subst side
    rw [ite_eq_left rfl]
    exact List.count_map_of_injective ports (tagDart tag)
      (fun _ _ heq => congrArg Prod.fst heq) edge
  · rw [ite_eq_right h]
    apply List.count_eq_zero_of_not_mem
    rintro hmem
    obtain ⟨_, _, heq⟩ := List.mem_map.mp hmem
    exact h (congrArg Prod.snd heq)

theorem flatten_vertexDartRows (c : Code) :
    c.vertexDartRows.flatten =
      (sidePorts c.left).map (tagDart false) ++ (sidePorts c.right).map (tagDart true) := by
  simp [vertexDartRows, sidePorts, List.flatMap_def, List.map_flatten, List.map_map,
    Function.comp_def]

/-- Complete dart rows with a boundary on one side give the code's incidence equations. -/
theorem wellFormed_of_vertexRows {K : Type} {d : ℕ} {p : Palette K d} (c : Code)
    {rotate : Dart c → Dart c} (hs : VertexRows rotate (c.legs.reverse :: c.vertexDartRows))
    (side : Bool) (hboundary : ∀ i : Fin c.legs.length, (c.legs.get i).2 = side)
    (hleft : ∀ row ∈ c.left, row.Valid p.left) (hright : ∀ row ∈ c.right, row.ValidStructural p) :
    c.WellFormed p := by
  refine ⟨hleft, hright, fun edge => ?_⟩
  have hcount (b : Bool) : (c.legs.reverse :: c.vertexDartRows).flatten.count (edge, b) = 1 :=
    Nat.le_antisymm (List.nodup_iff_count_le_one.mp hs.nodup (edge, b))
      (List.count_pos_iff.mpr (hs.covers (edge, b)))
  have hfalse := hcount false
  have htrue := hcount true
  simp only [List.flatten_cons, c.flatten_vertexDartRows, List.count_append, List.count_reverse,
    Code.count_tagDart, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, Nat.zero_add,
    Nat.add_zero] at hfalse htrue
  have hn : c.legs.count (edge, !side) = 0 := by
    apply List.count_eq_zero_of_not_mem
    intro hm
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hm
    have hb := (hboundary i).symm.trans (congrArg Prod.snd hi)
    cases side <;> contradiction
  refine ⟨by omega, by omega, ?_⟩
  cases side <;> simp only [Bool.not_false, Bool.not_true] at hn <;> omega

private theorem count_closedDartRows {K : Type} {d : ℕ} {p : Palette K d} (c : Code)
    (h : c.WellFormed p) (dart : Dart c) :
    (c.legs.reverse :: c.vertexDartRows).flatten.count dart = 1 := by
  obtain ⟨edge, side⟩ := dart
  rw [List.flatten_cons, flatten_vertexDartRows, List.count_append, List.count_append,
    List.count_reverse, count_tagDart, count_tagDart]
  cases side
  · simpa [Nat.add_comm] using (h.2.2 edge).1
  · simpa [Nat.add_comm] using (h.2.2 edge).2.1

private theorem formPerm_get_eq_cyclicNext {α : Type} [DecidableEq α]
    (l : List α) (hn : l.Nodup) (i : Fin l.length) :
    l.formPerm (l.get i) = cyclicNext l i := by
  simpa [List.get_eq_getElem, cyclicNext] using List.formPerm_apply_getElem l hn i.val i.isLt

private theorem formPerm_row_eq_canonicalRotation {K : Type} {d : ℕ} {p : Palette K d}
    (c : Code) (h : c.WellFormed p) (tag : Bool) (row : Row c.edgeCount)
    (hn : (row.ports.map (tagDart tag)).Nodup)
    (hside : ∀ i : Fin row.ports.length,
      c.canonicalRotation h ((row.ports.get i), tag) = (cyclicNext row.ports i, tag))
    (dart : Dart c) (hd : dart ∈ row.ports.map (tagDart tag)) :
    (row.ports.map (tagDart tag)).formPerm dart = c.canonicalRotation h dart := by
  obtain ⟨edge, he, rfl⟩ := List.mem_map.mp hd
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp he
  rw [Permutation.formPerm_map_apply_of_mem row.ports (tagDart tag) hn _
    (List.get_mem _ _), formPerm_get_eq_cyclicNext _ (List.Nodup.of_map _ hn) i]
  exact (hside i).symm

private theorem formPerm_boundary_eq_canonicalRotation {K : Type} {d : ℕ} {p : Palette K d}
    (c : Code) (h : c.WellFormed p) (hn : c.legs.Nodup) (dart : Dart c) (hd : dart ∈ c.legs.reverse) :
    c.legs.reverse.formPerm dart = c.canonicalRotation h dart := by
  let prev := c.legs.formPerm.symm dart
  have himage : c.legs.formPerm prev = dart := c.legs.formPerm.apply_symm_apply dart
  have hprev : prev ∈ c.legs := List.mem_of_formPerm_apply_mem
    (himage.symm ▸ List.mem_reverse.mp hd)
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hprev
  have hcurrent : cyclicNext c.legs i = dart := by
    rw [← formPerm_get_eq_cyclicNext c.legs hn i, hi, himage]
  have hrot := (c.canonicalRotation_matches h).2.2 i
  rw [hcurrent, hi] at hrot
  rw [List.formPerm_reverse]
  exact hrot.symm

/-- The canonical rotation follows the given rows, including the reversed
boundary at its exterior vertex. -/
theorem closedDartRows_vertexRows {K : Type} {d : ℕ} {p : Palette K d}
    (c : Code) (h : c.WellFormed p) :
    VertexRows (c.canonicalRotation h) (c.legs.reverse :: c.vertexDartRows) := by
  have hcount := c.count_closedDartRows h
  have hnodup : (c.legs.reverse :: c.vertexDartRows).flatten.Nodup :=
    List.nodup_iff_count_le_one.mpr (fun a => (hcount a).le)
  refine ⟨hnodup, fun a => List.count_pos_iff.mp (by rw [hcount]; exact Nat.one_pos), ?_⟩
  intro row hrow dart hdart
  have hn := (List.nodup_flatten.mp hnodup).1 row hrow
  rcases List.mem_cons.mp hrow with houter | hinternal
  · subst row
    exact c.formPerm_boundary_eq_canonicalRotation h (List.nodup_reverse.mp hn) dart hdart
  · change row ∈ c.left.map (fun source => source.ports.map (tagDart false)) ++
      c.right.map (fun source => source.ports.map (tagDart true)) at hinternal
    rcases List.mem_append.mp hinternal with hleft | hright
    · obtain ⟨source, hsource, rfl⟩ := List.mem_map.mp hleft
      exact c.formPerm_row_eq_canonicalRotation h false source hn
        ((c.canonicalRotation_matches h).1 source hsource) dart hdart
    · obtain ⟨source, hsource, rfl⟩ := List.mem_map.mp hright
      exact c.formPerm_row_eq_canonicalRotation h true source hn
        ((c.canonicalRotation_matches h).2.1 source hsource) dart hdart

/-- The pictures lemma for a plane network. Read each dangling edge at its
internal end in boundary order. The result is an ordered product of one
conjugate of the anticlockwise reading of each internal vertex. -/
theorem pictures {K : Type} {d : ℕ} {p : Palette K d} (c : Code)
    (h : c.WellFormed p) (hp : c.IsPlane) (label : Dart c → G)
    (hpair : ∀ dart, label (flipPerm c dart) = (label dart)⁻¹) :
    ConjugateProduct (c.vertexReadings label) (vertexReading (label ∘ flipPerm c) c.legs) := by
  let map := c.toMapCode h
  let e := c.dartNumber
  let lab := label ∘ e.symm
  have hpair' : ∀ dart, lab (map.pairing dart) = (lab dart)⁻¹ := by
    intro dart
    obtain ⟨x, rfl⟩ := e.surjective dart
    change label (e.symm (map.pairing (e x))) = (label (e.symm (e x)))⁻¹
    rw [c.toMapCode_pairing h x, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact hpair x
  have hrow := VertexRows.map_equiv e (c.closedDartRows_vertexRows h)
    (fun x => (c.toMapCode_rotation h x).symm)
  have hresult : ConjugateProduct
      ((c.vertexDartRows.map (List.map e)).map (vertexReading lab))
      (vertexReading lab (c.legs.reverse.map e))⁻¹ :=
    pictures_boundary map ((c.isPlane_iff_toMapCode h).mp hp) lab hpair'
      (c.legs.reverse.map e) (c.vertexDartRows.map (List.map e)) hrow
  have hlabel : lab ∘ e = label := by
    funext x
    simp [lab]
  have houter : (vertexReading lab (c.legs.reverse.map e))⁻¹ =
      vertexReading (label ∘ flipPerm c) c.legs := by
    simp only [vertexReading, List.map_map, hlabel, List.map_reverse, List.prod_reverse_noncomm,
      inv_inv]
    congr 1
    exact List.map_congr_left (fun x _ => (hpair x).symm)
  rw [readings_eq_map_embedding e lab c.vertexDartRows, hlabel, houter] at hresult
  exact hresult

/-- Closed plane networks have boundary reading one. -/
theorem pictures_closed {K : Type} {d : ℕ} {p : Palette K d} (c : Code)
    (h : c.WellFormed p) (hp : c.IsPlane) (hclosed : c.legs = [])
    (label : Dart c → G) (hpair : ∀ dart, label (flipPerm c dart) = (label dart)⁻¹) :
    ConjugateProduct (c.vertexReadings label) 1 := by
  simpa [hclosed, vertexReading] using c.pictures h hp label hpair

end Undec.Code
