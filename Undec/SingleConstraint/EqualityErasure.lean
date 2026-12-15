module

public import Undec.Statement.Defs

/-! Erasing an internal equality edge from the finite sum over dart colours. -/

@[expose] public section

namespace Undec.SingleConstraint

open scoped Classical BigOperators

variable {α β : Type} {q : ℕ}

/-- A row is monochromatic if all of its darts receive the same colour. -/
def Monochromatic (row : List α) (colour : α → Fin q) : Prop :=
  ∀ x ∈ row, ∀ y ∈ row, colour x = colour y

/-- The compatible colourings of an edge pairing with a list of equality rows. -/
def EqualityColouring (pairing : α → α) (rows : List (List α)) (q : ℕ) :=
  {colour : α → Fin q // (∀ dart, colour (pairing dart) = colour dart) ∧
    ∀ row ∈ rows, Monochromatic row colour}

noncomputable instance [Fintype α] (pairing : α → α) (rows : List (List α)) :
    Fintype (EqualityColouring pairing rows q) := by
  classical
  unfold EqualityColouring
  infer_instance

/-- A row read after renumbering its darts has the pulled-back colour condition. -/
theorem monochromatic_map (e : β → α) (row : List β) (s : α → Fin q) :
    Monochromatic (row.map e) s ↔ Monochromatic row (s ∘ e) := by
  constructor
  · intro h x hx y hy
    exact h (e x) (List.mem_map_of_mem hx) (e y) (List.mem_map_of_mem hy)
  · intro h x hx y hy
    obtain ⟨x', hx', rfl⟩ := List.mem_map.mp hx
    obtain ⟨y', hy', rfl⟩ := List.mem_map.mp hy
    exact h x' hx' y' hy'

private theorem monochromatic_cons (a : α) (row : List α) (s : α → Fin q) :
    Monochromatic (a :: row) s ↔ ∀ b ∈ row, s b = s a := by
  constructor
  · exact fun h b hb => h b (List.mem_cons_of_mem _ hb) a List.mem_cons_self
  · intro h x hx y hy
    have shade (z : α) (hz : z ∈ a :: row) : s z = s a := by
      rcases List.mem_cons.mp hz with rfl | hz
      · rfl
      · exact h z hz
    exact (shade x hx).trans (shade y hy).symm

/-- On colourings respecting an edge, the two endpoint equality rows have
the same conditions as their concatenation. -/
theorem monochromatic_merge {a b : α} {left right : List α} {s : α → Fin q} (same : s a = s b) :
    Monochromatic (a :: left) s ∧ Monochromatic (b :: right) s ↔
      Monochromatic (a :: b :: (left ++ right)) s := by
  simp only [monochromatic_cons, List.mem_cons, List.mem_append]
  constructor
  · rintro ⟨hl, hr⟩ x (rfl | hx | hx)
    · exact same.symm
    · exact hl x hx
    · exact (hr x hx).trans same.symm
  · intro h
    exact ⟨fun x hx => h x (Or.inr (Or.inl hx)),
      fun x hx => (h x (Or.inr (Or.inr hx))).trans same⟩

section Reorder

variable [Fintype α] (pairing : α → α) (weight : (α → Fin q) → Qbar)

private theorem equality_sum_congr (first second : List (List α))
    (congr : ∀ s : α → Fin q, (∀ x, s (pairing x) = s x) →
      ((∀ row ∈ first, Monochromatic row s) ↔ ∀ row ∈ second, Monochromatic row s)) :
    (∑ s : EqualityColouring pairing first q, weight s.val) =
      ∑ s : EqualityColouring pairing second q, weight s.val := by
  let e : EqualityColouring pairing first q ≃ EqualityColouring pairing second q :=
    Equiv.subtypeEquivRight (fun s => by
      constructor
      · rintro ⟨paired, mono⟩
        exact ⟨paired, (congr s paired).mp mono⟩
      · rintro ⟨paired, mono⟩
        exact ⟨paired, (congr s paired).mpr mono⟩)
  exact Equiv.sum_comp e (fun s => weight s.val)

/-- A permutation of the equality rows leaves the finite sum unchanged. -/
theorem equality_sum_perm {first second : List (List α)} (perm : first.Perm second) :
    (∑ s : EqualityColouring pairing first q, weight s.val) =
      ∑ s : EqualityColouring pairing second q, weight s.val := by
  apply equality_sum_congr
  intro _ _
  simp only [perm.mem_iff]

/-- A permutation of the ports of an equality row leaves its weight unchanged. -/
theorem equality_sum_perm_head {first second : List α} (perm : first.Perm second)
    (tail : List (List α)) :
    (∑ s : EqualityColouring pairing (first :: tail) q, weight s.val) =
      ∑ s : EqualityColouring pairing (second :: tail) q, weight s.val := by
  apply equality_sum_congr
  intro s _
  have same : Monochromatic first s ↔ Monochromatic second s := by
    simp only [Monochromatic, perm.mem_iff]
  simp only [List.forall_mem_cons, same]

/-- The two endpoint rows of a paired edge can be collected into one colour
constraint before the edge is erased. -/
theorem equality_sum_merge {a b : α} (paired : pairing a = b)
    (left right : List α) (tail : List (List α)) :
    (∑ s : EqualityColouring pairing ((a :: left) :: (b :: right) :: tail) q, weight s.val) =
      ∑ s : EqualityColouring pairing ((a :: b :: (left ++ right)) :: tail) q, weight s.val := by
  apply equality_sum_congr
  intro s hs
  have same : s a = s b := by simpa only [paired] using (hs a).symm
  simp only [List.forall_mem_cons, ← and_assoc, monochromatic_merge same]

/-- Nullary equality rows can be removed from the finite colour sum. -/
theorem equality_sum_removeEmpty (rows : List (List α)) :
    (∑ s : EqualityColouring pairing rows q, weight s.val) =
      ∑ s : EqualityColouring pairing (rows.filter (fun row => !row.isEmpty)) q, weight s.val := by
  apply equality_sum_congr
  intro s _
  constructor
  · intro mono row h
    exact mono row (List.mem_filter.mp h).1
  · intro mono row h
    by_cases empty : row = []
    · subst row
      simp [Monochromatic]
    · exact mono row (List.mem_filter.mpr ⟨h, by simpa using empty⟩)

end Reorder

section Erase

variable (e : β ↪ α) (a b : α)
variable (covers : ∀ x, x ∈ Set.range e ↔ x ≠ a ∧ x ≠ b)

private noncomputable def fill (s : β → Fin q) (t : Fin q) (x : α) : Fin q :=
  if h : x ∈ Set.range e then s (Classical.choose h) else t

private theorem fill_embed (s : β → Fin q) (t : Fin q) (x : β) :
    fill e s t (e x) = s x := by
  unfold fill
  let h : e x ∈ Set.range e := Set.mem_range_self x
  rw [dite_eq_left h, e.injective (Classical.choose_spec h)]

include covers in
private theorem fill_start (s : β → Fin q) (t : Fin q) : fill e s t a = t :=
  dite_eq_right fun h => ((covers a).mp h).1 rfl

include covers in
private theorem fill_end (s : β → Fin q) (t : Fin q) : fill e s t b = t :=
  dite_eq_right fun h => ((covers b).mp h).2 rfl

variable (oldPair : α → α) (newPair : β → β)
variable (commute : ∀ x, e (newPair x) = oldPair (e x))
variable (firstPair : oldPair a = b) (secondPair : oldPair b = a)
variable (head : List β) (tail : List (List β))

private abbrev HeadColour (s : β → Fin q) :=
  {t : Fin q // ∀ x ∈ head, s x = t}

private noncomputable instance (s : β → Fin q) : Fintype (HeadColour head s) := by
  classical
  unfold HeadColour
  infer_instance

private def eraseRow (s :
    EqualityColouring oldPair ((a :: b :: head.map e) :: tail.map (List.map e)) q) :
    EqualityColouring newPair (head :: tail) q := by
  refine ⟨s.val ∘ e, ?_, ?_⟩
  · intro x
    exact (congrArg s.val (commute x)).trans (s.property.1 (e x))
  · rintro row (hrow : row ∈ head :: tail)
    apply (monochromatic_map e _ _).mp
    rcases List.mem_cons.mp hrow with rfl | hrow
    · intro x hx y hy
      exact s.property.2 _ List.mem_cons_self x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)) y
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy))
    · exact s.property.2 _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hrow))

include covers commute firstPair secondPair in
private theorem compatible_fill (s : EqualityColouring newPair (head :: tail) q)
    (t : HeadColour head s.val) :
    (∀ x, fill e s.val t.val (oldPair x) = fill e s.val t.val x) ∧
      ∀ row ∈ (a :: b :: head.map e) :: tail.map (List.map e),
        Monochromatic row (fill e s.val t.val) := by
  constructor
  · intro x
    by_cases ha : x = a
    · subst x
      rw [firstPair, fill_start e a b covers, fill_end e a b covers]
    · by_cases hb : x = b
      · subst x
        rw [secondPair, fill_start e a b covers, fill_end e a b covers]
      · obtain ⟨y, rfl⟩ := (covers x).mpr ⟨ha, hb⟩
        rw [← commute, fill_embed, fill_embed]
        exact s.property.1 y
  · intro row hrow
    rcases List.mem_cons.mp hrow with rfl | hrow
    · rw [monochromatic_cons]
      intro x hx
      rcases List.mem_cons.mp hx with same | hx
      · rw [same, fill_start e a b covers, fill_end e a b covers]
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        rw [fill_start e a b covers, fill_embed]
        exact t.property y hy
    · obtain ⟨orig, horig, rfl⟩ := List.mem_map.mp hrow
      rw [monochromatic_map]
      have hf : fill e s.val t.val ∘ e = s.val := funext (fill_embed e s.val t.val)
      rw [hf]
      exact s.property.2 _ (List.mem_cons_of_mem _ horig)

/-- After erasing the edge, the remaining row colours determine the erased
colour when the row has a surviving dart. -/
private noncomputable def erasureEquiv :
    EqualityColouring oldPair ((a :: b :: head.map e) :: tail.map (List.map e)) q ≃
      (Σ s : EqualityColouring newPair (head :: tail) q, HeadColour head s.val) where
  toFun s :=
    ⟨eraseRow e a b oldPair newPair commute head tail s, ⟨s.val a, fun x hx =>
      (monochromatic_cons a _ s.val).mp (s.property.2 _ List.mem_cons_self) (e x)
        (List.mem_cons_of_mem _ (List.mem_map_of_mem hx))⟩⟩
  invFun st := ⟨fill e st.1.val st.2.val,
    compatible_fill e a b covers oldPair newPair commute firstPair secondPair head tail st.1 st.2⟩
  left_inv s := by
    apply Subtype.ext
    funext x
    change fill e (s.val ∘ e) (s.val a) x = s.val x
    by_cases ha : x = a
    · subst x
      exact fill_start e a b covers _ _
    · by_cases hb : x = b
      · subst x
        rw [fill_end e a b covers]
        exact (s.property.1 a).symm.trans (congrArg s.val firstPair)
      · obtain ⟨y, rfl⟩ := (covers x).mpr ⟨ha, hb⟩
        exact fill_embed e _ _ _
  right_inv st := by
    have first : (⟨fill e st.1.val st.2.val ∘ e,
        (eraseRow e a b oldPair newPair commute head tail
          ⟨fill e st.1.val st.2.val, compatible_fill e a b covers oldPair newPair commute
            firstPair secondPair head tail st.1 st.2⟩).property⟩ :
        EqualityColouring newPair (head :: tail) q) = st.1 :=
      Subtype.ext (funext (fill_embed e _ _))
    apply Sigma.ext first
    apply (Subtype.heq_iff_coe_eq (fun _ => by
      change (∀ x ∈ head, fill e st.1.val st.2.val (e x) = _) ↔
        (∀ x ∈ head, st.1.val x = _)
      simp only [fill_embed])).mpr
    exact fill_start e a b covers _ _

private theorem headColour_card (s : EqualityColouring newPair (head :: tail) q) :
    Fintype.card (HeadColour head s.val) = if head = [] then q else 1 := by
  classical
  rcases head with _ | ⟨x, xs⟩
  · have e : HeadColour [] s.val ≃ Fin q :=
      ⟨Subtype.val, fun t => ⟨t, fun _ h => (List.not_mem_nil h).elim⟩, fun _ => rfl, fun _ => rfl⟩
    simpa using Fintype.card_congr e
  · let _ : Unique (HeadColour (x :: xs) s.val) := {
      default := ⟨s.val x, fun y hy => s.property.2 _ List.mem_cons_self y hy x List.mem_cons_self⟩
      uniq := fun t => Subtype.ext ((t.property x List.mem_cons_self).symm) }
    simp

variable [Fintype α] [Fintype β]

include covers commute firstPair secondPair in
/-- Erasing a paired pair of darts in one equality row changes the compatible
finite sum by a factor of the domain size only when that row disappears. -/
theorem equality_sum_erase (weight : (β → Fin q) → Qbar) :
    (∑ s : EqualityColouring oldPair ((a :: b :: head.map e) :: tail.map (List.map e)) q,
      weight (s.val ∘ e)) =
    (if head = [] then (q : Qbar) else 1) *
      ∑ s : EqualityColouring newPair (head :: tail) q, weight s.val := by
  classical
  let arrow := erasureEquiv e a b covers oldPair newPair commute firstPair secondPair head tail (q := q)
  let value (t : Σ s : EqualityColouring newPair (head :: tail) q, HeadColour head s.val) :=
    weight t.1.val
  calc
    _ = ∑ t, value t := Equiv.sum_comp arrow value
    _ = ∑ s : EqualityColouring newPair (head :: tail) q, ∑ _ : HeadColour head s.val, weight s.val :=
      Fintype.sum_sigma value
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.sum_const, Finset.card_univ, headColour_card]
      split_ifs <;> simp [nsmul_eq_mul]

end Erase

end Undec.SingleConstraint
