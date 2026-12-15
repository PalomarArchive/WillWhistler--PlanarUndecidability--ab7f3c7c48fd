module

public import Undec.SingleConstraint.NoncrossingPartitions
public import Undec.SingleConstraint.ThreeValues

/-! Drawing all noncrossing equality partitions by removing interval blocks. -/

@[expose] public section

namespace Undec.SingleConstraint

open Undec.Core.Holant.Diagram
open Undec.Core.Holant.Diagram.OrderedGadget
open scoped Classical

variable {α : Type} {q : ℕ}

private def ColourConsistent (pairs : List (α × Fin q)) : Prop :=
  ∀ a ∈ pairs, ∀ b ∈ pairs, a.1 = b.1 → a.2 = b.2

private theorem colourConsistent_iff (labels : List α) (x : Fin labels.length → Fin q) :
    ColourConsistent (labels.zip (List.ofFn x)) ↔
      ∀ i j, labels.get i = labels.get j → x i = x j := by
  have zip : labels.zip (List.ofFn x) = List.ofFn (fun i => (labels.get i, x i)) := by
    apply List.ext_getElem (by simp)
    intro i h₁ h₂
    simp
  rw [zip]
  constructor
  · intro h i j
    exact h _ (List.mem_ofFn.mpr ⟨i, rfl⟩) _ (List.mem_ofFn.mpr ⟨j, rfl⟩)
  · intro h a ha b hb
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hb
    exact h i j

private theorem colourConsistent_perm {u v : List (α × Fin q)} (p : u.Perm v) :
    ColourConsistent u ↔ ColourConsistent v :=
  ⟨fun h a ha b hb => h a (p.mem_iff.mpr ha) b (p.mem_iff.mpr hb),
    fun h a ha b hb => h a (p.mem_iff.mp ha) b (p.mem_iff.mp hb)⟩

private theorem consistent_zip_append {a b : List α} (disjoint : a.Disjoint b)
    (u v : List (Fin q)) :
    ColourConsistent (a.zip u ++ b.zip v) ↔
      ColourConsistent (a.zip u) ∧ ColourConsistent (b.zip v) := by
  constructor
  · intro h
    exact ⟨fun s hs t ht => h s (List.mem_append_left _ hs) t (List.mem_append_left _ ht),
      fun s hs t ht => h s (List.mem_append_right _ hs) t (List.mem_append_right _ ht)⟩
  · rintro ⟨h₁, h₂⟩ s hs t ht colour
    rcases List.mem_append.mp hs with hs | hs <;> rcases List.mem_append.mp ht with ht | ht
    · exact h₁ s hs t ht colour
    · exact (disjoint (List.of_mem_zip hs).1 (colour.symm ▸ (List.of_mem_zip ht).1)).elim
    · exact (disjoint (List.of_mem_zip ht).1 (colour ▸ (List.of_mem_zip hs).1)).elim
    · exact h₂ s hs t ht colour

private def Drawable (q : ℕ) (labels : List α) : Prop :=
  ∃ G : OrderedGadget Qbar q labels.length,
    G.IsComponentwiseOuterPlane ∧
    (∀ S ∈ vertexContents G, S = equality Qbar q S.arity) ∧
    ∀ x, G.evaluate x = if ColourConsistent (labels.zip (List.ofFn x)) then 1 else 0

set_option backward.isDefEq.respectTransparency false in
private theorem drawable_replicate (q : ℕ) (a : α) (b : ℕ) :
    Drawable q (List.replicate b a) := by
  let sig := equality Qbar q b
  let len : b = (List.replicate b a).length := List.length_replicate.symm
  refine ⟨(vertexCorolla sig).castPortCount len, castPortCount_isComponentwiseOuterPlane _ _ (vertexCorolla_planar _),
    ?_, ?_⟩
  · intro S h
    rw [vertexContents_cast, vertexContents_corolla] at h
    obtain rfl := List.mem_singleton.mp h
    rfl
  intro x
  rw [evaluate_castPortCount, evaluate_vertexCorolla]
  have equivalent : (∀ i j : Fin b, x (i.rev.cast len) = x (j.rev.cast len)) ↔
      ColourConsistent ((List.replicate b a).zip (List.ofFn x)) := by
    rw [colourConsistent_iff]
    simp only [List.get_eq_getElem, List.getElem_replicate, true_implies]
    constructor
    · intro h i j
      have term := h (i.cast len.symm).rev (j.cast len.symm).rev
      simpa only [Fin.rev_rev, Fin.cast_cast, Fin.cast_refl, id_eq] using term
    · intro h i j
      exact h _ _
  change (if ∀ i j : Fin b, x (i.rev.cast len) = x (j.rev.cast len) then 1 else 0) = _
  exact ite_congr (propext equivalent) (fun _ => rfl) (fun _ => rfl)

private theorem drawable_append {a b : List α} (disjoint : a.Disjoint b)
    (first : Drawable q a) (second : Drawable q b) : Drawable q (a ++ b) := by
  obtain ⟨A, hA, eqA, valueA⟩ := first
  obtain ⟨B, hB, eqB, valueB⟩ := second
  let len : a.length + b.length = (a ++ b).length := List.length_append.symm
  refine ⟨(A.juxtapose B).castPortCount len, castPortCount_isComponentwiseOuterPlane _ _
    (juxtapose_isComponentwiseOuterPlane _ _ hA hB), ?_, ?_⟩
  · intro S h
    rw [vertexContents_cast, vertexContents_juxtapose] at h
    exact (List.mem_append.mp h).elim (eqA S) (eqB S)
  intro x
  let u := (x ∘ Fin.cast len) ∘ Fin.castAdd b.length
  let v := (x ∘ Fin.cast len) ∘ Fin.natAdd a.length
  have parts : List.ofFn x = List.ofFn u ++ List.ofFn v := ofFn_split_at len.symm x
  rw [evaluate_castPortCount, evaluate_juxtapose, valueA, valueB]
  change (if ColourConsistent (a.zip (List.ofFn u)) then 1 else 0) *
    (if ColourConsistent (b.zip (List.ofFn v)) then 1 else 0) = _
  rw [parts, List.zip_append (by simp), consistent_zip_append disjoint]
  by_cases h₁ : ColourConsistent (a.zip (List.ofFn u)) <;>
    by_cases h₂ : ColourConsistent (b.zip (List.ofFn v)) <;>
    simp only [h₁, h₂, ite_true, ite_false, and_self, and_false, false_and,
      one_mul, zero_mul, mul_zero]

private theorem ofFn_rotateAssignment {w : ℕ} (steps : ℕ) (x : Fin w → Fin q) :
    List.ofFn (rotateAssignmentN steps x) = (List.ofFn x).rotate steps := by
  by_cases empty : w = 0
  · subst w
    simp
  · let _ : NeZero w := ⟨empty⟩
    apply List.ext_getElem (by simp)
    intro i h₁ h₂
    rw [List.getElem_ofFn, List.getElem_rotate, List.getElem_ofFn, rotateAssignmentN_apply]
    apply congrArg x
    apply Fin.ext
    simp [Fin.val_add, Nat.add_mod_mod]

private theorem drawable_swap {a b : List α} (original : Drawable q (a ++ b)) :
    Drawable q (b ++ a) := by
  obtain ⟨G, plane, eq, value⟩ := original
  let count : (a ++ b).length = (b ++ a).length := by simp [Nat.add_comm]
  let H := (G.castPortCount count).rotateExternalN b.length
  refine ⟨H, rotateExternalN_isComponentwiseOuterPlane _ _
    (castPortCount_isComponentwiseOuterPlane _ _ plane), ?_, ?_⟩
  · intro S h
    simp only [H, vertexContents_rotate, vertexContents_cast] at h
    exact eq S h
  intro x
  let len : (b ++ a).length = b.length + a.length := List.length_append
  let u := (x ∘ Fin.cast len.symm) ∘ Fin.castAdd a.length
  let v := (x ∘ Fin.cast len.symm) ∘ Fin.natAdd b.length
  have parts : List.ofFn x = List.ofFn u ++ List.ofFn v := ofFn_split_at List.length_append x
  have rotated : List.ofFn (rotateAssignmentN b.length x ∘ Fin.cast count) =
      List.ofFn v ++ List.ofFn u := by
    change List.ofFn (fun i => rotateAssignmentN b.length x (Fin.cast count i)) = _
    rw [← List.ofFn_congr count.symm (rotateAssignmentN b.length x), ofFn_rotateAssignment, parts]
    simpa only [List.length_ofFn] using List.rotate_append_length_eq (List.ofFn u) (List.ofFn v)
  change ((G.castPortCount count).rotateExternalN b.length).evaluate x = _
  rw [evaluate_rotateExternalN, evaluate_castPortCount, value, rotated, parts]
  rw [List.zip_append (by simp), List.zip_append (by simp)]
  exact ite_congr (propext (colourConsistent_perm List.perm_append_comm)) (fun _ => rfl) (fun _ => rfl)

private theorem drawable_of_length [DecidableEq α] (length : ℕ) :
    ∀ labels : List α, labels.length = length → NoncrossingLabels labels → Drawable q labels := by
  induction length using Nat.strong_induction_on with
  | h length smaller => ?_
  intro labels len plane
  by_cases empty : labels = []
  · subst labels
    refine ⟨OrderedGadget.empty Qbar q, empty_isComponentwiseOuterPlane Qbar q, ?_, ?_⟩
    · simp
    · intro x
      simp [ColourConsistent]
  obtain ⟨a, p, s, b, positive, eq, fresh⟩ := plane.exists_interval_block labels empty
  have sub : List.Sublist (p ++ s) labels := by
    rw [eq, List.append_assoc]
    exact (List.sublist_append_right (List.replicate b a) s).append_left p
  have shorter : (p ++ s).length < length := by
    have count := congrArg List.length eq
    simp only [List.length_append, List.length_replicate] at count ⊢
    omega
  have outside := smaller (p ++ s).length shorter (p ++ s) rfl (plane.sublist sub)
  have disjoint : (s ++ p).Disjoint (List.replicate b a) := by
    intro x h₁ h₂
    rw [(List.mem_replicate.mp h₂).2] at h₁
    exact fresh (List.mem_append.mpr (Or.comm.mp (List.mem_append.mp h₁)))
  have joined := drawable_append disjoint (drawable_swap outside) (drawable_replicate q a b)
  have rotated : Drawable q (s ++ (p ++ List.replicate b a)) := by
    simpa only [List.append_assoc] using joined
  simpa only [eq, List.append_assoc] using drawable_swap rotated

set_option backward.isDefEq.respectTransparency false in
/-- Every noncrossing partition of an operator boundary has a plane
equality drawing with exactly its indicator tensor. -/
theorem noncrossing_partition_mem_wiringSpan [DecidableEq α] {w : ℕ} (blocks : Fin (w + w) → α)
    (plane : NoncrossingLabels (List.ofFn blocks)) :
    (fun row column => if ∀ i j, blocks i = blocks j →
      operatorAssignment w row column i = operatorAssignment w row column j then 1 else 0) ∈ wiringSpan q w := by
  let words := List.ofFn blocks
  let count : words.length = w + w := List.length_ofFn
  obtain ⟨G, hg, eq, value⟩ := drawable_of_length (q := q) words.length words rfl plane
  let W := G.castPortCount count
  have allowed : EqualityWiring q (w := w) W := by
    apply EqualityWiring.of_plane W (castPortCount_isComponentwiseOuterPlane _ _ hg)
    intro v
    let sig := (⟨W.shape.arity v, W.signature v⟩ : Signature Qbar q)
    have inside : sig ∈ vertexContents W := List.mem_ofFn.mpr ⟨v, rfl⟩
    change sig ∈ vertexContents (G.castPortCount count) at inside
    rw [vertexContents_cast] at inside
    let correct (S : Signature Qbar q) : Prop := S.table = (equality Qbar q S.arity).table
    exact (congrArg correct (eq sig inside)).mpr rfl
  apply Submodule.subset_span
  refine ⟨W, allowed, ?_⟩
  ext row column
  rw [operatorMatrix_apply, evaluate_castPortCount, value, colourConsistent_iff]
  congr 1
  apply propext
  have h (i : Fin words.length) : words.get i = blocks (i.cast count) := List.get_ofFn _ _
  simp only [h, Function.comp_apply]
  constructor
  · intro eq i j same
    exact eq (i.cast count.symm) (j.cast count.symm) same
  · intro eq i j
    exact eq (i.cast count) (j.cast count)

end Undec.SingleConstraint
