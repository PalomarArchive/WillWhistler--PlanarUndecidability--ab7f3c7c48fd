module

public import Undec.SingleConstraint.DeleteMapLoop
public import Undec.SingleConstraint.EqualityErasure
public import Undec.Network.Pictures

/-! Collapsing edges internal to the equality side of a network. -/

@[expose] public section

namespace Undec.SingleConstraint

open Undec.Core.Holant.Source
open Undec.Network
open scoped Classical BigOperators

variable {q : ℕ}

/-- A planar rotation map with ordered marked rows and equality rows.
Each edge has at least one equality endpoint. Marked rows can be constraint
vertices or the distinguished boundary row. -/
structure RawConstraintRows where
  map : MapCode
  planar : map.IsPlanar
  left : List (List (Fin map.dartCount))
  right : List (List (Fin map.dartCount))
  vertexRows : VertexRows map.rotation (right ++ left)
  no_constraint_edge : ∀ dart ∈ left.flatten, map.pairing dart ∉ left.flatten

/-- A planar rotation map whose marked rows all have the constraint arity. -/
structure ConstraintRows (arity : ℕ) extends RawConstraintRows where
  arity_eq : ∀ row ∈ left, row.length = arity

namespace ConstraintRows

/-- The tensor entry at the ordered darts of one constraint row. -/
noncomputable def rowWeight {α : Type} (F : Signature Qbar q) (s : α → Fin q)
    (row : List α) : Qbar :=
  if h : row.length = F.arity then F.table (fun i => s (row.get (i.cast h.symm))) else 0

/-- The product of the entries at the constraint rows. -/
noncomputable def constraintWeight {α : Type} (F : Signature Qbar q)
    (rows : List (List α)) (s : α → Fin q) : Qbar :=
  (rows.map (rowWeight F s)).prod

private theorem rowWeight_map {α β : Type} (F : Signature Qbar q) (s : α → Fin q)
    (e : β → α) (row : List β) : rowWeight F s (row.map e) = rowWeight F (s ∘ e) row := by
  have hlen : (row.map e).length = row.length := List.length_map e
  unfold rowWeight
  split_ifs with h
  · congr 1
    funext i
    simp [Function.comp_apply]
  · have := hlen.symm.trans h
    contradiction
  · rename_i h'
    exact (h (hlen.trans h')).elim
  · rfl

/-- Relabelling the darts is equivalent to pulling back their colours. -/
theorem constraintWeight_map {α β : Type} (F : Signature Qbar q) (s : α → Fin q)
    (e : β → α) (rows : List (List β)) :
    constraintWeight F (rows.map (List.map e)) s = constraintWeight F rows (s ∘ e) := by
  rw [constraintWeight, constraintWeight, List.map_map]
  congr 1
  exact List.map_congr_left (fun row _ => rowWeight_map F s e row)

/-- The finite contraction of the rows, summing over colourings respecting the
paired darts and the equality vertices. -/
noncomputable def value (F : Signature Qbar q) (P : ConstraintRows F.arity) : Qbar :=
  ∑ s : EqualityColouring P.map.pairing P.right q, constraintWeight F P.left s.val

end ConstraintRows

namespace RawConstraintRows

/-- A colour sum with an arbitrary weight on the ordered lists of colours at
marked rows. The weights can pin one row to a prescribed boundary state. -/
noncomputable def value (P : RawConstraintRows) (weight : List (List (Fin q)) → Qbar) : Qbar :=
  ∑ s : EqualityColouring P.map.pairing P.right q, weight (P.left.map (List.map s.val))

/-- Relabelling the ordered rows pulls back the colour assignment. -/
theorem colourRows_map {α β : Type} (s : α → Fin q) (e : β → α) (rows : List (List β)) :
    (rows.map (List.map e)).map (List.map s) = rows.map (List.map (s ∘ e)) := by
  rw [List.map_map]
  exact List.map_congr_left (fun row _ => List.map_map)

private theorem rotation_sameCycle_stays_in_row
    {map : MapCode} {h : map.WellFormed} {rows : List (List (Fin map.dartCount))}
    (valid : VertexRows map.rotation rows) {row : List (Fin map.dartCount)}
    (hrow : row ∈ rows) {a b : Fin map.dartCount} (ha : a ∈ row)
    (hcycle : (map.rotationPermutation h).SameCycle a b) : b ∈ row := by
  obtain ⟨k, rfl⟩ := hcycle.exists_nat_pow_eq
  clear hcycle
  induction k with
  | zero => simpa
  | succ k hk =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      change map.rotation ((map.rotationPermutation h ^ k) a) ∈ row
      exact (valid.follows row hrow _ hk) ▸ List.formPerm_apply_mem_of_mem hk

private theorem eraseStep (q : ℕ) (P : RawConstraintRows)
    (dart : Fin P.map.dartCount) (joined : List (Fin P.map.dartCount))
    (rest : List (List (Fin P.map.dartCount)))
    (rewritten : ∀ weight : List (List (Fin q)) → Qbar, P.value weight =
      ∑ s : EqualityColouring P.map.pairing ((dart :: P.map.pairing dart :: joined) :: rest) q,
        weight (P.left.map (List.map s.val)))
    (smaller : MapCode) (plane : smaller.IsPlanar)
    (less : smaller.dartCount < P.map.dartCount)
    (e : Fin smaller.dartCount ↪ Fin P.map.dartCount)
    (range : ∀ x, x ∈ Set.range e ↔ x ≠ dart ∧ x ≠ P.map.pairing dart)
    (commute : ∀ x, e (smaller.pairing x) = P.map.pairing (e x))
    (rows : List (List (Fin smaller.dartCount))) (hr : VertexRows smaller.rotation rows)
    (project : rows.map (List.map e) = (joined :: rest) ++ P.left) :
    ∃ after : RawConstraintRows, after.map.dartCount < P.map.dartCount ∧
      after.left.map List.length = P.left.map List.length ∧
      ∃ scalar : Qbar, ∀ weight : List (List (Fin q)) → Qbar,
        P.value weight = scalar * after.value weight := by
  obtain ⟨right, left, rfl, hright, hleft⟩ := List.map_eq_append_iff.mp project
  rcases right with _ | ⟨head, tail⟩
  · simp at hright
  · obtain ⟨rfl, rfl⟩ := List.cons.inj (show head.map e :: tail.map (List.map e) = joined :: rest from hright)
    let after : RawConstraintRows := {
      map := smaller
      planar := plane
      left := left
      right := head :: tail
      vertexRows := hr
      no_constraint_edge := fun x hx hy => by
        have flat : left.flatten.map e = P.left.flatten := by rw [List.map_flatten, hleft]
        have hx' : e x ∈ P.left.flatten := flat ▸ List.mem_map_of_mem hx
        have hy' : e (smaller.pairing x) ∈ P.left.flatten := flat ▸ List.mem_map_of_mem hy
        exact P.no_constraint_edge (e x) hx' (commute x ▸ hy') }
    refine ⟨after, less, ?_, if head = [] then (q : Qbar) else 1, ?_⟩
    · simpa only [List.map_map, Function.comp_def, List.length_map] using
        congrArg (List.map List.length) hleft
    · intro weight
      rw [rewritten weight]
      simp only [← hleft, colourRows_map]
      exact equality_sum_erase e dart (P.map.pairing dart) range P.map.pairing
        smaller.pairing commute rfl (P.planar.1.2.1 dart) head tail
        (fun s => weight (left.map (List.map s)))

private theorem two_le_dartCount (P : RawConstraintRows)
    (dart : Fin P.map.dartCount) : 2 ≤ P.map.dartCount := by
  by_contra! small
  apply P.planar.1.2.2 dart
  apply Fin.ext
  have h₁ := dart.isLt
  have h₂ := (P.map.pairing dart).isLt
  omega

set_option backward.isDefEq.respectTransparency false in
/-- Removing an equality–equality edge is a geometric operation, with one
scalar correction for all tensors on the fixed domain. -/
theorem reduce_uniform (q : ℕ) (P : RawConstraintRows)
    (dart : Fin P.map.dartCount) (first : dart ∈ P.right.flatten)
    (second : P.map.pairing dart ∈ P.right.flatten) :
    ∃ after : RawConstraintRows, after.map.dartCount < P.map.dartCount ∧
      after.left.map List.length = P.left.map List.length ∧
      ∃ scalar : Qbar, ∀ weight : List (List (Fin q)) → Qbar,
        P.value weight = scalar * after.value weight := by
  classical
  let mate := P.map.pairing dart
  obtain ⟨row, hr, hd⟩ := List.mem_flatten.mp first
  let tail := P.right.erase row
  have reorder : P.right.Perm (row :: tail) := List.perm_cons_erase hr
  have valid : VertexRows P.map.rotation ((row :: tail) ++ P.left) :=
    P.vertexRows.perm (reorder.append_right _)
  obtain ⟨suffix, hsuffix⟩ := VertexRows.rotate_to_first hd
  by_cases together : mate ∈ row
  · have hm : mate ∈ suffix := by
      have hm := hsuffix.perm.mem_iff.mp together
      exact (List.mem_cons.mp hm).resolve_left (P.planar.1.2.2 _)
    obtain ⟨before, after, rfl⟩ := List.append_of_mem hm
    have rotate : VertexRows P.map.rotation
        ((dart :: before ++ mate :: after) :: (tail ++ P.left)) := valid.rotate_head hsuffix
    have sameCycle := sameCycle_of_mem_vertexRow (r := P.map.rotationPermutation P.planar.1)
      valid List.mem_cons_self hd together
    let smaller := P.map.deleteEdge P.planar.1 dart
    have plane := P.map.deleteLoop_isPlanar P.planar dart sameCycle
    have less : smaller.dartCount < P.map.dartCount := by
      rw [show smaller = P.map.deleteEdge P.planar.1 dart by rfl, MapCode.deleteEdge_dartCount]
      have lower := P.two_le_dartCount dart
      omega
    obtain ⟨rows, project, hrows⟩ := deleteLoop_vertexRows P.map P.planar.1 dart rotate
    have rearranged : row.Perm (dart :: mate :: (before ++ after)) := by
      apply hsuffix.perm.trans
      simpa only [List.cons_append, List.append_assoc] using
        (List.perm_middle (a := mate) (l₁ := before) (l₂ := after)).cons dart
    apply eraseStep q P dart (before ++ after) tail ?_ smaller plane less
      (P.map.deleteEdgeDart P.planar.1 dart) (P.map.mem_range_deleteEdgeDart P.planar.1 dart)
      (P.map.deleteEdge_pairing P.planar.1 dart) rows hrows project
    intro weight
    unfold value
    let f (s : Fin P.map.dartCount → Fin q) := weight (P.left.map (List.map s))
    change (∑ s : EqualityColouring P.map.pairing P.right q, f s.val) =
      ∑ s : EqualityColouring P.map.pairing ((dart :: mate :: (before ++ after)) :: tail) q, f s.val
    rw [equality_sum_perm _ f reorder, equality_sum_perm_head _ f rearranged]
  · have hm : mate ∈ tail.flatten :=
      (List.mem_append.mp (reorder.flatten.mem_iff.mp second)).resolve_left together
    obtain ⟨other, hother, hmate⟩ := List.mem_flatten.mp hm
    let rest := tail.erase other
    have reorder₂ : tail.Perm (other :: rest) := List.perm_cons_erase hother
    have valid₂ := valid.perm ((reorder₂.cons row).append_right P.left)
    obtain ⟨extra, hextra⟩ := VertexRows.rotate_to_first hmate
    have rotated : VertexRows P.map.rotation
        ((dart :: suffix) :: (mate :: extra) :: (rest ++ P.left)) :=
      (valid₂.rotate_head hsuffix).rotate_second hextra
    have separate : ¬(P.map.rotationPermutation P.planar.1).SameCycle dart mate := by
      intro same
      exact together (rotation_sameCycle_stays_in_row valid List.mem_cons_self hd same)
    let smaller := P.map.contractEdge P.planar.1 dart
    have plane := (P.map.contractEdge_isPlanar_iff P.planar.1 dart separate).mpr P.planar
    have less : smaller.dartCount < P.map.dartCount := by
      rw [show smaller = P.map.contractEdge P.planar.1 dart by rfl, MapCode.contractEdge_dartCount]
      have lower := P.two_le_dartCount dart
      omega
    obtain ⟨rows, project, hrows⟩ := contractEdge_vertexRows P.map P.planar.1 dart rotated
    apply eraseStep q P dart (suffix ++ extra) rest ?_ smaller plane less
      (P.map.contractEdgeDart P.planar.1 dart) (P.map.mem_range_contractEdgeDart P.planar.1 dart)
      (P.map.contractEdge_pairing P.planar.1 dart) rows hrows project
    intro weight
    unfold value
    let f (s : Fin P.map.dartCount → Fin q) := weight (P.left.map (List.map s))
    change (∑ s : EqualityColouring P.map.pairing P.right q, f s.val) =
      ∑ s : EqualityColouring P.map.pairing ((dart :: mate :: (suffix ++ extra)) :: rest) q, f s.val
    rw [equality_sum_perm _ f (reorder.trans (reorder₂.cons row)),
      equality_sum_perm_head _ f hsuffix.perm,
      equality_sum_perm _ f (List.Perm.swap other (dart :: suffix) rest),
      equality_sum_perm_head _ f hextra.perm,
      equality_sum_perm _ f (List.Perm.swap (dart :: suffix) (mate :: extra) rest),
      equality_sum_merge _ f (a := dart) (b := mate) rfl]

/-- A bipartite row diagram has no edge between two equality rows. -/
def IsBipartite (P : RawConstraintRows) : Prop :=
  ∀ dart ∈ P.right.flatten, P.map.pairing dart ∉ P.right.flatten

private theorem removeEmpty_flatten {α : Type} (rows : List (List α)) :
    (rows.filter (fun row => !row.isEmpty)).flatten = rows.flatten := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
      cases row <;> simp [ih]

private noncomputable def removeEmpty (P : RawConstraintRows) : RawConstraintRows where
  map := P.map
  planar := P.planar
  left := P.left
  right := P.right.filter (fun row => !row.isEmpty)
  vertexRows := by
    have flat : ((P.right.filter (fun row => !row.isEmpty)) ++ P.left).flatten = (P.right ++ P.left).flatten := by
      simp only [List.flatten_append, removeEmpty_flatten]
    refine ⟨flat ▸ P.vertexRows.nodup, fun a => flat ▸ P.vertexRows.covers a, ?_⟩
    intro row inside
    rcases List.mem_append.mp inside with hr | hl
    · exact P.vertexRows.follows row (List.mem_append_left _ (List.mem_filter.mp hr).1)
    · exact P.vertexRows.follows row (List.mem_append_right _ hl)
  no_constraint_edge := P.no_constraint_edge

/-- Equality-only edges and empty equality rows can be removed uniformly
before choosing the constraint table. -/
theorem exists_bipartite_uniform (q : ℕ) (P : RawConstraintRows) :
    ∃ normal : RawConstraintRows, normal.IsBipartite ∧
      (∀ row ∈ normal.right, row ≠ []) ∧ normal.left.map List.length = P.left.map List.length ∧
      ∃ scalar : Qbar, ∀ weight : List (List (Fin q)) → Qbar,
        P.value weight = scalar * normal.value weight := by
  by_cases work : P.IsBipartite
  · refine ⟨P.removeEmpty, ?_, ?_, rfl, 1, ?_⟩
    · change ∀ dart ∈ (P.right.filter (fun row => !row.isEmpty)).flatten,
        P.map.pairing dart ∉ (P.right.filter (fun row => !row.isEmpty)).flatten
      rw [removeEmpty_flatten]
      exact work
    · intro row hr empty
      subst row
      let h := (List.mem_filter.mp hr).2
      exact Bool.noConfusion (show false = true from h)
    · intro weight
      rw [one_mul]
      exact equality_sum_removeEmpty (pairing := P.map.pairing)
        (fun s => weight (P.left.map (List.map s))) P.right
  · unfold IsBipartite at work
    push Not at work
    obtain ⟨dart, hfirst, hsecond⟩ := work
    obtain ⟨after, less, len, scalar, eq⟩ := P.reduce_uniform q dart hfirst hsecond
    obtain ⟨normal, bipartite, hright, hleft, scalar', eq'⟩ := exists_bipartite_uniform q after
    refine ⟨normal, bipartite, hright, hleft.trans len, scalar * scalar', fun weight => ?_⟩
    rw [eq weight, eq' weight, mul_assoc]
termination_by P.map.dartCount

end RawConstraintRows

namespace ConstraintRows

/-- A bipartite row diagram has no edge between two equality rows. -/
abbrev IsBipartite {arity : ℕ} (P : ConstraintRows arity) : Prop :=
  P.toRawConstraintRows.IsBipartite

private def withLengths {arity : ℕ} (P : ConstraintRows arity) (R : RawConstraintRows)
    (lengths : R.left.map List.length = P.left.map List.length) : ConstraintRows arity where
  toRawConstraintRows := R
  arity_eq := fun row mem => by
    obtain ⟨old, hold, hlen⟩ := List.mem_map.mp (lengths ▸ List.mem_map_of_mem mem)
    exact hlen.symm.trans (P.arity_eq old hold)

/-- A single constraint table gives a weight on the ordered colour rows. -/
theorem value_eq_raw (F : Signature Qbar q) (P : ConstraintRows F.arity) :
    P.value F = P.toRawConstraintRows.value (fun colours => constraintWeight F colours id) := by
  unfold value RawConstraintRows.value
  apply Finset.sum_congr rfl
  intro s _
  exact (constraintWeight_map F id s.val P.left).symm

/-- Removing an equality–equality edge preserves the ordered constraint rows
and changes their evaluation only by a scalar. -/
theorem reduce_uniform {arity : ℕ} (q : ℕ) (P : ConstraintRows arity)
    (dart : Fin P.map.dartCount) (first : dart ∈ P.right.flatten)
    (second : P.map.pairing dart ∈ P.right.flatten) :
    ∃ after : ConstraintRows arity, after.map.dartCount < P.map.dartCount ∧
      after.left.length = P.left.length ∧
      ∃ scalar : Qbar, ∀ table : (Fin arity → Fin q) → Qbar,
        P.value ⟨arity, table⟩ = scalar * after.value ⟨arity, table⟩ := by
  obtain ⟨R, less, lens, scalar, h⟩ := P.toRawConstraintRows.reduce_uniform q dart first second
  refine ⟨P.withLengths R lens, less, ?_, scalar, fun table => ?_⟩
  · change R.left.length = P.left.length
    simpa only [List.length_map] using congrArg List.length lens
  · rw [value_eq_raw, value_eq_raw]
    exact h (fun colours => constraintWeight ⟨arity, table⟩ colours id)

/-- An equality–equality edge can be removed without increasing the number
of constraint vertices or changing the value except by a scalar. -/
theorem reduce (F : Signature Qbar q) (P : ConstraintRows F.arity)
    (dart : Fin P.map.dartCount) (first : dart ∈ P.right.flatten)
    (second : P.map.pairing dart ∈ P.right.flatten) :
    ∃ after : ConstraintRows F.arity, after.map.dartCount < P.map.dartCount ∧
      after.left.length = P.left.length ∧
      ∃ scalar : Qbar, P.value F = scalar * after.value F := by
  obtain ⟨after, less, copies, scalar, value⟩ := P.reduce_uniform q dart first second
  exact ⟨after, less, copies, scalar, value F.table⟩

/-- Equality-only edges and empty equality rows can be removed uniformly
before choosing the constraint table. -/
theorem exists_bipartite_uniform {arity : ℕ} (q : ℕ) (P : ConstraintRows arity) :
    ∃ normal : ConstraintRows arity, normal.IsBipartite ∧
      (∀ row ∈ normal.right, row ≠ []) ∧ normal.left.length = P.left.length ∧
      ∃ scalar : Qbar, ∀ table : (Fin arity → Fin q) → Qbar,
        P.value ⟨arity, table⟩ = scalar * normal.value ⟨arity, table⟩ := by
  obtain ⟨R, bipartite, noEmpty, lens, scalar, h⟩ := P.toRawConstraintRows.exists_bipartite_uniform q
  refine ⟨P.withLengths R lens, bipartite, noEmpty, ?_, scalar, fun table => ?_⟩
  · change R.left.length = P.left.length
    simpa only [List.length_map] using congrArg List.length lens
  · rw [value_eq_raw, value_eq_raw]
    exact h (fun colours => constraintWeight ⟨arity, table⟩ colours id)

/-- Repeated edge removal preserves nonvanishing and the number of constraints,
eventually producing a bipartite diagram with positive-arity equality rows. -/
theorem exists_bipartite (F : Signature Qbar q) (P : ConstraintRows F.arity) (nonzero : P.value F ≠ 0) :
    ∃ normal : ConstraintRows F.arity, normal.IsBipartite ∧
      (∀ row ∈ normal.right, row ≠ []) ∧ normal.left.length = P.left.length ∧ normal.value F ≠ 0 := by
  obtain ⟨normal, bipartite, hright, hleft, scalar, eq⟩ := P.exists_bipartite_uniform q
  refine ⟨normal, bipartite, hright, hleft, fun zero => nonzero ?_⟩
  exact (eq F.table).trans (zero ▸ mul_zero scalar)

end ConstraintRows

end Undec.SingleConstraint
