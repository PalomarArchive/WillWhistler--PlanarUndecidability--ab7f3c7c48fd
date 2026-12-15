module

public import Undec.SingleConstraint.CompressEqualities
public import Undec.Network.PhysicalCaps
public import Undec.Core.Holant.Source.MapReverseRotationPlane

/-! Inserting binary equality vertices on the edges of an ordered map. -/

@[expose] public section

namespace Undec.SingleConstraint

open Undec.Core.Holant.Source
open Undec.Network
open scoped Classical BigOperators

variable {q : ℕ}

namespace ConstraintRows

/-- Globally reversing the orientation preserves componentwise planarity. -/
theorem reverseRotation_isPlanar (map : MapCode) (plane : map.IsPlanar) :
    (map.reverseRotation plane.1).IsPlanar := by
  classical
  let rev := map.reverseRotation plane.1
  have components : rev.componentCount = map.componentCount := by
    have same :
        @Finset.filter (Fin map.dartCount) rev.IsComponentMinimum (MapCode.instDecidableIsComponentMinimum rev)
          Finset.univ =
        @Finset.filter (Fin map.dartCount) map.IsComponentMinimum (MapCode.instDecidableIsComponentMinimum map)
          Finset.univ := by
      apply @Finset.filter_congr (Fin map.dartCount) rev.IsComponentMinimum map.IsComponentMinimum
        (MapCode.instDecidableIsComponentMinimum rev) (MapCode.instDecidableIsComponentMinimum map)
      intro dart _
      change (∀ t ∈ (map.reverseRotation plane.1).reachableFrom dart, dart.val ≤ t.val) ↔
        ∀ t ∈ map.reachableFrom dart, dart.val ≤ t.val
      exact ⟨fun h t ht => h t ((map.reverseRotation_reachableFrom_iff plane.1 dart t).mpr ht),
        fun h t ht => h t ((map.reverseRotation_reachableFrom_iff plane.1 dart t).mp ht)⟩
    exact congrArg Finset.card same
  refine ⟨map.reverseRotation_wellFormed plane.1, ?_⟩
  rw [map.reverseRotation_eulerCharacteristic plane.1, components]
  exact plane.2

private abbrev Wire (map : MapCode) := {dart : Fin map.dartCount // dart < map.pairing dart}

private def wireRow (map : MapCode) (d : Wire map) : List (Fin map.dartCount) :=
  [d.val, map.pairing d.val]

/-- The two incident darts of each edge, with the smaller dart first. -/
@[no_expose] noncomputable def wireRows (map : MapCode) : List (List (Fin map.dartCount)) :=
  Finset.univ.toList.map (wireRow map)

theorem wireRows_member (map : MapCode) {row : List (Fin map.dartCount)} (mem : row ∈ wireRows map) :
    ∃ d, row = [d, map.pairing d] := by
  obtain ⟨d, _, rfl⟩ := List.mem_map.mp mem
  exact ⟨d.val, rfl⟩

private theorem wireRows_disjoint (map : MapCode) (well : map.WellFormed) {d e : Wire map} (apart : d ≠ e) :
    List.Disjoint (wireRow map d) (wireRow map e) := by
  intro x hx hy
  have noEq : d.val ≠ e.val := fun h => apart (Subtype.ext h)
  simp only [wireRow, List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | hx <;> rcases hy with hy | hy
  · exact noEq hy
  · have impossible := hy ▸ d.property
    rw [well.2.1 e.val] at impossible
    exact (not_lt_of_ge e.property.le) impossible
  · have impossible := hx.symm.trans hy ▸ e.property
    rw [well.2.1 d.val] at impossible
    exact (not_lt_of_ge d.property.le) impossible
  · exact noEq (well.2.1.injective (hx.symm.trans hy))

theorem wireRows_contains (map : MapCode) (well : map.WellFormed) (d : Fin map.dartCount) :
    ∃ row ∈ wireRows map, d ∈ row ∧ map.pairing d ∈ row := by
  by_cases front : d < map.pairing d
  · refine ⟨wireRow map ⟨d, front⟩, List.mem_map_of_mem ?_, by simp [wireRow]⟩
    simp
  · have back : map.pairing d < map.pairing (map.pairing d) := by
      rw [well.2.1 d]
      exact lt_of_le_of_ne (le_of_not_gt front) (well.2.2 d)
    refine ⟨wireRow map ⟨map.pairing d, back⟩, List.mem_map_of_mem ?_, ?_⟩
    · simp
    · simp [wireRow, well.2.1 d]

theorem wireRows_valid (map : MapCode) (well : map.WellFormed) :
    VertexRows map.pairing (wireRows map) := by
  refine ⟨?_, fun d => ?_, ?_⟩
  · rw [List.nodup_flatten]
    constructor
    · rintro row hr
      obtain ⟨d, _, rfl⟩ := List.mem_map.mp hr
      simp [wireRow, (well.2.2 d.val).symm]
    · rw [wireRows, List.pairwise_map]
      have hnodup : (Finset.univ : Finset (Wire map)).toList.Nodup := Finset.nodup_toList _
      exact hnodup.imp (fun neq => wireRows_disjoint map well neq)
  · obtain ⟨row, mem, hd, _⟩ := wireRows_contains map well d
    exact List.mem_flatten.mpr ⟨row, mem, hd⟩
  · intro row hrow x hx
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp hrow
    simp only [wireRow, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · simp [wireRow, List.formPerm_cons_cons, Equiv.swap_apply_left]
    · simp [wireRow, List.formPerm_cons_cons, Equiv.swap_apply_right]
      exact (well.2.1 d.val).symm

private noncomputable def subdivision (map : MapCode) (well : map.WellFormed) : FiniteContractionState where
  carrier := Fin map.dartCount ⊕ Fin map.dartCount
  finite := inferInstance
  decEq := inferInstance
  system := Caps.NumberedPicture.subdividedSystem map well
  edgeCount := map.dartCount

private theorem subdivision_planar (map : MapCode) (plane : map.IsPlanar) :
    (subdivision map plane.1).numberedMap.IsPlanar := by
  apply FiniteContractionState.numberedMap_isPlanar
  · exact BipartiteDegreeTwo.crossPairing_involutive _
  · exact BipartiteDegreeTwo.crossPairing_fixedPointFree _
  · change Fintype.card (Fin map.dartCount ⊕ Fin map.dartCount) = 2 * map.dartCount
    exact (Fintype.card_sum.trans (congrArg₂ (· + ·) (Fintype.card_fin _) (Fintype.card_fin _))).trans
      (two_mul _).symm
  · exact Caps.NumberedPicture.subdivided_euler map plane

set_option backward.isDefEq.respectTransparency false in
private noncomputable def insertedRows (map : MapCode) (plane : map.IsPlanar)
    (left right : List (List (Fin map.dartCount)))
    (rows : VertexRows map.rotation (right ++ left)) : RawConstraintRows := by
  let state := subdivision map plane.1
  let e := state.numbering
  let ein : Fin map.dartCount → Fin state.numberedMap.dartCount := e ∘ Sum.inl
  let eout : Fin map.dartCount → Fin state.numberedMap.dartCount := e ∘ Sum.inr
  let left' := left.map (List.map ein)
  let right' := right.map (List.map ein) ++ (wireRows map).map (List.map eout)
  have geometry := rows.sum (wireRows_valid map plane.1)
  change @VertexRows (Fin map.dartCount ⊕ Fin map.dartCount) (fun a b => instDecidableEqSum a b)
    state.system.left _ at geometry
  have h := @VertexRows.map_equiv _ (fun a b => instDecidableEqSum a b) _
    (instDecidableEqFin _) e _ _ _ geometry (fun d => (state.numberedMap_rotation d).symm)
  have hshape : VertexRows state.numberedMap.rotation
      ((right.map (List.map ein) ++ left') ++ (wireRows map).map (List.map eout)) := by
    have rowmap (f : Fin map.dartCount → state.carrier)
        (l : List (List (Fin map.dartCount))) :
        (l.map (List.map f)).map (List.map e) = l.map (List.map (e ∘ f)) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro row _
      exact List.map_map
    have equality :
        (((right ++ left).map (List.map (Sum.inl : Fin map.dartCount → state.carrier))) ++
          (wireRows map).map (List.map (Sum.inr : Fin map.dartCount → state.carrier))).map (List.map e) =
          (right.map (List.map ein) ++ left') ++ (wireRows map).map (List.map eout) := by
      rw [List.map_append, rowmap, rowmap, List.map_append]
    exact equality ▸ h
  refine ⟨state.numberedMap, subdivision_planar map plane, left', right', ?_, ?_⟩
  · apply hshape.perm
    rw [List.append_assoc, List.append_assoc]
    exact List.perm_append_comm.append_left _
  · intro d hd hpair
    have fl : left'.flatten = left.flatten.map ein := List.map_flatten.symm
    rw [fl] at hd hpair
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hd
    obtain ⟨y, _, hy⟩ := List.mem_map.mp hpair
    have eq : e (Sum.inl y) = e (Sum.inr x) := hy.trans (state.numberedMap_pairing (.inl x))
    cases e.injective eq

private theorem subdivision_colours (map : MapCode) (plane : map.IsPlanar)
    (left right : List (List (Fin map.dartCount))) (rows : VertexRows map.rotation (right ++ left))
    (weight : List (List (Fin q)) → Qbar) :
    (insertedRows map plane left right rows).value weight =
      ∑ s : EqualityColouring map.pairing right q, weight (left.map (List.map s.val)) := by
  classical
  let new := insertedRows map plane left right rows
  let state := subdivision map plane.1
  let e := state.numbering
  let ein : Fin map.dartCount → Fin state.numberedMap.dartCount := e ∘ Sum.inl
  let eout : Fin map.dartCount → Fin state.numberedMap.dartCount := e ∘ Sum.inr
  let right' := right.map (List.map ein) ++ (wireRows map).map (List.map eout)
  have mate (d : Fin map.dartCount) : new.map.pairing (ein d) = eout d :=
    state.numberedMap_pairing (.inl d)
  have unpack (s : EqualityColouring new.map.pairing new.right q) (d : Fin map.dartCount) :
      s.val (ein d) = s.val (eout d) := by rw [← mate]; exact (s.property.1 _).symm
  let fold := Sum.elim (id : Fin map.dartCount → Fin map.dartCount) id ∘ e.symm
  have fold_in (d : Fin map.dartCount) : fold (ein d) = d :=
    congrArg (Sum.elim id id) (e.symm_apply_apply (Sum.inl d))
  have fold_out (d : Fin map.dartCount) : fold (eout d) = d :=
    congrArg (Sum.elim id id) (e.symm_apply_apply (Sum.inr d))
  have fold_pair (x : Fin new.map.dartCount) : fold (new.map.pairing x) = fold x := by
    obtain ⟨d, rfl⟩ := e.surjective x
    rcases d with d | d
    · change fold (new.map.pairing (ein d)) = fold (ein d)
      rw [mate, fold_in, fold_out]
    · change fold (new.map.pairing (eout d)) = fold (eout d)
      have perm : new.map.pairing (eout d) = ein d := state.numberedMap_pairing (.inr d)
      rw [perm, fold_in, fold_out]
  have extendRows (s : EqualityColouring map.pairing right q) {r : List (Fin new.map.dartCount)}
      (hr : r ∈ new.right) : Monochromatic r (s.val ∘ fold) := by
    change r ∈ right' at hr
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨row, mem, rfl⟩ := List.mem_map.mp hr
      apply (monochromatic_map ein row _).mpr
      intro x hx y hy
      change s.val (fold (ein x)) = s.val (fold (ein y))
      rw [fold_in, fold_in]
      exact s.property.2 row mem x hx y hy
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hr
      obtain ⟨dart, _, rfl⟩ := List.mem_map.mp hw
      apply (monochromatic_map eout _ _).mpr
      intro x hx y hy
      change s.val (fold (eout x)) = s.val (fold (eout y))
      rw [fold_out, fold_out]
      simp only [wireRow, List.mem_cons, List.not_mem_nil, or_false] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [s.property.1]
  let collapse : EqualityColouring new.map.pairing new.right q ≃
      EqualityColouring map.pairing right q := {
    toFun := fun s => ⟨s.val ∘ ein, fun d => by
      obtain ⟨row, hr, h₁, h₂⟩ := wireRows_contains map plane.1 d
      have mem : row.map eout ∈ new.right :=
        List.mem_append_right _ (List.mem_map_of_mem hr)
      have eq := s.property.2 _ mem (eout (map.pairing d)) (List.mem_map_of_mem h₂)
        (eout d) (List.mem_map_of_mem h₁)
      change s.val (ein (map.pairing d)) = s.val (ein d)
      rwa [unpack, unpack], fun row hr => (monochromatic_map ein row s.val).mp
        (s.property.2 _ (List.mem_append_left _ (List.mem_map_of_mem hr)))⟩
    invFun := fun s => ⟨s.val ∘ fold, fun d => congrArg s.val (fold_pair d), fun _ => extendRows s⟩
    left_inv := fun s => by
      apply Subtype.ext
      funext d
      obtain ⟨x, rfl⟩ := e.surjective d
      rcases x with d | d
      · exact congrArg (s.val ∘ ein) (fold_in d)
      · exact (congrArg (s.val ∘ ein) (fold_out d)).trans (unpack s d)
    right_inv := fun s => by
      apply Subtype.ext
      funext d
      exact congrArg s.val (fold_in d) }
  unfold RawConstraintRows.value
  calc
    _ = ∑ s : EqualityColouring new.map.pairing new.right q,
        weight (left.map (List.map (collapse s).val)) := by
      apply Finset.sum_congr rfl
      intro s _
      exact congrArg weight (RawConstraintRows.colourRows_map s.val ein left)
    _ = _ := Equiv.sum_comp collapse (fun s => weight (left.map (List.map s.val)))

/-- Subdivision transfers any state weight on the ordered marked rows. -/
theorem of_planar_marked_rows (q : ℕ) (map : MapCode) (plane : map.IsPlanar)
    (left right : List (List (Fin map.dartCount))) (rows : VertexRows map.rotation (right ++ left)) :
    ∃ new : RawConstraintRows, new.left.map List.length = left.map List.length ∧
      ∀ weight : List (List (Fin q)) → Qbar,
        new.value weight =
          ∑ s : EqualityColouring map.pairing right q, weight (left.map (List.map s.val)) := by
  refine ⟨insertedRows map plane left right rows, ?_, subdivision_colours map plane left right rows⟩
  let numbering := (subdivision map plane.1).numbering
  change (left.map (List.map (numbering ∘ Sum.inl))).map List.length = left.map List.length
  simp only [List.map_map, Function.comp_def, List.length_map]

/-- The same plane subdivision works for every table of the chosen arity. -/
theorem of_planar_rows_uniform (q : ℕ) {n : ℕ} (map : MapCode) (plane : map.IsPlanar)
    (left right : List (List (Fin map.dartCount))) (rows : VertexRows map.rotation (right ++ left))
    (arity : ∀ row ∈ left, row.length = n) :
    ∃ new : ConstraintRows n, new.left.length = left.length ∧
      ∀ table : (Fin n → Fin q) → Qbar,
        new.value ⟨n, table⟩ =
          ∑ s : EqualityColouring map.pairing right q, constraintWeight ⟨n, table⟩ left s.val := by
  obtain ⟨R, lens, reads⟩ := of_planar_marked_rows q map plane left right rows
  let P : ConstraintRows n := ⟨R, fun row mem => by
    obtain ⟨old, hmem, hlen⟩ := List.mem_map.mp (lens ▸ List.mem_map_of_mem mem)
    exact hlen.symm.trans (arity old hmem)⟩
  refine ⟨P, ?_, fun table => ?_⟩
  · change R.left.length = left.length
    simpa only [List.length_map] using congrArg List.length lens
  · let F : Signature Qbar q := ⟨n, table⟩
    change P.value F = _
    rw [value_eq_raw]
    simpa only [constraintWeight_map, Function.id_comp] using
      reads (fun colours => constraintWeight F colours id)

/-- Subdividing all edges of a plane diagram by binary equalities gives a
constraint row diagram with the same colour sum. -/
theorem of_planar_rows (map : MapCode) (plane : map.IsPlanar) (F : Signature Qbar q)
    (left right : List (List (Fin map.dartCount))) (rows : VertexRows map.rotation (right ++ left))
    (arity : ∀ row ∈ left, row.length = F.arity) :
    ∃ new : ConstraintRows F.arity, new.left.length = left.length ∧
      new.value F = ∑ s : EqualityColouring map.pairing right q, constraintWeight F left s.val := by
  obtain ⟨new, length, eq⟩ := of_planar_rows_uniform q map plane left right rows arity
  exact ⟨new, length, eq F.table⟩

end ConstraintRows

end Undec.SingleConstraint
