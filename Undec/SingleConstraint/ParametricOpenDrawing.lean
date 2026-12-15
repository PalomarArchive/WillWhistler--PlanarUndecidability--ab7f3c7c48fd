module

public import Undec.SingleConstraint.ThreeValues

/-! A fixed planar drawing with external legs gives a fixed open code. -/

@[expose] public section

namespace Undec.SingleConstraint

open Undec.Core.Holant.Diagram Undec.Core.Holant.Source Undec.Network
open scoped Classical BigOperators

set_option backward.isDefEq.respectTransparency false

variable {q n k w : ℕ}

private def middleOrder (b k a : ℕ) : Fin (k + (b + a)) ≃ Fin ((b + k) + a) :=
  (finSumFinEquiv.symm : Fin (k + (b + a)) ≃ Fin k ⊕ Fin (b + a)) |>.trans
    (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv.symm) |>.trans
    (Equiv.sumAssoc _ _ _).symm |>.trans (Equiv.sumCongr (Equiv.sumComm _ _) (Equiv.refl _)) |>.trans
    (Equiv.sumCongr finSumFinEquiv (Equiv.refl _)) |>.trans finSumFinEquiv

private theorem middleOrder_left {b k a : ℕ} (i : Fin k) :
    middleOrder b k a (i.castAdd (b + a)) = (i.natAdd b).castAdd a := by
  simp [middleOrder, Equiv.sumAssoc, Equiv.sumComm]

private theorem middleOrder_before {b k a : ℕ} (i : Fin b) :
    middleOrder b k a ((i.castAdd a).natAdd k) = (i.castAdd k).castAdd a := by
  simp [middleOrder, Equiv.sumAssoc, Equiv.sumComm]

private theorem middleOrder_after {b k a : ℕ} (i : Fin a) :
    middleOrder b k a ((i.natAdd b).natAdd k) = i.natAdd (b + k) := by
  simp [middleOrder, Equiv.sumAssoc, Equiv.sumComm]

private abbrev atVertex (g : OrderedGadget Qbar q w) (i : Fin g.shape.vertexCount) : Signature Qbar q :=
  ⟨g.shape.arity i, g.signature i⟩

private def markedOrder (g : OrderedGadget Qbar q w) {b k a : ℕ}
    (size : g.shape.vertexCount = b + k + a) : Fin (k + (b + a)) ≃ Fin g.shape.vertexCount :=
  (middleOrder b k a).trans (finCongr size.symm)

private theorem marked_signatures (g : OrderedGadget Qbar q w) (F : Signature Qbar q)
    (before after : List (Signature Qbar q)) (size : g.shape.vertexCount = before.length + k + after.length)
    (contents : vertexContents g = before ++ List.replicate k F ++ after)
    (extraEq : ∀ S ∈ before ++ after, S = equality Qbar q S.arity) :
    let l := before.length + after.length
    let order := markedOrder g size
    (∀ i : Fin k, atVertex g (order (i.castAdd l)) = F) ∧
      ∀ i : Fin l, atVertex g (order (i.natAdd k)) = equality Qbar q (g.shape.arity (order (i.natAdd k))) := by
  let b := before.length
  let a := after.length
  let first (i : Fin b) := atVertex g (((i.castAdd k).castAdd a).cast size.symm)
  let middle (i : Fin k) := atVertex g (((i.natAdd b).castAdd a).cast size.symm)
  let last (i : Fin a) := atVertex g ((i.natAdd (b + k)).cast size.symm)
  have all : List.ofFn first ++ List.ofFn middle ++ List.ofFn last = before ++ List.replicate k F ++ after := by
    have split := ofFn_split_at size (atVertex g)
    have inside := ofFn_split_at (show b + k = b + k from rfl)
      (fun i => atVertex g ((i.castAdd a).cast size.symm))
    change (List.ofFn (atVertex g)) = _ at split
    change List.ofFn _ = List.ofFn first ++ List.ofFn middle at inside
    rw [inside] at split
    exact split.symm.trans contents
  have bm := List.append_inj_left all (by simp [b])
  have ar := List.append_inj_right all (by simp [b])
  have fb := List.append_inj_left bm (by simp [b])
  have fm := List.append_inj_right bm (by simp [b])
  constructor
  · intro i
    have get := congrArg (fun xs : List (Signature Qbar q) => xs[i.val]?) fm
    simpa [i.isLt, markedOrder, middleOrder_left, middle] using get
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · have mem : first j ∈ before := fb ▸ List.mem_ofFn.mpr ⟨j, rfl⟩
      simpa only [markedOrder, Equiv.trans_apply, middleOrder_before, finCongr_apply] using
        extraEq (first j) (List.mem_append_left after mem)
    · have mem : last j ∈ after := ar ▸ List.mem_ofFn.mpr ⟨j, rfl⟩
      simpa only [markedOrder, Equiv.trans_apply, middleOrder_after, finCongr_apply] using
        extraEq (last j) (List.mem_append_right before mem)

private theorem ofFn_reverse {α : Type} (f : Fin w → α) : (List.ofFn f).reverse = List.ofFn (f ∘ Fin.revPerm) := by
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  rw [List.getElem_reverse, List.getElem_ofFn, List.getElem_ofFn]
  apply congrArg f
  apply Fin.ext
  simp only [List.length_ofFn, Fin.revPerm_apply, Fin.val_rev]
  omega

private theorem boundary_pin (g : OrderedGadget Qbar q w) (x : Fin w → Fin q)
    (s : Fin g.shape.flagCount → Fin q) :
    ((diagramBoundaryRow g).map s).reverse = List.ofFn x ↔
      ∀ i, s (g.shape.boundaryFlag i) = (x ∘ Fin.revPerm) (g.boundaryEquiv i) := by
  have castList : (diagramBoundaryRow g).map s =
      List.ofFn (fun i => s (g.shape.boundaryFlag (g.boundaryEquiv.symm i))) := by
    rw [diagramBoundaryRow, List.map_ofFn]
    refine (List.ofFn_congr g.boundaryCount_eq (s ∘ g.shape.boundaryFlag)).trans ?_
    congr 1
    funext i
    apply congrArg (s ∘ g.shape.boundaryFlag)
    apply g.boundaryEquiv.injective
    rw [Equiv.apply_symm_apply]
    exact Fin.ext (g.boundaryEquiv_val _)
  rw [castList, ofFn_reverse, List.ofFn_inj, funext_iff]
  constructor
  · intro h i
    simpa [Function.comp_apply, Fin.revPerm] using h ((g.boundaryEquiv i).rev)
  · intro h i
    simpa [Function.comp_apply, Fin.revPerm] using h (g.boundaryEquiv.symm i.rev)

private theorem openValue_of_split (F : Signature Qbar q) (g : OrderedGadget Qbar q w)
    (plane : g.IsComponentwiseOuterPlane) (x : Fin w → Fin q) {l : ℕ}
    (order : Fin (k + l) ≃ Fin g.shape.vertexCount)
    (sigL : ∀ i : Fin k, atVertex g (order (i.castAdd l)) = F)
    (sigR : ∀ i : Fin l, atVertex g (order (i.natAdd k)) =
      equality Qbar q (g.shape.arity (order (i.natAdd k)))) :
    let map := diagramRotationMap g plane
    let left := List.ofFn (fun i : Fin k => diagramPortRow g (order (i.castAdd l)))
    let right := List.ofFn (fun i : Fin l => diagramPortRow g (order (i.natAdd k)))
    g.evaluate (x ∘ Fin.revPerm) = (q : Qbar) ^ g.shape.circles *
      ∑ s : EqualityColouring map.pairing right q, RawConstraintRows.openWeight F (List.ofFn x)
        ((diagramBoundaryRow g :: left).map (List.map s.val)) := by
  rw [value_of_diagram_split F g plane (x ∘ Fin.revPerm) order sigL sigR]
  apply congrArg ((q : Qbar) ^ g.shape.circles * ·)
  apply Finset.sum_congr rfl
  intro s _
  simp only [RawConstraintRows.openWeight, List.map_cons, List.headD_cons, List.tail_cons,
    ConstraintRows.constraintWeight_map, Function.id_comp]
  exact ite_congr (propext (boundary_pin g x s.val).symm) (fun _ => rfl) (fun _ => rfl)

private theorem orderedRows (g : OrderedGadget Qbar q w) (plane : g.IsComponentwiseOuterPlane)
    {l : ℕ} (order : Fin (k + l) ≃ Fin g.shape.vertexCount) :
    let left := List.ofFn (fun i : Fin k => diagramPortRow g (order (i.castAdd l)))
    let right := List.ofFn (fun i : Fin l => diagramPortRow g (order (i.natAdd k)))
    VertexRows (diagramRotationMap g plane).rotation (right ++ diagramBoundaryRow g :: left) := by
  let left := List.ofFn (fun i : Fin k => diagramPortRow g (order (i.castAdd l)))
  let right := List.ofFn (fun i : Fin l => diagramPortRow g (order (i.natAdd k)))
  have size : g.shape.vertexCount = k + l := by
    simpa only [Fintype.card_fin] using (Fintype.card_congr order).symm
  let reorder : Equiv.Perm (Fin g.shape.vertexCount) := (finCongr size).trans order
  have perm := reorder.ofFn_comp_perm (diagramPortRow g)
  have same : List.ofFn (diagramPortRow g ∘ reorder) = List.ofFn (diagramPortRow g ∘ order) :=
    List.ofFn_congr size (diagramPortRow g ∘ reorder)
  have split : List.ofFn (diagramPortRow g ∘ order) = left ++ right := ofFn_split_at rfl _
  rw [same, split] at perm
  have changed := (diagramRotationMap_vertexRows g plane).perm (perm.symm.cons (diagramBoundaryRow g))
  exact changed.perm (List.perm_append_comm (l₁ := diagramBoundaryRow g :: left) (l₂ := right))

private theorem eval_same_shape (base g : OrderedGadget Qbar q w) (same : g.shape = base.shape)
    (plane : base.IsComponentwiseOuterPlane) (F : Signature Qbar q) (x : Fin w → Fin q)
    (before after : List (Signature Qbar q)) (size : base.shape.vertexCount = before.length + k + after.length)
    (contents : vertexContents g = before ++ List.replicate k F ++ after)
    (extraEq : ∀ S ∈ before ++ after, S = equality Qbar q S.arity) :
    let order := markedOrder base size
    let l := before.length + after.length
    let map := diagramRotationMap base plane
    let left := List.ofFn (fun i : Fin k => diagramPortRow base (order (i.castAdd l)))
    let right := List.ofFn (fun i : Fin l => diagramPortRow base (order (i.natAdd k)))
    g.evaluate (x ∘ Fin.revPerm) = (q : Qbar) ^ base.shape.circles *
      ∑ s : EqualityColouring map.pairing right q, RawConstraintRows.openWeight F (List.ofFn x)
        ((diagramBoundaryRow base :: left).map (List.map s.val)) := by
  rcases base with ⟨shape, boundaryEq, well, baseSig⟩
  rcases g with ⟨shape', boundaryEq', well', sig⟩
  dsimp only at same
  cases same
  let g : OrderedGadget Qbar q w := ⟨shape, boundaryEq', well', sig⟩
  have gPlane : g.IsComponentwiseOuterPlane := plane
  obtain ⟨sigL, sigR⟩ := marked_signatures g F before after size contents extraEq
  exact openValue_of_split F g gPlane x (markedOrder g size) sigL sigR

/-- A fixed drawing with a specified block of constraint vertices factors
as a fixed open planar gadget times a scalar, for every constraint table
and all boundary states. The boundary is read in the clockwise code order. -/
theorem exists_uniform_code_of_openDrawing (G : ((Fin n → Fin q) → Qbar) → OrderedGadget Qbar q w)
    (same : ∀ F, (G F).shape = (G 0).shape) (plane : (G 0).IsComponentwiseOuterPlane)
    (before after : List (Signature Qbar q))
    (contents : ∀ F, vertexContents (G F) = before ++ List.replicate k ⟨n, F⟩ ++ after)
    (extraEq : ∀ S ∈ before ++ after, S = equality Qbar q S.arity) :
    ∃ c : Code, c.IsPlane ∧ c.left.length = k ∧ ∃ width : c.legs.length = w,
      ∃ scalar : Qbar, ∀ F, c.WellFormed (cspPalette ⟨n, F⟩) ∧ ∀ x,
        (G F).evaluate (x ∘ Fin.revPerm) =
          scalar * gadgetValue (cspPalette ⟨n, F⟩) c (x ∘ Fin.cast width) := by
  let base := G 0
  let map := diagramRotationMap base plane
  have size : base.shape.vertexCount = before.length + k + after.length := by
    simpa only [vertexContents_length, List.length_append, List.length_replicate] using
      congrArg List.length (contents 0)
  let l := before.length + after.length
  let order := markedOrder base size
  let left := List.ofFn (fun i : Fin k => diagramPortRow base (order (i.castAdd l)))
  let right := List.ofFn (fun i : Fin l => diagramPortRow base (order (i.natAdd k)))
  let marked := diagramBoundaryRow base :: left
  have sigL := (marked_signatures base ⟨n, 0⟩ before after size (contents 0) extraEq).1
  have arity : marked.map List.length = w :: List.replicate k n := by
    simp only [marked, List.map_cons, diagramBoundaryRow_length]
    congr 1
    dsimp only [left]
    rw [List.map_ofFn]
    rw [← List.ofFn_const k n]
    congr 1
    funext i
    have lengths (i : Fin k) : base.shape.arity (order (i.castAdd l)) = n := congrArg Signature.arity (sigL i)
    exact List.length_ofFn.trans (lengths i)
  obtain ⟨R, lens, reads⟩ := ConstraintRows.of_planar_marked_rows q map
    (diagramRotationMap_planar base plane) marked right (orderedRows base plane order)
  obtain ⟨c, planar, count, width, scalar, codes⟩ := R.exists_uniform_open_code q (lens.trans arity)
  refine ⟨c, planar, count, width, (q : Qbar) ^ base.shape.circles * scalar, fun F => ?_⟩
  obtain ⟨well, codeValue⟩ := codes F
  refine ⟨well, fun x => ?_⟩
  have eval := eval_same_shape base (G F) (same F) plane ⟨n, F⟩ x before after size (contents F) extraEq
  change (G F).evaluate (x ∘ Fin.revPerm) = (q : Qbar) ^ base.shape.circles *
    ∑ s : EqualityColouring map.pairing right q,
      RawConstraintRows.openWeight ⟨n, F⟩ (List.ofFn x) (marked.map (List.map s.val)) at eval
  rw [eval, ← reads, codeValue, mul_assoc]

end Undec.SingleConstraint
