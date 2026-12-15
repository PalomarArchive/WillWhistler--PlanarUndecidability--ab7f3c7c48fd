module

public import Undec.SingleConstraint.GadgetContents
public import Undec.SingleConstraint.PartitionClosures

/-! Closing a finite family of corollas with a planar equality wiring. -/

@[expose] public section

namespace Undec.SingleConstraint

open Undec.Core.Holant.Diagram
open Undec.Core.Holant.Diagram.OrderedGadget
open scoped Classical BigOperators

variable {q : ℕ}

abbrev totalArity {m : ℕ} (sig : Fin m → Undec.Signature Qbar q) : ℕ :=
  ∑ i, (sig i).arity

def corollaStrip : {m : ℕ} → (sig : Fin m → Undec.Signature Qbar q) →
    OrderedGadget Qbar q (totalArity sig)
  | 0, _ => (OrderedGadget.empty Qbar q).castPortCount (by simp [totalArity])
  | m + 1, sig =>
      ((corollaStrip (sig ∘ Fin.castSucc)).juxtapose (vertexCorolla (sig (Fin.last m)))).castPortCount
        (Fin.sum_univ_castSucc (fun i => (sig i).arity)).symm

theorem corollaStrip_planar {m : ℕ} (sig : Fin m → Undec.Signature Qbar q) :
    (corollaStrip sig).IsComponentwiseOuterPlane := by
  induction m with
  | zero =>
      exact castPortCount_isComponentwiseOuterPlane _ _ (empty_isComponentwiseOuterPlane Qbar q)
  | succ m ih =>
      apply castPortCount_isComponentwiseOuterPlane
      exact juxtapose_isComponentwiseOuterPlane _ _ (ih _) (vertexCorolla_planar _)

theorem corollaStrip_contents {m : ℕ} (sig : Fin m → Undec.Signature Qbar q) :
    vertexContents (corollaStrip sig) = List.ofFn sig := by
  induction m with
  | zero => simp [corollaStrip]
  | succ m ih =>
      rw [corollaStrip, vertexContents_cast, vertexContents_juxtapose,
        vertexContents_corolla, ih, List.ofFn_succ_last]
      rfl

theorem stripSlot_castSucc {m : ℕ} (width : Fin (m + 1) → ℕ)
    (i : Fin m) (j : Fin (width i.castSucc)) :
    finSigmaFinEquiv ⟨i.castSucc, j⟩ =
      Fin.cast (Fin.sum_univ_castSucc width).symm
        (Fin.castAdd (width (Fin.last m)) (finSigmaFinEquiv (n := width ∘ Fin.castSucc) ⟨i, j⟩)) := by
  apply Fin.ext
  simp only [finSigmaFinEquiv_apply, Fin.val_cast, Fin.val_castAdd]
  rfl

theorem stripSlot_last {m : ℕ} (width : Fin (m + 1) → ℕ)
    (j : Fin (width (Fin.last m))) :
    finSigmaFinEquiv ⟨Fin.last m, j⟩ =
      Fin.cast (Fin.sum_univ_castSucc width).symm
        (Fin.natAdd (∑ i : Fin m, width i.castSucc) j) := by
  apply Fin.ext
  simp only [finSigmaFinEquiv_apply, Fin.val_cast, Fin.val_natAdd]
  rfl

theorem evaluate_corollaStrip {m : ℕ} (sig : Fin m → Undec.Signature Qbar q)
    (state : Fin (totalArity sig) → Fin q) :
    (corollaStrip sig).evaluate state =
      ∏ i, (sig i).table (fun j => state (finSigmaFinEquiv ⟨i, Fin.rev j⟩)) := by
  induction m with
  | zero => simp [corollaStrip, evaluate_castPortCount]
  | succ m ih =>
      rw [corollaStrip, evaluate_castPortCount, evaluate_juxtapose, evaluate_vertexCorolla, ih]
      rw [Fin.prod_univ_castSucc]
      simp only [Function.comp_apply, stripSlot_castSucc, stripSlot_last]
      rfl

/-- Close the two lists of boundary ports through the specified wiring diagram. -/
def closeWith {w : ℕ} (source sink : OrderedGadget Qbar q w)
    (wiring : Wiring q w) : OrderedGadget Qbar q 0 :=
  rectangularVerticalCompose (a := 0) (b := w) (c := 0)
    (rectangularVerticalCompose (a := 0) (b := w) (c := w)
      (source.castPortCount (Nat.zero_add _).symm) wiring) sink

/-- Closing a source leaves its geometry unaffected by changing its tables. -/
theorem closeWith_shape {w : ℕ} {source source' : OrderedGadget Qbar q w}
    (same : source.shape = source'.shape) (sink : OrderedGadget Qbar q w) (wiring : Wiring q w) :
    (closeWith source sink wiring).shape = (closeWith source' sink wiring).shape := by
  apply rectangularVerticalCompose_shape_congr _ rfl
  apply rectangularVerticalCompose_shape_congr _ rfl
  simpa only [castPortCount_shape] using same

theorem closeWith_planar {w : ℕ} {source sink : OrderedGadget Qbar q w}
    {wiring : Wiring q w} (hs : source.IsComponentwiseOuterPlane)
    (ht : sink.IsComponentwiseOuterPlane) (hw : wiring.IsComponentwiseOuterPlane) :
    (closeWith source sink wiring).IsComponentwiseOuterPlane := by
  exact rectangularVerticalCompose_isComponentwiseOuterPlane _ _
    (rectangularVerticalCompose_isComponentwiseOuterPlane _ _
      (castPortCount_isComponentwiseOuterPlane _ _ hs) hw) ht

theorem closeWith_contents {w : ℕ} (source sink : OrderedGadget Qbar q w)
    (wiring : Wiring q w) :
    vertexContents (closeWith source sink wiring) =
      vertexContents source ++ (vertexContents wiring ++ vertexContents sink) := by
  simp [closeWith, List.append_assoc]

noncomputable def pairingMap {w : ℕ} (source sink : OrderedGadget Qbar q w) :
    RoutingMatrix q w →ₗ[Qbar] Qbar where
  toFun M := ∑ row, (∑ column, source.evaluate (column ∘ Fin.revPerm) * M row column) *
    sink.evaluate row
  map_add' a b := by
    simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib, add_mul]
  map_smul' z a := by
    simp only [RingHom.id_apply, smul_eq_mul, Matrix.smul_apply]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro row _
    rw [← mul_assoc, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro column _
    exact mul_left_comm _ _ _

theorem closeWith_value {w : ℕ} (source sink : OrderedGadget Qbar q w)
    (wiring : Wiring q w) : (closeWith source sink wiring).evaluate Fin.elim0 =
      pairingMap source sink wiring.operatorMatrix := by
  let empty : Fin 0 → Fin q := Fin.elim0
  change _ = (pairingMap source sink) _
  unfold closeWith
  have assignment : rectangularOperatorAssignment 0 0 empty empty = Fin.elim0 := by
    funext i
    exact Fin.elim0 i
  rw [← assignment, evaluate_rectangularVerticalCompose_operator]
  change _ = ∑ row, (∑ column, source.evaluate (column ∘ Fin.revPerm) * _)
    * sink.evaluate row
  apply Finset.sum_congr rfl
  intro row _
  rw [evaluate_rectangularVerticalCompose_operator]
  congr 1
  · apply Finset.sum_congr rfl
    intro column _
    rw [evaluate_castPortCount, operatorMatrix_apply]
    congr 1
    apply congrArg source.evaluate
    funext index
    have hindex : Fin.cast (Nat.zero_add w).symm index =
        Fin.natAdd 0 (Fin.revPerm (Fin.revPerm index)) := by
      simp
    rw [Function.comp_apply, hindex, rectangularOperatorAssignment_row]
    rfl
  · congr 1
    funext index
    exact rectangularOperatorAssignment_column w 0 empty row index

/-- Forget the unused column sum when a routing permutation is fixed. -/
theorem route_pairingMap {w : ℕ} (source sink : OrderedGadget Qbar q w)
    (permutation : Equiv.Perm (Fin w)) :
    pairingMap source sink (route q permutation) =
      ∑ row, source.evaluate ((row ∘ permutation) ∘ Fin.revPerm) * sink.evaluate row := by
  change (∑ row, (∑ column, _ * (if row ∘ permutation = column then 1 else 0)) *
    sink.evaluate row) = _
  apply Finset.sum_congr rfl
  intro row _
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- A nonzero contraction through any routing permutation has a planar realization
when there are at most three colours. -/
theorem exists_nonzero_routedClosure {w : ℕ} (hq : q ≤ 3)
    (source sink : OrderedGadget Qbar q w) (hs : source.IsComponentwiseOuterPlane)
    (ht : sink.IsComponentwiseOuterPlane) (p : Equiv.Perm (Fin w))
    (hne : (∑ row, source.evaluate ((row ∘ p) ∘ Fin.revPerm) * sink.evaluate row) ≠ 0) :
    ∃ wiring : Wiring q w, EqualityWiring q (w := w) wiring ∧
      (closeWith source sink wiring).IsComponentwiseOuterPlane ∧
      (closeWith source sink wiring).evaluate Fin.elim0 ≠ 0 := by
  by_contra! zero
  have killed : wiringSpan q w ≤ LinearMap.ker (pairingMap source sink) := by
    apply Submodule.span_le.mpr
    rintro matrix ⟨gadget, hgadget, rfl⟩
    change pairingMap source sink gadget.operatorMatrix = 0
    rw [← closeWith_value]
    exact zero gadget hgadget (closeWith_planar hs ht hgadget.planar)
  have h := killed (route_mem_wiringSpan hq p)
  rw [LinearMap.mem_ker, route_pairingMap] at h
  exact hne h

private theorem satisfiesEqualities_iff_quotient {J : Type} (equalities : Finset (J × J))
    (state : J → Fin q) :
    SatisfiesEqualities equalities state ↔
      ∀ x y, (⟦x⟧ : Quotient (Relation.EqvGen.setoid (fun a b => (a, b) ∈ equalities))) =
        ⟦y⟧ → state x = state y := by
  constructor
  · intro h x y same
    have related : Relation.EqvGen (fun a b => (a, b) ∈ equalities) x y := Quotient.exact same
    clear same
    induction related with
    | rel x y hxy => exact h (x, y) hxy
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · intro h pair mem
    exact h pair.1 pair.2 (Quotient.sound (.rel _ _ mem))

/-- Choose a sink and a routing permutation for an equality relation on the
ports, uniformly in the numerical tensor tables. -/
theorem equalityContraction_routed_uniform {k : ℕ} (arity : Fin k → ℕ)
    (equalities : Finset ((Σ i, Fin (arity i)) × (Σ i, Fin (arity i)))) :
    ∃ (sink : OrderedGadget Qbar q (∑ i, arity i)) (permutation : Equiv.Perm (Fin (∑ i, arity i))),
      sink.IsComponentwiseOuterPlane ∧ (∀ t ∈ vertexContents sink, t = equality Qbar q t.arity) ∧
      ∀ table : (i : Fin k) → (Fin (arity i) → Fin q) → Qbar,
        (∑ row, (corollaStrip (fun i => (⟨arity i, table i⟩ : Signature Qbar q))).evaluate
          ((row ∘ permutation) ∘ Fin.revPerm) * sink.evaluate row) =
        equalityContraction (fun state : (Σ i, Fin (arity i)) → Fin q =>
          ∏ i, table i (fun j => state ⟨i, j⟩)) equalities := by
  classical
  let J := Σ i, Fin (arity i)
  let rel : Setoid J := Relation.EqvGen.setoid (fun a b => (a, b) ∈ equalities)
  let _ : Fintype (Quotient rel) := Fintype.ofFinite _
  let place := Fintype.equivFin (Quotient rel)
  let cls (x : J) := place (Quotient.mk rel x)
  let bucket (i : Fin (Fintype.card (Quotient rel))) := {x : J // cls x = i}
  let index (i : Fin (Fintype.card (Quotient rel))) := Fintype.equivFin (bucket i)
  let width (i : Fin (Fintype.card (Quotient rel))) := Fintype.card (bucket i)
  let bucketOrder : J ≃ (Σ i, Fin (width i)) :=
    (Equiv.sigmaFiberEquiv cls).symm.trans (Equiv.sigmaCongrRight index)
  have bucketIndex (x : J) : (bucketOrder x).1 = cls x := rfl
  let sourceOrder : J ≃ Fin (∑ i, arity i) :=
    (Equiv.sigmaCongrRight fun _ => Fin.revPerm).trans (finSigmaFinEquiv.trans Fin.revPerm)
  let sinkSig := fun i => Undec.equality Qbar q (width i)
  have total : totalArity sinkSig = ∑ i, arity i := by
    change (∑ i, width i) = ∑ i, arity i
    have card := (Fintype.card_congr bucketOrder.symm).trans (Fintype.card_congr sourceOrder)
    simpa only [Fintype.card_sigma, Fintype.card_fin] using card
  let sinkSlot : (Σ i, Fin (width i)) ≃ Fin (∑ i, arity i) :=
    (Equiv.sigmaCongrRight fun _ => Fin.revPerm).trans (finSigmaFinEquiv.trans (finCongr total))
  let sinkOrder := bucketOrder.trans sinkSlot
  let permutation := sourceOrder.symm.trans sinkOrder
  refine ⟨?_, permutation, ?_, ?_, fun table => ?_⟩
  · exact (corollaStrip sinkSig).castPortCount total
  · exact castPortCount_isComponentwiseOuterPlane _ _ (corollaStrip_planar _)
  · intro t ht
    rw [vertexContents_cast, corollaStrip_contents, List.mem_ofFn] at ht
    obtain ⟨i, rfl⟩ := ht
    rfl
  let sig (i : Fin k) : Signature Qbar q := ⟨arity i, table i⟩
  let source := corollaStrip sig
  let sink := (corollaStrip sinkSig).castPortCount total
  let reindex := Equiv.arrowCongr sinkOrder.symm (Equiv.refl (Fin q))
  have hsource (row : Fin (∑ i, arity i) → Fin q) :
      source.evaluate ((row ∘ permutation) ∘ Fin.revPerm) =
        ∏ i, (sig i).table (fun j => reindex row ⟨i, j⟩) := by
    rw [evaluate_corollaStrip]
    apply Finset.prod_congr rfl
    intro i _
    congr 1
    funext j
    change row (sinkOrder (sourceOrder.symm (sourceOrder ⟨i, j⟩))) =
      row (sinkOrder ⟨i, j⟩)
    rw [Equiv.symm_apply_apply]
  have hcondition (row : Fin (∑ i, arity i) → Fin q) :
      SatisfiesEqualities equalities (reindex row) ↔
        ∀ i (u v : Fin (width i)), row (sinkSlot ⟨i, u⟩) = row (sinkSlot ⟨i, v⟩) := by
    rw [satisfiesEqualities_iff_quotient]
    have classEq (x y : J) :
        (Quotient.mk rel x = Quotient.mk rel y) ↔ (bucketOrder x).1 = (bucketOrder y).1 := by
      simp only [bucketIndex, cls, EmbeddingLike.apply_eq_iff_eq]
    change (∀ x y : J, Quotient.mk rel x = Quotient.mk rel y →
      row (sinkSlot (bucketOrder x)) = row (sinkSlot (bucketOrder y))) ↔ _
    simp only [classEq]
    constructor
    · intro h i u v
      simpa only [Equiv.apply_symm_apply] using h (bucketOrder.symm ⟨i, u⟩)
        (bucketOrder.symm ⟨i, v⟩) (by simp)
    · intro h x y same
      generalize bucketOrder x = ix at same ⊢
      generalize bucketOrder y = iy at same ⊢
      obtain ⟨i, u⟩ := ix
      obtain ⟨j, v⟩ := iy
      change i = j at same
      subst j
      exact h i u v
  have hsink (row : Fin (∑ i, arity i) → Fin q) :
      sink.evaluate row = if SatisfiesEqualities equalities (reindex row) then 1 else 0 := by
    rw [evaluate_castPortCount, evaluate_corollaStrip]
    rw [hcondition]
    change (∏ i, if ∀ u v : Fin (width i), row (sinkSlot ⟨i, u⟩) =
      row (sinkSlot ⟨i, v⟩) then (1 : Qbar) else 0) = _
    by_cases h : ∀ i (u v : Fin (width i)), row (sinkSlot ⟨i, u⟩) = row (sinkSlot ⟨i, v⟩)
    · rw [ite_eq_left h]
      simp only [ite_eq_left (h _), Finset.prod_const_one]
    · rw [ite_eq_right h]
      obtain ⟨i, hi⟩ := not_forall.mp h
      exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
  change
      (∑ row, source.evaluate ((row ∘ permutation) ∘ Fin.revPerm) * sink.evaluate row) =
        equalityContraction (fun state : J → Fin q =>
          ∏ i, (sig i).table (fun j => state ⟨i, j⟩)) equalities
  let term (state : J → Fin q) :=
    if SatisfiesEqualities equalities state then ∏ i, (sig i).table (fun j => state ⟨i, j⟩) else 0
  calc
    _ = ∑ row, term (reindex row) := by
      apply Finset.sum_congr rfl
      intro row _
      rw [hsource, hsink]
      dsimp [term]
      split_ifs <;> simp
    _ = _ := Equiv.sum_comp reindex term
    _ = _ := by
      unfold equalityContraction term
      apply Finset.sum_congr (Finset.ext fun state => by simp)
      intro state _
      rfl

/-- A nonzero equality contraction of any list of tensors has a nonzero planar
realization on at most three colours. Its extra internal vertices are all equalities. -/
theorem planar_of_nonzero_equalityContraction {k : ℕ} (hq : q ≤ 3)
    (sig : Fin k → Undec.Signature Qbar q)
    (equalities : Finset ((Σ i, Fin (sig i).arity) × (Σ i, Fin (sig i).arity)))
    (nonzero : equalityContraction (fun state : (Σ i, Fin (sig i).arity) → Fin q =>
      ∏ i, (sig i).table (fun j => state ⟨i, j⟩)) equalities ≠ 0) :
    ∃ gadget : OrderedGadget Qbar q 0, gadget.IsComponentwiseOuterPlane ∧
      gadget.evaluate Fin.elim0 ≠ 0 ∧ ∃ extras,
        vertexContents gadget = List.ofFn sig ++ extras ∧
        ∀ t ∈ extras, t = Undec.equality Qbar q t.arity := by
  obtain ⟨sink, permutation, sinkPlane, sinkEq, reads⟩ :=
    equalityContraction_routed_uniform (q := q) (fun i => (sig i).arity) equalities
  let source := corollaStrip sig
  have sigEq : (fun i => (⟨(sig i).arity, (sig i).table⟩ : Signature Qbar q)) = sig :=
    funext (fun _ => rfl)
  have hcontract :
      (∑ row, source.evaluate ((row ∘ permutation) ∘ Fin.revPerm) * sink.evaluate row) =
        equalityContraction (fun state : (Σ i, Fin (sig i).arity) → Fin q =>
          ∏ i, (sig i).table (fun j => state ⟨i, j⟩)) equalities := by
    simpa only [source, sigEq] using reads (fun i => (sig i).table)
  obtain ⟨wiring, hw, hp, hne⟩ := exists_nonzero_routedClosure hq source sink
    (corollaStrip_planar _) sinkPlane permutation (hcontract.symm ▸ nonzero)
  refine ⟨closeWith source sink wiring, hp, hne,
    vertexContents wiring ++ vertexContents sink, ?_, ?_⟩
  · rw [closeWith_contents, corollaStrip_contents]
  · intro t ht
    exact (List.mem_append.mp ht).elim (hw.vertexContents t) (sinkEq t)

/-- A planar closed diagram with one, two, or three copies of a nonzero
three-colour tensor, and only equality tensors at the other vertices. -/
theorem exists_nonzero_threeColourPlanarDiagram (F : Undec.Signature Qbar 3) (hF : F.table ≠ 0) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3 ∧
    ∃ gadget : OrderedGadget Qbar 3 0, gadget.IsComponentwiseOuterPlane ∧
      gadget.evaluate Fin.elim0 ≠ 0 ∧ ∃ extra,
        vertexContents gadget = List.replicate k F ++ extra ∧
        ∀ t ∈ extra, t = Undec.equality Qbar 3 t.arity := by
  obtain ⟨k, pos, bound, equalities, nonzero⟩ := exists_nonzero_threeColourClosure_sigma F hF
  refine ⟨k, pos, bound, ?_⟩
  simpa only [List.ofFn_const] using
    planar_of_nonzero_equalityContraction (q := 3) (by decide) (fun _ : Fin k => F) equalities nonzero

end Undec.SingleConstraint
