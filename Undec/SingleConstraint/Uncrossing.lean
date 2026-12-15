module

public import Undec.SingleConstraint.PlanarInvariants
public import Undec.SingleConstraint.EncirclingGeometry
public import Undec.SingleConstraint.ParametricOpenDrawing

/-! Closing and surrounding uniform planar drawings by planar operators. -/

@[expose] public section

namespace Undec.SingleConstraint

open Undec.Core.Holant.Diagram
open Undec.Core.Holant.Diagram.OrderedGadget
open scoped Classical BigOperators

variable {q n k w : ℕ}

private noncomputable def closureFamilyMap (G : TensorEntries q n → OrderedGadget Qbar q w)
    (sink : OrderedGadget Qbar q w) : RoutingMatrix q w →ₗ[Qbar] (TensorEntries q n → Qbar) where
  toFun M F := pairingMap (G F) sink M
  map_add' M N := funext fun F => (pairingMap (G F) sink).map_add M N
  map_smul' c M := funext fun F => (pairingMap (G F) sink).map_smul c M

/-- Closing a planar source through a planar operator into a fixed planar
equality sink gives a uniform combination of actual closed network values. -/
theorem closed_uncrossing_mem_uniformNetworkSpan (G : TensorEntries q n → OrderedGadget Qbar q w)
    (shape : ∀ F, (G F).shape = (G 0).shape) (plane : (G 0).IsComponentwiseOuterPlane)
    (extra : List (Signature Qbar q))
    (contents : ∀ F, vertexContents (G F) = List.replicate k ⟨n, F⟩ ++ extra)
    (extraEq : ∀ t ∈ extra, t = equality Qbar q t.arity)
    (sink : OrderedGadget Qbar q w) (sinkPlane : sink.IsComponentwiseOuterPlane)
    (sinkEq : ∀ t ∈ vertexContents sink, t = equality Qbar q t.arity)
    {M : RoutingMatrix q w} (operator : M ∈ wiringSpan q w) :
    (fun F => pairingMap (G F) sink M) ∈ uniformNetworkSpan q n k := by
  have h : wiringSpan q w ≤ (uniformNetworkSpan q n k).comap (closureFamilyMap G sink) := by
    apply Submodule.span_le.mpr
    rintro M ⟨wire, hw, rfl⟩
    let H (F : TensorEntries q n) := closeWith (G F) sink wire
    let extra' := extra ++ vertexContents wire ++ vertexContents sink
    have placed (F : TensorEntries q n) : vertexContents (H F) = List.replicate k ⟨n, F⟩ ++ extra' := by
      simp only [H, closeWith_contents, contents, extra', List.append_assoc]
    have equality (t : Signature Qbar q) (ht : t ∈ extra') : t = Undec.equality Qbar q t.arity := by
      change t ∈ extra ++ vertexContents wire ++ vertexContents sink at ht
      rcases List.mem_append.mp ht with ht | hs
      · exact (List.mem_append.mp ht).elim (extraEq t) (hw.vertexContents t)
      · exact sinkEq t hs
    obtain ⟨c, closed, cPlane, count, scalar, code⟩ := exists_uniform_code_of_closedDrawing H
      (fun F => closeWith_shape (shape F) sink wire) (closeWith_planar plane sinkPlane hw.planar)
      extra' placed equality
    let c' : {c : Code // UniformNetwork q n k c} :=
      ⟨c, count, fun F => ⟨closed, (code F).1, cPlane⟩⟩
    have value : (fun F => pairingMap (G F) sink wire.operatorMatrix) =
        scalar • (fun F => holant (cspPalette ⟨n, F⟩) c'.val) :=
      funext fun F => (closeWith_value (G F) sink wire).symm.trans (code F).2
    change (fun F => pairingMap (G F) sink wire.operatorMatrix) ∈ uniformNetworkSpan q n k
    rw [value]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨c', rfl⟩)
  exact h operator

/-- The assignment is constant on each interval in a consecutive partition. -/
def ConstantOnIntervals {m : ℕ} (widths : Fin m → ℕ) (x : Fin (∑ i, widths i) → Fin q) : Prop :=
  ∀ i (a b : Fin (widths i)), x (finSigmaFinEquiv ⟨i, a⟩) = x (finSigmaFinEquiv ⟨i, b⟩)

set_option backward.isDefEq.respectTransparency false in
private theorem interval_sink_value {m : ℕ} (widths : Fin m → ℕ)
    (x : Fin (∑ i, widths i) → Fin q) :
    (corollaStrip (fun i => equality Qbar q (widths i))).evaluate x =
      if ConstantOnIntervals widths x then 1 else 0 := by
  rw [evaluate_corollaStrip]
  let constant (i : Fin m) := ∀ a b : Fin (widths i),
    x (finSigmaFinEquiv ⟨i, a⟩) = x (finSigmaFinEquiv ⟨i, b⟩)
  have entry (i : Fin m) : (equality Qbar q (widths i)).table
      (fun j => x (finSigmaFinEquiv ⟨i, j.rev⟩)) = if constant i then 1 else 0 := by
    have equivalent : (∀ a b : Fin (widths i),
        x (finSigmaFinEquiv ⟨i, a.rev⟩) = x (finSigmaFinEquiv ⟨i, b.rev⟩)) ↔ constant i := by
      exact ⟨fun h a b => by simpa using h a.rev b.rev, fun h a b => h a.rev b.rev⟩
    change (if ∀ a b : Fin (widths i),
      x (finSigmaFinEquiv ⟨i, a.rev⟩) = x (finSigmaFinEquiv ⟨i, b.rev⟩) then 1 else 0) = _
    exact ite_congr (propext equivalent) (fun _ => rfl) (fun _ => rfl)
  change (∏ i, (equality Qbar q (widths i)).table
      (fun j => x (finSigmaFinEquiv ⟨i, j.rev⟩))) = _
  simp_rw [entry]
  by_cases good : ConstantOnIntervals widths x
  · rw [ite_eq_left good]
    exact Finset.prod_eq_one fun i _ => ite_eq_left (good i)
  · rw [ite_eq_right good]
    obtain ⟨i, fail⟩ := not_forall.mp (show ¬ ∀ i, constant i from good)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right fail)

/-- The closed uncrossing formula with one sink equality on each interval. -/
theorem interval_closure_eq_sum_networks {m : ℕ} (widths : Fin m → ℕ)
    (G : TensorEntries q n → OrderedGadget Qbar q (∑ i, widths i))
    (shape : ∀ F, (G F).shape = (G 0).shape) (plane : (G 0).IsComponentwiseOuterPlane)
    (extra : List (Signature Qbar q))
    (contents : ∀ F, vertexContents (G F) = List.replicate k ⟨n, F⟩ ++ extra)
    (extraEq : ∀ t ∈ extra, t = equality Qbar q t.arity)
    {M : RoutingMatrix q (∑ i, widths i)} (operator : M ∈ wiringSpan q (∑ i, widths i)) :
    ∃ (s : ℕ) (codes : Fin s → Code) (coefficients : Fin s → Qbar),
      (∀ i, UniformNetwork q n k (codes i)) ∧ ∀ F,
      (∑ x, (∑ y, (G F).evaluate (y ∘ Fin.revPerm) * M x y) *
        (if ConstantOnIntervals widths x then 1 else 0)) =
        ∑ i, coefficients i * holant (cspPalette ⟨n, F⟩) (codes i) := by
  let sig (i : Fin m) := equality Qbar q (widths i)
  let sink := corollaStrip sig
  have equalities (t : Signature Qbar q) (ht : t ∈ vertexContents sink) :
      t = equality Qbar q t.arity := by
    change t ∈ vertexContents (corollaStrip sig) at ht
    rw [corollaStrip_contents, List.mem_ofFn] at ht
    obtain ⟨i, rfl⟩ := ht
    rfl
  have closure := closed_uncrossing_mem_uniformNetworkSpan G shape plane extra contents extraEq
    sink (corollaStrip_planar sig) equalities operator
  obtain ⟨s, codes, coefficients, valid, values⟩ := eq_sum_of_mem_uniformNetworkSpan closure
  refine ⟨s, codes, coefficients, valid, fun F => ?_⟩
  have computes (x : Fin (∑ i, widths i) → Fin q) :
      sink.evaluate x = if ConstantOnIntervals widths x then 1 else 0 := interval_sink_value widths x
  have h := values F
  change (∑ x, (∑ y, (G F).evaluate (y ∘ Fin.revPerm) * M x y) * sink.evaluate x) = _ at h
  simp_rw [computes] at h
  exact h

/-- A fixed open code with the designated number of constraint vertices
and boundary legs, valid for every table of the given arity. -/
structure UniformOpenGadget (q n k w : ℕ) where
  code : Code
  plane : code.IsPlane
  copies : code.left.length = k
  width : code.legs.length = w
  wellFormed : ∀ F : TensorEntries q n, code.WellFormed (cspPalette ⟨n, F⟩)

/-- The tensor family evaluated by a fixed open code. -/
noncomputable def UniformOpenGadget.eval (C : UniformOpenGadget q n k w)
    (F : TensorEntries q n) (x : Fin w → Fin q) : Qbar :=
  gadgetValue (cspPalette ⟨n, F⟩) C.code (x ∘ Fin.cast C.width)

private noncomputable def surroundingFamilyMap (G : TensorEntries q n → OrderedGadget Qbar q w) :
    RoutingMatrix q (w + 1) →ₗ[Qbar] (TensorEntries q n → (Fin w → Fin q) → Qbar) where
  toFun M F x := surroundingValue (G F) M (x ∘ Fin.revPerm)
  map_add' M N := funext fun F => funext fun x =>
    congrFun ((surroundingValue (G F)).map_add M N) (x ∘ Fin.revPerm)
  map_smul' c M := funext fun F => funext fun x =>
    congrFun ((surroundingValue (G F)).map_smul c M) (x ∘ Fin.revPerm)

/-- The auxiliary-wire contraction is a uniform combination of actual open
planar #CSP gadgets with the source's designated constraint vertices. -/
theorem auxiliary_uncrossing_eq_sum_gadgets
    (G : TensorEntries q n → OrderedGadget Qbar q w)
    (shape : ∀ F, (G F).shape = (G 0).shape) (plane : (G 0).IsComponentwiseOuterPlane)
    (before after : List (Signature Qbar q))
    (contents : ∀ F, vertexContents (G F) = before ++ List.replicate k ⟨n, F⟩ ++ after)
    (extraEq : ∀ t ∈ before ++ after, t = equality Qbar q t.arity)
    {M : RoutingMatrix q (w + 1)} (operator : M ∈ wiringSpan q (w + 1)) :
    ∃ (s : ℕ) (codes : Fin s → UniformOpenGadget q n k w) (coefficients : Fin s → Qbar),
      ∀ F x, (∑ y : Fin w → Fin q, ∑ z : Fin q,
        M (Fin.cons z x) (Fin.snoc y z) * (G F).evaluate (y ∘ Fin.revPerm)) =
        ∑ i, coefficients i * (codes i).eval F x := by
  let V := UniformOpenGadget.eval (q := q) (n := n) (k := k) (w := w)
  let span := Submodule.span Qbar (Set.range V)
  have h : wiringSpan q (w + 1) ≤ span.comap (surroundingFamilyMap G) := by
    apply Submodule.span_le.mpr
    rintro M ⟨W, hw, rfl⟩
    let H (F : TensorEntries q n) := surroundWith (G F) W
    let before' := equality Qbar q 2 :: before
    let after' := after ++ vertexContents W
    have fixed (F : TensorEntries q n) :
        vertexContents (H F) = before' ++ List.replicate k ⟨n, F⟩ ++ after' := by
      simp only [H, surroundWith_contents, contents, before', after', List.cons_append,
        List.nil_append, List.append_assoc]
    have equalities (t : Signature Qbar q) (ht : t ∈ before' ++ after') : t = equality Qbar q t.arity := by
      change t ∈ equality Qbar q 2 :: (before ++ (after ++ vertexContents W)) at ht
      rcases List.mem_cons.mp ht with rfl | ht
      · rfl
      · rw [← List.append_assoc] at ht
        exact (List.mem_append.mp ht).elim (extraEq t) (hw.vertexContents t)
    obtain ⟨c, cPlane, copies, width, scalar, eval⟩ := exists_uniform_code_of_openDrawing H
      (fun F => surroundWith_shape (shape F) W) (surroundWith_planar_all (G 0) W plane hw.planar)
      before' after' fixed equalities
    let C : UniformOpenGadget q n k w := ⟨c, cPlane, copies, width, fun F => (eval F).1⟩
    have shows : (fun F x => surroundingValue (G F) W.operatorMatrix (x ∘ Fin.revPerm)) = scalar • V C :=
      funext fun F => funext fun x => (surroundWith_evaluate (G F) W _).symm.trans ((eval F).2 x)
    change (fun F x => surroundingValue (G F) W.operatorMatrix (x ∘ Fin.revPerm)) ∈ span
    rw [shows]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨C, rfl⟩)
  obtain ⟨α, expression⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (h operator)
  let e : Fin α.support.card ≃ α.support :=
    (finCongr (Fintype.card_coe α.support).symm).trans (Fintype.equivFin α.support).symm
  refine ⟨α.support.card, fun i => (e i).val, fun i => α (e i).val, fun F x => ?_⟩
  rw [← surroundingValue_formula (G F) M x]
  symm
  calc
    _ = ∑ i : α.support, α i.val * V i.val F x :=
      Equiv.sum_comp e (fun i : α.support => α i.val * V i.val F x)
    _ = ∑ i ∈ α.support, α i * V i F x := by
      simpa only [Finset.attach_eq_univ] using Finset.sum_attach α.support (fun i => α i * V i F x)
    _ = _ := by
      have point := congrFun (congrFun expression F) x
      change _ = surroundingValue (G F) M (x ∘ Fin.revPerm) at point
      simpa only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using point

end Undec.SingleConstraint
