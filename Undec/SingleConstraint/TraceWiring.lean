module

public import Undec.SingleConstraint.FourierStrips
public import Undec.SingleConstraint.TraceWords

/-! A nonzero Pauli trace gives a planar wiring to equality vertices. -/

@[expose] public section

namespace Undec.SingleConstraint

open Undec.Core.Holant.Diagram
open Undec.Core.Holant.Diagram.OrderedGadget
open scoped Classical BigOperators

private theorem pairingMap_twisted {w : ℕ} (source sink : OrderedGadget Qbar 4 w)
    (p : Equiv.Perm (Fin w)) :
    pairingMap source sink (twistedRoute p) = ∑ a : FourTuple w,
      ((∑ col, source.evaluate (col ∘ Fin.revPerm) * dualProduct (a ∘ p) col) * twistPhase (a ∘ p)) *
        ((∑ row, sink.evaluate row * characterProduct a row) * twistPhase a) := by
  let S (a col : FourTuple w) := source.evaluate (col ∘ Fin.revPerm) * dualProduct (a ∘ p) col
  let T (a row : FourTuple w) := sink.evaluate row * characterProduct a row
  let value (a row col : FourTuple w) := (S a col * twistPhase (a ∘ p)) * (T a row * twistPhase a)
  change (∑ row : FourTuple w, (∑ col : FourTuple w,
    source.evaluate (col ∘ Fin.revPerm) * twistedRoute p row col) * sink.evaluate row) = _
  calc
    _ = ∑ row, ∑ col, ∑ a, value a row col := by
      simp_rw [twistedRoute_apply, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun row _ => Finset.sum_congr rfl fun col _ =>
        Finset.sum_congr rfl fun a _ => by dsimp [value, S, T]; ring
    _ = ∑ row, ∑ a, ∑ col, value a row col :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a, ∑ row, ∑ col, value a row col := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      change (∑ row, ∑ col, value a row col) = ((∑ col, S a col) * twistPhase (a ∘ p)) *
        ((∑ row, T a row) * twistPhase a)
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rfl

private theorem signedSink_cast {v w : ℕ} (sink : OrderedGadget Qbar 4 v)
    (e : v = w) (a : FourTuple w) :
    (∑ row : FourTuple w, (sink.castPortCount e).evaluate row * characterProduct a row) * twistPhase a =
      (∑ row : FourTuple v, sink.evaluate row * characterProduct (a ∘ Fin.cast e) row) *
        twistPhase (a ∘ Fin.cast e) := by
  subst w
  rw [show a ∘ Fin.cast rfl = a from rfl]
  simp only [evaluate_castPortCount]
  rfl

private theorem exists_nonzero_wiringClosure {w : ℕ} (source sink : OrderedGadget Qbar 4 w)
    {M : RoutingMatrix 4 w} (hM : M ∈ wiringSpan 4 w) (hne : pairingMap source sink M ≠ 0) :
    ∃ wire : Wiring 4 w, EqualityWiring 4 wire ∧ (closeWith source sink wire).evaluate Fin.elim0 ≠ 0 := by
  by_contra! zero
  have killed : wiringSpan 4 w ≤ LinearMap.ker (pairingMap source sink) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨gadget, hgadget, rfl⟩
    change pairingMap source sink gadget.operatorMatrix = 0
    rw [← closeWith_value]
    exact zero gadget hgadget
  exact hne (LinearMap.mem_ker.mp (killed hM))

set_option allowUnsafeReducibility true in
attribute [local reducible] equality

open TraceInvariants
open scoped TensorProduct

local notation "MatrixEnd₂" => Module.End Qbar (Fin 2 → Qbar)

private noncomputable def intervalTraceLinear {m w : ℕ} (width : Fin m → ℕ)
    (slots : (Σ i, Fin (width i)) ≃ Fin w) : MatrixTensor Qbar 2 w →ₗ[Qbar] Qbar :=
  let traces := (MultilinearMap.mkPiAlgebra Qbar (Fin m) Qbar).compMultilinearMap
    (fun i => ((2 : Qbar) • LinearMap.trace Qbar (Fin 2 → Qbar)).compMultilinearMap
      (MultilinearMap.mkPiAlgebraFin Qbar (width i) MatrixEnd₂))
  PiTensorProduct.lift (traces.domDomCongr slots)

private theorem intervalTraceLinear_tprod {m w : ℕ} (width : Fin m → ℕ)
    (slots : (Σ i, Fin (width i)) ≃ Fin w) (A : Fin w → MatrixEnd₂) :
    intervalTraceLinear width slots (PiTensorProduct.tprod Qbar A) =
      ∏ i, 2 * LinearMap.trace Qbar (Fin 2 → Qbar) (List.ofFn fun j => A (slots ⟨i, j⟩)).prod := by
  simp only [intervalTraceLinear, PiTensorProduct.lift.tprod, MultilinearMap.domDomCongr_apply,
    MultilinearMap.compMultilinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
    MultilinearMap.mkPiAlgebraFin_apply, LinearMap.compMultilinearMap_apply, LinearMap.smul_apply,
    smul_eq_mul]
  rfl

/-- A trace form takes twice the ordered matrix trace in each interval.
`slots` assigns each interval occurrence to its position in the tensor strip. -/
@[no_expose]
noncomputable def intervalTraceForm {m k n : ℕ} (width : Fin m → ℕ)
    (slots : (Σ i, Fin (width i)) ≃ Fin (k * n)) :
    MultilinearMap Qbar (fun _ : Fin k => MatrixTensor Qbar 2 n) Qbar :=
  let linear := (intervalTraceLinear width slots).comp (regroup Qbar MatrixEnd₂ k n).symm.toLinearMap
  linear.compMultilinearMap (PiTensorProduct.tprod Qbar)

/-- On pure tensor rows the interval trace form evaluates the ordered
products of the matrices that have reached its blocks. -/
theorem intervalTraceForm_tprod {m k n : ℕ} (width : Fin m → ℕ)
    (slots : (Σ i, Fin (width i)) ≃ Fin (k * n)) (A : Fin k → Fin n → MatrixEnd₂) :
    intervalTraceForm width slots (fun i => PiTensorProduct.tprod Qbar (A i)) =
      ∏ i, 2 * LinearMap.trace Qbar (Fin 2 → Qbar)
        (List.ofFn fun j => A (finProdFinEquiv.symm (slots ⟨i, j⟩)).1
          (finProdFinEquiv.symm (slots ⟨i, j⟩)).2).prod := by
  let flat (t : Fin (k * n)) := A (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2
  have flatten : (regroup Qbar MatrixEnd₂ k n).symm
      (PiTensorProduct.tprod Qbar (fun i => PiTensorProduct.tprod Qbar (A i))) =
        PiTensorProduct.tprod Qbar flat := by
    apply (regroup Qbar MatrixEnd₂ k n).injective
    simp only [LinearEquiv.apply_symm_apply, regroup_tprod, flat, Equiv.symm_apply_apply]
  simp only [intervalTraceForm, LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, flatten, intervalTraceLinear_tprod, flat]

set_option maxHeartbeats 800000 in
/-- The exact trace dictionary for any permutation of the wires and any
partition into nonempty ordered intervals. The source slots convert the
ordered matrix factors to the canonical boundary order of the gadget. -/
theorem intervalClosure_eq_traceForm (F : Signature Qbar 4)
    (balanced : ∀ a, kleinLettering.coefficient F a ≠ 0 → totalKleinDegree a = 0)
    {k m : ℕ} (width : Fin m → ℕ) (positive : ∀ i, 0 < width i)
    (cover : (∑ i, width i) = totalArity (fun _ : Fin k => F))
    (p : Equiv.Perm (Fin (totalArity (fun _ : Fin k => F)))) :
    let sig := fun _ : Fin k => F
    let sourceSlots := reversedStripSlots (fun _ : Fin k => F.arity)
    let sinkSlots := (@finSigmaFinEquiv m width).trans (finCongr cover)
    let rectangle : (Σ _ : Fin k, Fin F.arity) ≃ Fin (k * F.arity) :=
      (Equiv.sigmaEquivProd _ _).trans finProdFinEquiv
    let slots := sinkSlots.trans (p.symm.trans (sourceSlots.symm.trans rectangle))
    pairingMap (corollaStrip sig) ((corollaStrip (fun i => equality Qbar 4 (width i))).castPortCount cover)
        (twistedRoute p) = intervalTraceForm width slots (fun _ => flatTensor F) := by
  let sig := fun _ : Fin k => F
  let w := totalArity sig
  let source := corollaStrip sig
  let sink := (corollaStrip (fun i => equality Qbar 4 (width i))).castPortCount cover
  let sourceSlots := reversedStripSlots (fun _ : Fin k => F.arity)
  let sinkSlots := (@finSigmaFinEquiv m width).trans (finCongr cover)
  let rectangle : (Σ _ : Fin k, Fin F.arity) ≃ Fin (k * F.arity) :=
    (Equiv.sigmaEquivProd _ _).trans finProdFinEquiv
  let wire := sourceSlots.trans p
  let slots := sinkSlots.trans (wire.symm.trans rectangle)
  let readArray : FourTuple w ≃ (Fin k → FourTuple F.arity) :=
    (Equiv.arrowCongr wire.symm (Equiv.refl (Fin 4))).trans
      (Equiv.piCurry fun (_ : Fin k) (_ : Fin F.arity) => Fin 4)
  let A (a : FourTuple F.arity) := PiTensorProduct.tprod Qbar fun i => pauliBasis (a i)
  let factor (a : FourTuple F.arity) := kleinLettering.coefficient F a * twistPhase a
  have sourceTerm (a : FourTuple w) :
      ((∑ x, source.evaluate (x ∘ Fin.revPerm) * dualProduct (a ∘ p) x) * twistPhase (a ∘ p)) =
        ∏ i, factor (readArray a i) := signedSourceCoefficient sig (a ∘ p) (fun _ => balanced)
  have readWire (a : FourTuple w) (i : Fin m) (j : Fin (width i)) :
      readArray a (finProdFinEquiv.symm (slots ⟨i, j⟩)).1 (finProdFinEquiv.symm (slots ⟨i, j⟩)).2 =
        (a ∘ Fin.cast cover) (finSigmaFinEquiv ⟨i, j⟩) := by
    have index (x : Fin (k * F.arity)) :
        (⟨(finProdFinEquiv.symm x).1, (finProdFinEquiv.symm x).2⟩ : Σ _ : Fin k, Fin F.arity) = rectangle.symm x := rfl
    change a (wire ⟨(finProdFinEquiv.symm (slots ⟨i, j⟩)).1,
      (finProdFinEquiv.symm (slots ⟨i, j⟩)).2⟩) = a (sinkSlots ⟨i, j⟩)
    simp only [index, slots, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  have sinkTerm (a : FourTuple w) :
      (∑ x, sink.evaluate x * characterProduct a x) * twistPhase a =
        intervalTraceForm width slots (fun i => A (readArray a i)) := by
    rw [signedSink_cast _ cover, signedSinkMoment width positive, intervalTraceForm_tprod]
    apply Finset.prod_congr rfl
    intro i _
    let word : FourTuple (width i) := fun j => (a ∘ Fin.cast cover) (finSigmaFinEquiv ⟨i, j⟩)
    have letters : (fun j => pauliBasis (readArray a (finProdFinEquiv.symm (slots ⟨i, j⟩)).1
        (finProdFinEquiv.symm (slots ⟨i, j⟩)).2)) = fun j => pauliBasis (word j) :=
      funext fun j => congrArg pauliBasis (readWire a i j)
    change (if totalKleinDegree word = 0 then 4 * twistPhase word else 0) = _
    rw [letters, trace_pauliBasis_word]
    split_ifs <;> ring
  change pairingMap source sink (twistedRoute p) = intervalTraceForm width slots (fun _ => flatTensor F)
  rw [pairingMap_twisted]
  rw [show (fun _ : Fin k => flatTensor F) = fun _ => ∑ a, factor a • A a from
    funext fun _ => flatTensor_expansion F, MultilinearMap.map_sum]
  apply Fintype.sum_equiv readArray
  intro a
  rw [sourceTerm a, sinkTerm a, MultilinearMap.map_smul_univ, smul_eq_mul]

/-- The interval trace form obtained by listing the permutation cycles,
putting each cycle into an interval in its forward order. -/
noncomputable def cycleIntervalTraceForm {k n : ℕ} (σ : Equiv.Perm (Fin (k * n))) :
    MultilinearMap Qbar (fun _ : Fin k => MatrixTensor Qbar 2 n) Qbar :=
  let e := (Fintype.equivFin (TraceCycle σ)).symm
  let width (i : Fin (Fintype.card (TraceCycle σ))) := cycleWidth (e i)
  let slots : (Σ i, Fin (width i)) ≃ Fin (k * n) := (Equiv.sigmaCongrLeft e).trans (cycleSlots σ)
  intervalTraceForm width slots

/-- Each interval contributes one factor of two to the ordinary grouped trace. -/
theorem cycleIntervalTraceForm_eq_scaled_groupedTrace {k n : ℕ} (σ : Equiv.Perm (Fin (k * n)))
    (Y : Fin k → MatrixTensor Qbar 2 n) :
    cycleIntervalTraceForm σ Y = (2 : Qbar) ^ Fintype.card (TraceCycle σ) *
      groupedTrace (n := 2) Qbar σ⁻¹ Y := by
  let m := Fintype.card (TraceCycle σ)
  let e := (Fintype.equivFin (TraceCycle σ)).symm
  let width (i : Fin m) := cycleWidth (e i)
  let slots : (Σ i, Fin (width i)) ≃ Fin (k * n) := (Equiv.sigmaCongrLeft e).trans (cycleSlots σ)
  have scale : intervalTraceLinear width slots = (2 : Qbar)^m • permutationTrace (n := 2) Qbar σ⁻¹ := by
    apply PiTensorProduct.ext
    ext A
    change intervalTraceLinear width slots (PiTensorProduct.tprod Qbar A) =
      ((2 : Qbar)^m • permutationTrace (n := 2) Qbar σ⁻¹) (PiTensorProduct.tprod Qbar A)
    rw [intervalTraceLinear_tprod, LinearMap.smul_apply, smul_eq_mul, permutationTrace_inverse_cycles]
    let trace (c : TraceCycle σ) := LinearMap.trace Qbar (Fin 2 → Qbar)
      (List.ofFn fun j => A (cycleSlots σ ⟨c, j⟩)).prod
    change (∏ i : Fin m, 2 * trace (e i)) = (2 : Qbar)^m * ∏ c, trace c
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, e.prod_comp]
  simp only [cycleIntervalTraceForm, intervalTraceForm, LinearMap.compMultilinearMap_apply,
    LinearMap.comp_apply, LinearEquiv.coe_coe, groupedTrace]
  rw [show _ = _ from scale, LinearMap.smul_apply, smul_eq_mul]

/-- The uniform trace-form expansion of a homogeneous conjugation invariant.
The traces use the paper's normalization of twice the trace in each interval. -/
theorem homogeneousInvariant_eq_sum_intervalTraceForms {k n : ℕ} {ι : Type}
    (basis : Module.Basis ι Qbar (MatrixTensor Qbar 2 n)) (P : MvPolynomial ι Qbar) (hp : P.IsHomogeneous k)
    (invariant : ∀ (g : GL (Fin 2) Qbar) (Y : MatrixTensor Qbar 2 n),
      MvPolynomial.eval (basis.repr (conjugateTensor Qbar n g Y)) P = MvPolynomial.eval (basis.repr Y) P) :
    ∃ c : Equiv.Perm (Fin (k * n)) → Qbar, ∀ Y : MatrixTensor Qbar 2 n,
      MvPolynomial.eval (basis.repr Y) P = ∑ σ, c σ * cycleIntervalTraceForm σ (fun _ => Y) := by
  obtain ⟨c, expression⟩ := homogeneousInvariant_eq_sum_groupedTrace Qbar basis P hp invariant
  let e : Equiv.Perm (Fin (k * n)) ≃ Equiv.Perm (Fin (k * n)) := ⟨Inv.inv, Inv.inv, inv_inv, inv_inv⟩
  refine ⟨fun σ => c σ⁻¹ / (2 : Qbar)^Fintype.card (TraceCycle σ), fun Y => ?_⟩
  rw [expression]
  apply Fintype.sum_equiv e
  intro σ
  change c σ * groupedTrace Qbar σ (fun _ => Y) =
    c (σ⁻¹)⁻¹ / (2 : Qbar)^Fintype.card (TraceCycle σ⁻¹) * cycleIntervalTraceForm σ⁻¹ (fun _ => Y)
  rw [cycleIntervalTraceForm_eq_scaled_groupedTrace, inv_inv, ← mul_assoc,
    div_mul_cancel₀ _ (pow_ne_zero _ (by norm_num : (2 : Qbar) ≠ 0))]

set_option maxHeartbeats 800000 in
/-- A nonzero permutation trace of a balanced tensor is preserved by some
planar equality wiring on the strip of tensor copies. -/
theorem exists_traceWiring (F : Signature Qbar 4)
    (balanced : ∀ a, kleinLettering.coefficient F a ≠ 0 → totalKleinDegree a = 0)
    {k : ℕ} (σ : Equiv.Perm (Fin (k * F.arity)))
    (nonzero : TraceInvariants.groupedTrace (n := 2) Qbar σ⁻¹ (fun _ => flatTensor F) ≠ 0) :
    let sig := fun _ : Fin k => F
    ∃ sink : OrderedGadget Qbar 4 (totalArity sig), sink.IsComponentwiseOuterPlane ∧
      (∀ E ∈ vertexContents sink, E = equality Qbar 4 E.arity) ∧
      ∃ wire : Wiring 4 (totalArity sig), EqualityWiring 4 wire ∧
        (closeWith (corollaStrip sig) sink wire).evaluate Fin.elim0 ≠ 0 := by
  let sig := fun _ : Fin k => F
  let w := totalArity sig
  let C := TraceCycle σ
  let m := Fintype.card C
  let e : C ≃ Fin m := Fintype.equivFin C
  let width (i : Fin m) := cycleWidth (e.symm i)
  let sinkSig (i : Fin m) := equality Qbar 4 (width i)
  let sourceSlots := reversedStripSlots (fun _ : Fin k => F.arity)
  let rowSlots : (Σ _ : Fin k, Fin F.arity) ≃ Fin (k * F.arity) :=
    (Equiv.sigmaEquivProd _ _).trans finProdFinEquiv
  let traceSlots : (Σ i : Fin m, Fin (width i)) ≃ Fin (k * F.arity) :=
    (Equiv.sigmaCongrLeft e.symm).trans (cycleSlots σ)
  have wEq : (∑ i, width i) = w := by
    have traceCard := Fintype.card_congr traceSlots
    simpa [w, sig, totalArity] using traceCard
  let sinkSlots : (Σ i : Fin m, Fin (width i)) ≃ Fin w :=
    (@finSigmaFinEquiv m width).trans (finCongr wEq)
  let wiringSlots := rowSlots.trans (traceSlots.symm.trans sinkSlots)
  let p := sourceSlots.symm.trans wiringSlots
  let sink := (corollaStrip sinkSig).castPortCount wEq
  have rightSlots : sinkSlots.trans (p.symm.trans (sourceSlots.symm.trans rowSlots)) = traceSlots := by
    ext a
    simp [p, wiringSlots]
  have pairing := intervalClosure_eq_traceForm F balanced width (fun i => cycleWidth_pos (e.symm i)) wEq p
  change pairingMap (corollaStrip sig) sink (twistedRoute p) =
    intervalTraceForm width (sinkSlots.trans (p.symm.trans (sourceSlots.symm.trans rowSlots)))
      (fun _ => flatTensor F) at pairing
  rw [rightSlots] at pairing
  change pairingMap (corollaStrip sig) sink (twistedRoute p) =
    cycleIntervalTraceForm σ (fun _ => flatTensor F) at pairing
  rw [cycleIntervalTraceForm_eq_scaled_groupedTrace] at pairing
  have pairingNonzero : pairingMap (corollaStrip sig) sink (twistedRoute p) ≠ 0 :=
    pairing.trans_ne (mul_ne_zero (pow_ne_zero _ (by norm_num)) nonzero)
  obtain ⟨wire, hw, value⟩ := exists_nonzero_wiringClosure _ _ (twistedRoute_mem_wiringSpan p) pairingNonzero
  refine ⟨sink, castPortCount_isComponentwiseOuterPlane _ _ (corollaStrip_planar sinkSig), ?_, wire, hw, value⟩
  intro E hE
  rw [vertexContents_cast, corollaStrip_contents] at hE
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hE
  rfl

end Undec.SingleConstraint
