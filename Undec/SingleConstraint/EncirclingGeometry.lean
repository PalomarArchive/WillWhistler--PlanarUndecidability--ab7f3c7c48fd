module

public import Undec.SingleConstraint.ExteriorPair
public import Undec.SingleConstraint.TwistedRouting

/-! Routing one auxiliary wire around a strip of external ports. -/

@[expose] public section

namespace Undec.SingleConstraint

open Undec.Core.Holant.Diagram
open Undec.Core.Holant.Diagram.OrderedGadget
open scoped BigOperators

set_option allowUnsafeReducibility true in
attribute [local reducible] equality

private noncomputable def auxiliarySource {q w : ℕ} (G : OrderedGadget Qbar q w) :
    OrderedGadget Qbar q (1 + (w + 1)) :=
  ((vertexCorolla (equality Qbar q 2)).juxtapose G).castPortCount (show 2 + w = 1 + (w + 1) by omega)

private theorem auxiliarySource_value {q w : ℕ} (G : OrderedGadget Qbar q w)
    (middle : Fin (w + 1) → Fin q) (aux : Fin q) :
    (auxiliarySource G).evaluate (rectangularOperatorAssignment 1 (w + 1) middle (fun _ => aux)) =
      (if middle (Fin.last w) = aux then 1 else 0) * G.evaluate ((middle ∘ Fin.castSucc) ∘ Fin.revPerm) := by
  rw [auxiliarySource, evaluate_castPortCount, evaluate_juxtapose, evaluate_vertexCorolla]
  congr 1
  · have hin : 2 + w = 1 + (w + 1) := by omega
    have assign : (fun i : Fin 2 => rectangularOperatorAssignment 1 (w + 1) middle (fun _ => aux)
          (Fin.cast hin (Fin.castAdd w (Fin.rev i)))) = ![middle (Fin.last w), aux] := by
      funext i
      fin_cases i
      · change rectangularOperatorAssignment 1 (w + 1) middle (fun _ => aux)
          (Fin.cast hin (Fin.castAdd w (Fin.rev (0 : Fin 2)))) = middle (Fin.last w)
        have pos : Fin.cast hin (Fin.castAdd w (Fin.rev (0 : Fin 2))) =
            Fin.natAdd 1 (Fin.revPerm (Fin.last w)) := by
          apply Fin.ext
          simp [Fin.revPerm]
        rw [pos, rectangularOperatorAssignment_row]
      · change rectangularOperatorAssignment 1 (w + 1) middle (fun _ => aux)
          (Fin.cast hin (Fin.castAdd w (Fin.rev (1 : Fin 2)))) = aux
        have pos : Fin.cast hin (Fin.castAdd w (Fin.rev (1 : Fin 2))) = Fin.castAdd (w + 1) (0 : Fin 1) := rfl
        rw [pos, rectangularOperatorAssignment_column]
    change (equality Qbar q 2).table (fun i => rectangularOperatorAssignment 1 (w + 1) middle
      (fun _ => aux) (Fin.cast hin (Fin.castAdd w (Fin.rev i)))) = _
    rw [assign]
    simp [Fin.forall_fin_two, eq_comm]
  · congr 1
    funext j
    have pos : Fin.cast (by omega) (Fin.natAdd 2 j) =
        Fin.natAdd 1 (Fin.revPerm (Fin.castSucc (Fin.revPerm j))) := by
      apply Fin.ext
      simp only [Fin.val_cast, Fin.val_natAdd, Fin.revPerm_apply, Fin.val_rev, Fin.val_castSucc]
      have := j.isLt
      omega
    change rectangularOperatorAssignment 1 (w + 1) middle (fun _ => aux) (Fin.cast (by omega) (Fin.natAdd 2 j)) = _
    rw [pos, rectangularOperatorAssignment_row]
    rfl

private theorem exteriorAssignment_rectangular {q w : ℕ} (x : Fin w → Fin q) (aux : Fin q) :
    (exteriorAssignment x aux ∘ Fin.cast (show 1 + (w + 1) = w + 2 by omega)) =
      rectangularOperatorAssignment 1 (w + 1) (Fin.cons (α := fun _ => Fin q) aux (x ∘ Fin.revPerm))
        (fun _ => aux) := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · fin_cases i
    rw [rectangularOperatorAssignment_column]
    rfl
  · rw [show Fin.natAdd 1 i = Fin.natAdd 1 (Fin.revPerm (Fin.revPerm i)) by simp,
      rectangularOperatorAssignment_row]
    simp only [Function.comp_apply, Fin.revPerm_apply, Fin.rev_rev]
    have castPosition : Fin.cast (show 1 + (w + 1) = w + 2 by omega) (Fin.natAdd 1 i) = i.succ := by
      apply Fin.ext
      simp only [Fin.val_cast, Fin.val_natAdd, Fin.val_succ]
      omega
    rw [castPosition]
    change Fin.snoc (α := fun _ => Fin q) x aux i =
      Fin.cons (α := fun _ => Fin q) aux (x ∘ Fin.revPerm) (Fin.revPerm i)
    refine Fin.lastCases ?_ (fun t => ?_) i
    · simp [Fin.revPerm]
    · have position : Fin.revPerm t.castSucc = (Fin.revPerm t).succ := by
        apply Fin.ext
        simp only [Fin.revPerm_apply, Fin.val_rev, Fin.val_castSucc, Fin.val_succ]
        omega
      rw [position, Fin.cons_succ, Fin.snoc_castSucc]
      simp

/-- Close the auxiliary ends after a wiring of one more wire than the
number of original boundary ports. -/
@[no_expose] noncomputable def surroundWith {q w : ℕ} (G : OrderedGadget Qbar q w) (W : Wiring q (w + 1)) :
    OrderedGadget Qbar q w :=
  closeExteriorPair (((auxiliarySource G).rectangularVerticalCompose W).castPortCount (by omega))

theorem surroundWith_planar_all {q w : ℕ} (G : OrderedGadget Qbar q w) (W : Wiring q (w + 1))
    (hg : G.IsComponentwiseOuterPlane) (hw : W.IsComponentwiseOuterPlane) :
    (surroundWith G W).IsComponentwiseOuterPlane := by
  apply closeExteriorPair_planar_all
  apply castPortCount_isComponentwiseOuterPlane
  apply rectangularVerticalCompose_isComponentwiseOuterPlane _ _ _ hw
  apply castPortCount_isComponentwiseOuterPlane
  exact juxtapose_isComponentwiseOuterPlane _ _ (vertexCorolla_planar _) hg

/-- The original positive-width interface for the encircling construction. -/
theorem surroundWith_planar {q w : ℕ} (G : OrderedGadget Qbar q w) (W : Wiring q (w + 1))
    (hg : G.IsComponentwiseOuterPlane) (hw : W.IsComponentwiseOuterPlane) (_positive : 0 < w) :
    (surroundWith G W).IsComponentwiseOuterPlane :=
  surroundWith_planar_all G W hg hw

/-- The auxiliary closure uses only the supplied drawing shapes. -/
theorem surroundWith_shape {q w : ℕ} {G G' : OrderedGadget Qbar q w} (same : G.shape = G'.shape)
    (W : Wiring q (w + 1)) : (surroundWith G W).shape = (surroundWith G' W).shape := by
  unfold surroundWith
  apply closeExteriorPair_shape_congr
  simp only [castPortCount_shape]
  apply rectangularVerticalCompose_shape_congr _ rfl
  simp only [auxiliarySource, castPortCount_shape]
  change (vertexCorolla (equality Qbar q 2)).shape.disjointUnion G.shape =
    (vertexCorolla (equality Qbar q 2)).shape.disjointUnion G'.shape
  rw [same]

theorem surroundWith_contents {q w : ℕ} (G : OrderedGadget Qbar q w) (W : Wiring q (w + 1)) :
    vertexContents (surroundWith G W) = [equality Qbar q 2] ++ vertexContents G ++ vertexContents W := by
  simp only [surroundWith, closeExteriorPair_contents, vertexContents_cast, vertexContents_rectangular,
    auxiliarySource, vertexContents_juxtapose, vertexContents_corolla, List.append_assoc]

/-- The value of an auxiliary boundary closure is linear in the wiring
matrix. -/
noncomputable def surroundingValue {q w : ℕ} (G : OrderedGadget Qbar q w) :
    RoutingMatrix q (w + 1) →ₗ[Qbar] ((Fin w → Fin q) → Qbar) where
  toFun M x := ∑ aux : Fin q, ∑ middle : (Fin (w + 1) → Fin q),
    ((if middle (Fin.last w) = aux then 1 else 0) * G.evaluate ((middle ∘ Fin.castSucc) ∘ Fin.revPerm)) *
      M (Fin.cons aux (x ∘ Fin.revPerm)) middle
  map_add' M N := by
    funext x
    simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib, Pi.add_apply]
  map_smul' z M := by
    funext x
    simp only [Matrix.smul_apply, RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem surroundWith_evaluate {q w : ℕ} (G : OrderedGadget Qbar q w) (W : Wiring q (w + 1)) (x : Fin w → Fin q) :
    (surroundWith G W).evaluate x = surroundingValue G W.operatorMatrix x := by
  rw [surroundWith, closeExteriorPair_evaluate]
  apply Finset.sum_congr rfl
  intro aux _
  rw [evaluate_castPortCount, exteriorAssignment_rectangular, evaluate_rectangularVerticalCompose_operator]
  simp only [auxiliarySource_value, operatorMatrix_apply]
  rfl

/-- The open contraction in Lemma 9.1(4), in the rectangular input and
output orders used in the statement. -/
theorem surroundingValue_formula {q w : ℕ} (G : OrderedGadget Qbar q w)
    (M : RoutingMatrix q (w + 1)) (x : Fin w → Fin q) :
    surroundingValue G M (x ∘ Fin.revPerm) =
      ∑ y : Fin w → Fin q, ∑ z : Fin q, M (Fin.cons z x) (Fin.snoc y z) * G.evaluate (y ∘ Fin.revPerm) := by
  let split : ((Fin w → Fin q) × Fin q) ≃ (Fin (w + 1) → Fin q) :=
    ⟨fun p => Fin.snoc p.1 p.2, fun r => (r ∘ Fin.castSucc, r (Fin.last w)),
      fun p => Prod.ext
        (show Fin.snoc p.1 p.2 ∘ Fin.castSucc = p.1 from Fin.snoc_comp_castSucc)
        (Fin.snoc_last (α := fun _ => Fin q) p.2 p.1),
      Fin.snoc_init_self⟩
  have twice : (x ∘ Fin.revPerm) ∘ Fin.revPerm = x := by
    funext i
    simp [Function.comp_apply]
  change (∑ aux : Fin q, ∑ middle : Fin (w + 1) → Fin q,
    ((if middle (Fin.last w) = aux then 1 else 0) * G.evaluate ((middle ∘ Fin.castSucc) ∘ Fin.revPerm)) *
      M (Fin.cons aux ((x ∘ Fin.revPerm) ∘ Fin.revPerm)) middle) = _
  rw [twice]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro aux _
  let term (middle : Fin (w + 1) → Fin q) :=
    ((if middle (Fin.last w) = aux then 1 else 0) * G.evaluate ((middle ∘ Fin.castSucc) ∘ Fin.revPerm)) *
      M (Fin.cons aux x) middle
  change (∑ middle, term middle) = _
  rw [← Equiv.sum_comp split term, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro y _
  change (∑ z : Fin q, term (Fin.snoc y z)) = _
  rw [Finset.sum_eq_single aux]
  · have init : Fin.snoc y aux ∘ Fin.castSucc = y := Fin.snoc_comp_castSucc
    simp only [term, Fin.snoc_last, ite_true, one_mul, init]
    exact mul_comm _ _
  · intro z _ diff
    simp [term, diff]
  · simp

end Undec.SingleConstraint
