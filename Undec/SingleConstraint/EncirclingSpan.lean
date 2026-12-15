module

public import Undec.SingleConstraint.EncirclingProjection
public import Undec.SingleConstraint.SpanSubstitution
public import Undec.SingleConstraint.Uncrossing

/-! The encircled tensor is a linear combination of planar two-vertex gadgets. -/

@[expose] public section

namespace Undec.SingleConstraint

open Undec.Core.Holant.Diagram
open Undec.Core.Holant.Diagram.OrderedGadget
open scoped BigOperators

set_option allowUnsafeReducibility true in
attribute [local reducible] reversedBoundary kleinTensor encircled degreeZeroComponent Lettering.tile

private theorem coefficient_pair (F : Signature Qbar 4) (a : FourTuple (F.arity + F.arity)) :
    kleinLettering.coefficient
      (reversedBoundary ((vertexCorolla F).juxtapose (vertexCorolla F))) a =
      kleinLettering.coefficient F (a ∘ Fin.castAdd F.arity) *
        kleinLettering.coefficient F (a ∘ Fin.natAdd F.arity) := by
  classical
  let n := F.arity
  have table (x : FourTuple (n + n)) :
      (reversedBoundary ((vertexCorolla F).juxtapose (vertexCorolla F))).table x =
        F.table (x ∘ Fin.castAdd n) * F.table (x ∘ Fin.natAdd n) := by
    change ((vertexCorolla F).juxtapose (vertexCorolla F)).evaluate (x ∘ Fin.revPerm) = _
    rw [evaluate_juxtapose, evaluate_vertexCorolla, evaluate_vertexCorolla, mul_comm]
    congr 1
    · apply congrArg F.table
      funext i
      apply congrArg x
      apply Fin.ext
      simp only [Fin.revPerm_apply, Fin.val_rev, Fin.val_castAdd, Fin.val_natAdd]
      have := i.isLt
      omega
    · apply congrArg F.table
      funext i
      apply congrArg x
      apply Fin.ext
      simp only [Fin.revPerm_apply, Fin.val_rev, Fin.val_castAdd, Fin.val_natAdd]
      have := i.isLt
      omega
  change (∑ x : FourTuple (n + n),
      (reversedBoundary ((vertexCorolla F).juxtapose (vertexCorolla F))).table x * dualProduct a x) =
        (∑ x : FourTuple n, F.table x * dualProduct (a ∘ Fin.castAdd n) x) *
        (∑ x : FourTuple n, F.table x * dualProduct (a ∘ Fin.natAdd n) x)
  let term (x : FourTuple n × FourTuple n) :=
    (F.table x.1 * dualProduct (a ∘ Fin.castAdd n) x.1) *
      (F.table x.2 * dualProduct (a ∘ Fin.natAdd n) x.2)
  rw [Finset.sum_mul_sum]
  calc
    _ = ∑ x : FourTuple n × FourTuple n, term x := by
      refine Fintype.sum_equiv (splitTuple n n) _ term fun x => ?_
      rw [table]
      have parts : dualProduct a x =
          dualProduct (a ∘ Fin.castAdd n) (x ∘ Fin.castAdd n) *
            dualProduct (a ∘ Fin.natAdd n) (x ∘ Fin.natAdd n) :=
        Fin.prod_univ_add _
      rw [parts]
      change _ = (F.table (x ∘ Fin.castAdd n) * dualProduct (a ∘ Fin.castAdd n) (x ∘ Fin.castAdd n)) *
        (F.table (x ∘ Fin.natAdd n) * dualProduct (a ∘ Fin.natAdd n) (x ∘ Fin.natAdd n))
      ring
    _ = _ := Fintype.sum_prod_type term

private theorem degreeZeroComponent_pair (F : Signature Qbar 4) (x : FourTuple (F.arity + F.arity)) :
    (degreeZeroComponent (reversedBoundary ((vertexCorolla F).juxtapose (vertexCorolla F)))).table x =
      (encircled F).table x := by
  classical
  unfold degreeZeroComponent encircled kleinTensor
  apply Finset.sum_congr rfl
  intro a _
  dsimp only
  rw [coefficient_pair, totalKleinDegree_split]
  have degrees (g h : Klein) : g + h = 0 ↔ g = h := by
    constructor
    · intro zero
      exact (add_left_cancel (zero.trans (klein_add_self g).symm)).symm
    · rintro rfl
      exact klein_add_self _
  simp only [degrees]

/-- A single auxiliary wire projects two copies onto total Klein degree zero. -/
theorem encircled_mem_span (F : Signature Qbar 4) (positive : 0 < F.arity) :
    (vertexCorolla (encircled F)).evaluate ∈
      Submodule.span Qbar (pairedGadgetValues F (F.arity + F.arity)) := by
  let G := (vertexCorolla F).juxtapose (vertexCorolla F)
  let w := F.arity + F.arity
  have hg : G.IsComponentwiseOuterPlane :=
    juxtapose_isComponentwiseOuterPlane _ _ (vertexCorolla_planar F) (vertexCorolla_planar F)
  have hw : 0 < w := Nat.add_pos_left positive _
  have routeSpan := twistedRoute_mem_wiringSpan (finRotate (w + 1))
  let M := Submodule.span Qbar (pairedGadgetValues F w)
  have spanMap : (wiringSpan 4 (w + 1)).map (surroundingValue G) ≤ M := by
    rw [wiringSpan, Submodule.map_span]
    apply Submodule.span_mono
    rintro _ ⟨_, ⟨W, wire, rfl⟩, rfl⟩
    refine ⟨surroundWith G W, surroundWith_planar G W hg wire.planar hw,
      equality Qbar 4 2 :: vertexContents W, ?_, ?_, funext (surroundWith_evaluate G W)⟩
    · rw [surroundWith_contents]
      simp only [G, vertexContents_juxtapose, vertexContents_corolla, List.cons_append, List.nil_append]
      exact List.perm_append_comm_assoc [equality Qbar 4 2] [F, F] (vertexContents W)
    · intro E mem
      rcases List.mem_cons.mp mem with rfl | mem
      · rfl
      · exact wire.vertexContents E mem
  have h := spanMap (Submodule.mem_map_of_mem routeSpan)
  have value : surroundingValue G (twistedRoute (finRotate (w + 1))) =
      (4 : Qbar) • (vertexCorolla (encircled F)).evaluate := by
    funext x
    rw [surroundingValue_rotation]
    change 4 * (degreeZeroComponent (reversedBoundary ((vertexCorolla F).juxtapose
      (vertexCorolla F)))).table (x ∘ Fin.revPerm) = _
    rw [degreeZeroComponent_pair F, Pi.smul_apply, smul_eq_mul, evaluate_vertexCorolla]
  rw [value] at h
  have scaled := M.smul_mem (4 : Qbar)⁻¹ h
  have cancel : (4 : Qbar)⁻¹ • (4 : Qbar) • (vertexCorolla (encircled F)).evaluate =
      (vertexCorolla (encircled F)).evaluate := by
    funext x
    change (4 : Qbar)⁻¹ * ((4 : Qbar) * _) = _
    rw [← mul_assoc, inv_mul_cancel₀ (show (4 : Qbar) ≠ 0 by norm_num), one_mul]
  exact cancel ▸ scaled

/-- Four times the total-degree-zero projection of two copies is a fixed
combination of planar two-copy gadgets for every tensor of the given arity. -/
theorem encircling_eq_sum_planar_gadgets (n : ℕ) :
    ∃ (s : ℕ) (codes : Fin s → UniformOpenGadget 4 n 2 (n + n)) (coefficients : Fin s → Qbar),
      ∀ (F : TensorEntries 4 n) (x : FourTuple (n + n)),
        4 * (encircled ⟨n, F⟩).table x = ∑ i, coefficients i * (codes i).eval F x := by
  let G (F : TensorEntries 4 n) :=
    (vertexCorolla (⟨n, F⟩ : Signature Qbar 4)).juxtapose (vertexCorolla ⟨n, F⟩)
  have plane : (G 0).IsComponentwiseOuterPlane :=
    juxtapose_isComponentwiseOuterPlane _ _ (vertexCorolla_planar _) (vertexCorolla_planar _)
  have contents (F : TensorEntries 4 n) : vertexContents (G F) =
      [] ++ List.replicate 2 (⟨n, F⟩ : Signature Qbar 4) ++ [] := by
    simp [G, List.replicate_succ]
  let p := finRotate (n + n + 1)
  obtain ⟨s, codes, coefficients, values⟩ := auxiliary_uncrossing_eq_sum_gadgets G (fun _ => rfl)
    plane [] [] contents (by simp) (twistedRoute_mem_wiringSpan p)
  refine ⟨s, codes, coefficients, fun F x => ?_⟩
  have value := values F x
  rw [← surroundingValue_formula, surroundingValue_rotation] at value
  have reverseTwice : (x ∘ Fin.revPerm) ∘ Fin.revPerm = x := by
    funext i
    simp [Function.comp_apply]
  rw [reverseTwice, degreeZeroComponent_pair ⟨n, F⟩ x] at value
  exact value

end Undec.SingleConstraint
