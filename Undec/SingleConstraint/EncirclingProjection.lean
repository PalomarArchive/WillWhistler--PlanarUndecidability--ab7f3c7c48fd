module

public import Undec.SingleConstraint.EncirclingGeometry

/-! The auxiliary circuit evaluates to projection onto total degree zero. -/

@[expose] public section

namespace Undec.SingleConstraint

open Undec.Core.Holant.Diagram
open scoped BigOperators

private theorem auxRotate {w : ℕ} (a : FourTuple w) (h : Fin 4) :
    Fin.snoc (α := fun _ => Fin 4) a h ∘ (finRotate (w + 1)).symm = Fin.cons h a := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · have pos : (finRotate (w + 1)).symm 0 = Fin.last w := by
      apply (finRotate (w + 1)).injective
      simp
    simp [Function.comp_apply, pos]
  · have pos : (finRotate (w + 1)).symm j.succ = j.castSucc := by
      apply Fin.ext
      rw [coe_finRotate_symm_of_ne_zero (Fin.succ_ne_zero _)]
      simp
    simp [Function.comp_apply, pos]

private theorem auxiliaryPhase {w : ℕ} (a : FourTuple w) (h : Fin 4) :
    twistPhase (Fin.cons h a) * twistPhase (Fin.snoc (α := fun _ => Fin 4) a h) =
      (crossingSign (kleinNumber h) (totalKleinDegree a) : Qbar) := by
  have first : twistPhase (Fin.cons h a) =
      (pauliSign (kleinNumber h) (totalKleinDegree a) : Qbar) * twistPhase a := by
    simp [twistPhase, totalKleinDegree, List.ofFn_succ, tupleSign, Function.comp_def]
  have last : twistPhase (Fin.snoc (α := fun _ => Fin 4) a h) =
      twistPhase a * (pauliSign (totalKleinDegree a) (kleinNumber h) : Qbar) := by
    have words : List.ofFn (kleinNumber ∘ Fin.snoc (α := fun _ => Fin 4) a h) =
        List.ofFn (kleinNumber ∘ a) ++ [kleinNumber h] := by
      rw [List.ofFn_succ_last]
      simp [Function.comp_def]
    unfold twistPhase
    rw [words, tupleSign_append]
    simp [tupleSign, totalKleinDegree]
  rw [first, last]
  calc
    _ = (twistPhase a * twistPhase a) *
        ((pauliSign (kleinNumber h) (totalKleinDegree a) : Qbar) * pauliSign (totalKleinDegree a) (kleinNumber h)) := by ring
    _ = _ := by rw [twistPhase_squared, one_mul, crossingSign_factor, Int.cast_mul]

private theorem crossingSign_sum_integer : ∀ a : Klein,
    (∑ h : Fin 4, crossingSign (kleinNumber h) a) = if a = 0 then 4 else 0 := by decide

private theorem crossingSign_sum (a : Klein) :
    (∑ h : Fin 4, (crossingSign (kleinNumber h) a : Qbar)) = if a = 0 then 4 else 0 := by
  have eq := congrArg (Int.castRingHom Qbar) (crossingSign_sum_integer a)
  simp only [map_sum, apply_ite (Int.castRingHom Qbar), map_ofNat, map_zero] at eq
  exact eq

private theorem character_snoc {w : ℕ} (a : FourTuple w) (h : Fin 4) (x : FourTuple (w + 1)) :
    characterProduct (Fin.snoc (α := fun _ => Fin 4) a h) x =
      characterProduct a (x ∘ Fin.castSucc) * character (kleinNumber h) (x (Fin.last w)) := by
  unfold characterProduct
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.snoc_last, Fin.snoc_castSucc, Function.comp_apply]
  rfl

private theorem character_cons {w : ℕ} (a : FourTuple w) (h x : Fin 4) (states : FourTuple w) :
    characterProduct (Fin.cons h a) (Fin.cons x states) = character (kleinNumber h) x * characterProduct a states := by
  unfold characterProduct
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rfl

/-- Total-degree-zero projection of a tensor, in the unscaled Klein basis. -/
noncomputable def degreeZeroComponent (S : Signature Qbar 4) : Signature Qbar 4 :=
  kleinTensor fun a => if totalKleinDegree a = 0 then kleinLettering.coefficient S a else 0

/-- The clockwise port order as a tensor on the boundary of a strip. -/
noncomputable def reversedBoundary {w : ℕ} (G : OrderedGadget Qbar 4 w) : Signature Qbar 4 :=
  ⟨w, fun x => G.evaluate (x ∘ Fin.revPerm)⟩

set_option allowUnsafeReducibility true in
attribute [local reducible] reversedBoundary

theorem surroundingValue_rotation {w : ℕ} (G : OrderedGadget Qbar 4 w) (x : FourTuple w) :
    surroundingValue G (twistedRoute (finRotate (w + 1))) x =
      4 * (degreeZeroComponent (reversedBoundary G)).table (x ∘ Fin.revPerm) := by
  classical
  let S := reversedBoundary G
  let out := x ∘ Fin.revPerm
  let coefficient := kleinLettering.coefficient S
  let weight (aux h : Fin 4) (a : FourTuple w) := coefficient a * (character (kleinNumber h) aux / 4)
  have pin (aux y : Fin 4) : (if y = aux then (1 : Qbar) else 0) =
      ∑ h : Fin 4, character (kleinNumber h) aux / 4 * character (kleinNumber h) y := by
    have h := kleinLettering.sum_dualLetter_mul_letter aux y
    simp_rw [kleinLettering_dual] at h
    simpa only [eq_comm, kleinLettering] using h.symm
  have input (aux : Fin 4) (middle : FourTuple (w + 1)) :
      (if middle (Fin.last w) = aux then 1 else 0) * S.table (middle ∘ Fin.castSucc) =
        ∑ a : FourTuple w, ∑ h : Fin 4, weight aux h a * characterProduct (Fin.snoc (α := fun _ => Fin 4) a h) middle := by
    rw [pin, kleinLettering.tensor_expansion S (middle ∘ Fin.castSucc), Finset.sum_mul_sum, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro h _
    change _ * (coefficient a * characterProduct a (middle ∘ Fin.castSucc)) = _
    rw [character_snoc]
    unfold weight
    ring
  let T := twistedRoute (finRotate (w + 1))
  have localSum (aux : Fin 4) :
      (∑ middle : FourTuple (w + 1),
        ((if middle (Fin.last w) = aux then 1 else 0) * S.table (middle ∘ Fin.castSucc)) *
          T (Fin.cons aux out) middle) =
        ∑ a : FourTuple w, ((if totalKleinDegree a = 0 then coefficient a else 0) * characterProduct a out) := by
    simp_rw [input aux, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_comm]
    have at_h (h : Fin 4) :
        (∑ middle : FourTuple (w + 1), weight aux h a * characterProduct (Fin.snoc (α := fun _ => Fin 4) a h) middle *
            T (Fin.cons aux out) middle) =
          (coefficient a * characterProduct a out / 4) * (crossingSign (kleinNumber h) (totalKleinDegree a) : Qbar) := by
      calc
        _ = weight aux h a * ∑ middle : FourTuple (w + 1),
            T (Fin.cons aux out) middle * characterProduct (Fin.snoc (α := fun _ => Fin 4) a h) middle := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => by ring
        _ = _ := by
          rw [show T = twistedRoute (finRotate (w + 1)) from rfl, twistedRoute_characterProduct,
            auxRotate, auxiliaryPhase, character_cons]
          have square : character (kleinNumber h) aux * character (kleinNumber h) aux = 1 := by
            rw [← character_add, klein_add_self, character_zero]
          calc
            _ = ((coefficient a * characterProduct a out / 4) * (crossingSign (kleinNumber h) (totalKleinDegree a) : Qbar)) *
                (character (kleinNumber h) aux * character (kleinNumber h) aux) := by dsimp [weight]; ring
            _ = _ := by rw [square, mul_one]
    rw [Finset.sum_congr rfl (fun h _ => at_h h), ← Finset.mul_sum, crossingSign_sum]
    split_ifs <;> ring
  change (∑ aux : Fin 4, ∑ middle : FourTuple (w + 1),
    ((if middle (Fin.last w) = aux then 1 else 0) * S.table (middle ∘ Fin.castSucc)) *
      T (Fin.cons aux out) middle) = _
  simp_rw [localSum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rfl

end Undec.SingleConstraint
