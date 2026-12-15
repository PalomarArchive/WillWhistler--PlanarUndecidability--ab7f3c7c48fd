module

public import Undec.SingleConstraint.PlanarClosure
public import Undec.SingleConstraint.TwistedRouting

/-! Fourier contraction and the Pauli phases of a row of planar corollas. -/

@[expose] public section

namespace Undec.SingleConstraint

open Undec.Core.Holant.Diagram.OrderedGadget
open scoped BigOperators

set_option allowUnsafeReducibility true in
attribute [local reducible] equality

/-- The boundary positions corresponding to the clockwise ports of the source. -/
def reversedStripSlots {m : ℕ} (width : Fin m → ℕ) :
    (Σ i, Fin (width i)) ≃ Fin (∑ i, width i) :=
  (Equiv.sigmaCongrRight fun _ => Fin.revPerm).trans (finSigmaFinEquiv.trans Fin.revPerm)

/-- Distribute a product over the slots of a strip into its corollas. -/
theorem product_stripSlots {m w : ℕ} {width : Fin m → ℕ}
    (slots : (Σ i, Fin (width i)) ≃ Fin w) (factor : Fin w → Qbar) :
    (∏ p, factor p) = ∏ i, ∏ j, factor (slots ⟨i, j⟩) := by
  exact (slots.prod_comp factor).symm.trans (Fintype.prod_sigma (factor ∘ slots))

/-- Sum a product of local table evaluations over a full boundary assignment. -/
theorem sum_stripSlots {m w : ℕ} {width : Fin m → ℕ}
    (slots : (Σ i, Fin (width i)) ≃ Fin w) (factor : ∀ i, FourTuple (width i) → Qbar) :
    (∑ x : FourTuple w, ∏ i, factor i (fun j => x (slots ⟨i, j⟩))) =
      ∏ i, ∑ x : FourTuple (width i), factor i x := by
  classical
  rw [Fintype.prod_sum]
  let e := (Equiv.arrowCongr slots.symm (Equiv.refl (Fin 4))).trans
    (Equiv.piCurry fun (i : Fin m) (_ : Fin (width i)) => Fin 4)
  exact Fintype.sum_equiv e _ _ fun _ => rfl

private theorem list_ofFn_reverse {α : Type*} {n : ℕ} (a : Fin n → α) :
    List.ofFn (a ∘ Fin.revPerm) = (List.ofFn a).reverse := by
  apply List.ext_getElem
  · simp
  · intro i hi₁ hi₂
    simp only [List.getElem_reverse hi₂, List.getElem_ofFn, List.length_ofFn, Function.comp_apply,
      Fin.revPerm_apply]
    congr 1
    apply Fin.ext
    simp only [Fin.val_rev]
    omega

private theorem degree_reverse {n : ℕ} (a : FourTuple n) :
    totalKleinDegree (a ∘ Fin.revPerm) = totalKleinDegree a := by
  change (List.ofFn ((kleinNumber ∘ a) ∘ Fin.revPerm)).sum = (List.ofFn (kleinNumber ∘ a)).sum
  rw [list_ofFn_reverse, List.sum_reverse]

private noncomputable def selfPhase {n : ℕ} (a : FourTuple n) : Qbar :=
  ∏ i, (pauliSign (kleinNumber (a i)) (kleinNumber (a i)) : Qbar)

private theorem phase_reverse {n : ℕ} (a : FourTuple n) (zero : totalKleinDegree a = 0) :
    twistPhase (a ∘ Fin.revPerm) = twistPhase a * selfPhase a := by
  change (tupleSign (List.ofFn ((kleinNumber ∘ a) ∘ Fin.revPerm)) : Qbar) = _
  rw [list_ofFn_reverse, tupleSign_reverse_of_zero _ zero, Int.cast_mul,
    List.map_ofFn, Fin.prod_ofFn, Int.cast_prod]
  rfl

theorem phase_cast {m n : ℕ} (eq : m = n) (a : FourTuple n) :
    twistPhase (a ∘ Fin.cast eq) = twistPhase a := by
  subst n
  rfl

private theorem degree_cast {m n : ℕ} (eq : m = n) (a : FourTuple n) :
    totalKleinDegree (a ∘ Fin.cast eq) = totalKleinDegree a := by
  subst n
  rfl

/-- If each strip block has zero degree, so has their concatenation, and
the Pauli phase factors as a product of its block phases. -/
theorem stripPhase {m : ℕ} (width : Fin m → ℕ) (a : FourTuple (∑ i, width i))
    (balanced : ∀ i, totalKleinDegree (fun j => a (finSigmaFinEquiv ⟨i, j⟩)) = 0) :
    totalKleinDegree a = 0 ∧
      twistPhase a = ∏ i, twistPhase (fun j => a (finSigmaFinEquiv ⟨i, j⟩)) := by
  induction m with
  | zero =>
    have h : (∑ i, width i) = 0 := by simp
    have adegree := degree_cast h.symm a
    have aphase := phase_cast h.symm a
    rw [← adegree, ← aphase]
    simp [totalKleinDegree, twistPhase, tupleSign]
  | succ m ih =>
    let p := ∑ i : Fin m, width i.castSucc
    let r := width (Fin.last m)
    let h : p + r = ∑ i, width i := (Fin.sum_univ_castSucc width).symm
    let b := a ∘ Fin.cast h
    have front (i : Fin m) :
        (fun j => (b ∘ Fin.castAdd r) (finSigmaFinEquiv (n := width ∘ Fin.castSucc) ⟨i, j⟩)) =
          (fun j => a (finSigmaFinEquiv ⟨i.castSucc, j⟩)) := by
      funext j
      simp only [stripSlot_castSucc, b, Function.comp_apply]
      rfl
    have rear : b ∘ Fin.natAdd p = fun j => a (finSigmaFinEquiv ⟨Fin.last m, j⟩) := by
      funext j
      simp only [stripSlot_last, b, Function.comp_apply]
      rfl
    obtain ⟨hz, hp⟩ := ih (width ∘ Fin.castSucc) (b ∘ Fin.castAdd r)
      (fun i => (congrArg totalKleinDegree (front i)).trans (balanced i.castSucc))
    constructor
    · rw [← degree_cast h a, totalKleinDegree_split]
      change totalKleinDegree (b ∘ Fin.castAdd r) + totalKleinDegree (b ∘ Fin.natAdd p) = 0
      rw [hz, rear, balanced, zero_add]
    · rw [← phase_cast h a, phase_split]
      change twistPhase (b ∘ Fin.castAdd r) * twistPhase (b ∘ Fin.natAdd p) *
        (pauliSign (totalKleinDegree (b ∘ Fin.castAdd r)) (totalKleinDegree (b ∘ Fin.natAdd p)) : Qbar) = _
      rw [hz, pauliSign_zero_left, Int.cast_one, mul_one, rear, hp, Fin.prod_univ_castSucc]
      simp only [front]

/-- Reversing the whole strip and each individual block uses the same
product of local phases, read in their clockwise order. -/
theorem reversedStripPhase {m : ℕ} (width : Fin m → ℕ) (a : FourTuple (∑ i, width i))
    (balanced : ∀ i, totalKleinDegree (fun j => a (reversedStripSlots width ⟨i, j⟩)) = 0) :
    twistPhase a = ∏ i, twistPhase (fun j => a (reversedStripSlots width ⟨i, j⟩)) := by
  let b := a ∘ Fin.revPerm
  let block (i : Fin m) : FourTuple (width i) := fun j => b (finSigmaFinEquiv ⟨i, j⟩)
  have hb (i : Fin m) : totalKleinDegree (block i) = 0 :=
    (degree_reverse (block i)).symm.trans (balanced i)
  obtain ⟨hz, hs⟩ := stripPhase width b hb
  have reverse : b ∘ Fin.revPerm = a := funext fun i => by simp [b]
  calc
    twistPhase a = twistPhase b * selfPhase b := (congrArg twistPhase reverse).symm.trans (phase_reverse b hz)
    _ = ∏ i, twistPhase (block i) * selfPhase (block i) := by
      rw [hs, Finset.prod_mul_distrib]
      congr 1
      exact product_stripSlots finSigmaFinEquiv _
    _ = _ := Finset.prod_congr rfl fun i _ => (phase_reverse (block i) (hb i)).symm

/-- The coefficient sum of the source, expressed as one factor per corolla. -/
theorem sourceCoefficient {m : ℕ} (sig : Fin m → Signature Qbar 4) (a : FourTuple (totalArity sig)) :
    (∑ x : FourTuple (totalArity sig), (corollaStrip sig).evaluate (x ∘ Fin.revPerm) * dualProduct a x) =
      ∏ i, kleinLettering.coefficient (sig i)
        (fun j => a (reversedStripSlots (fun i => (sig i).arity) ⟨i, j⟩)) := by
  classical
  let slots := reversedStripSlots (fun i => (sig i).arity)
  let factor (i : Fin m) (x : FourTuple (sig i).arity) := (sig i).table x *
    dualProduct (fun j => a (slots ⟨i, j⟩)) x
  calc
    _ = ∑ x : FourTuple (totalArity sig), ∏ i, factor i (fun j => x (slots ⟨i, j⟩)) := by
      apply Finset.sum_congr rfl
      intro x _
      have split := product_stripSlots slots (fun j => kleinLettering.dualLetter (a j) (x j))
      rw [evaluate_corollaStrip, dualProduct, split]
      simp only [factor, Finset.prod_mul_distrib]
      rfl
    _ = _ := sum_stripSlots slots factor

private theorem equality_reverse (k : ℕ) (x : FourTuple k) :
    (equality Qbar 4 k).table (x ∘ Fin.revPerm) = (equality Qbar 4 k).table x := by
  classical
  change (if ∀ i j, x (Fin.revPerm i) = x (Fin.revPerm j) then 1 else 0) = _
  have h : (∀ i j, x (Fin.revPerm i) = x (Fin.revPerm j)) ↔ ∀ i j, x i = x j := by
    constructor
    · intro same i j
      simpa using same (Fin.revPerm i) (Fin.revPerm j)
    · intro same i j
      exact same _ _
  simp only [h]

/-- The sink of equality corollas supplies one Fourier moment per block. -/
theorem sinkMoment {m : ℕ} (width : Fin m → ℕ) (positive : ∀ i, 0 < width i)
    (a : FourTuple (∑ i, width i)) :
    (∑ x : FourTuple (∑ i, width i), (corollaStrip (fun i => equality Qbar 4 (width i))).evaluate x *
        characterProduct a x) =
      ∏ i, if totalKleinDegree (fun j => a (finSigmaFinEquiv ⟨i, j⟩)) = 0 then 4 else 0 := by
  classical
  let slots := @finSigmaFinEquiv m width
  let factor (i : Fin m) (x : FourTuple (width i)) := (equality Qbar 4 (width i)).table x *
    characterProduct (fun j => a (slots ⟨i, j⟩)) x
  calc
    _ = ∑ x : FourTuple (∑ i, width i), ∏ i, factor i (fun j => x (slots ⟨i, j⟩)) := by
      apply Finset.sum_congr rfl
      intro x _
      have split := product_stripSlots slots (fun j => kleinLettering.letter (a j) (x j))
      rw [evaluate_corollaStrip, characterProduct, split]
      simp only [factor, Finset.prod_mul_distrib]
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      exact equality_reverse (width i) (fun j => x (slots ⟨i, j⟩))
    _ = _ := by
      rw [sum_stripSlots slots factor]
      apply Finset.prod_congr rfl
      intro i _
      exact equality_kleinFactor (positive i) _

/-- When all nonzero coefficients are balanced, the signed Fourier coefficient
of the source factors over its corollas. -/
theorem signedSourceCoefficient {m : ℕ} (sig : Fin m → Signature Qbar 4)
    (a : FourTuple (totalArity sig))
    (balanced : ∀ i b, kleinLettering.coefficient (sig i) b ≠ 0 → totalKleinDegree b = 0) :
    (∑ x : FourTuple (totalArity sig), (corollaStrip sig).evaluate (x ∘ Fin.revPerm) * dualProduct a x) *
      twistPhase a =
        ∏ i, let b := (fun j => a (reversedStripSlots (fun i => (sig i).arity) ⟨i, j⟩))
             kleinLettering.coefficient (sig i) b * twistPhase b := by
  classical
  rw [sourceCoefficient, Finset.prod_mul_distrib]
  by_cases nonzero : ∀ i, kleinLettering.coefficient (sig i)
      (fun j => a (reversedStripSlots (fun i => (sig i).arity) ⟨i, j⟩)) ≠ 0
  · rw [reversedStripPhase (fun i => (sig i).arity) a (fun i => balanced i _ (nonzero i))]
  · push Not at nonzero
    obtain ⟨i, zero⟩ := nonzero
    rw [Finset.prod_eq_zero (Finset.mem_univ i) zero, zero_mul, zero_mul]

/-- The signed Fourier term of the equality sink splits into cyclic phases. -/
theorem signedSinkMoment {m : ℕ} (width : Fin m → ℕ) (positive : ∀ i, 0 < width i)
    (a : FourTuple (∑ i, width i)) :
    (∑ x : FourTuple (∑ i, width i), (corollaStrip (fun i => equality Qbar 4 (width i))).evaluate x *
        characterProduct a x) * twistPhase a =
      ∏ i, let b : FourTuple (width i) := fun j => a (finSigmaFinEquiv ⟨i, j⟩)
           if totalKleinDegree b = 0 then 4 * twistPhase b else 0 := by
  classical
  rw [sinkMoment width positive]
  by_cases balanced : ∀ i, totalKleinDegree (fun j => a (finSigmaFinEquiv (n := width) ⟨i, j⟩)) = 0
  · simp only [balanced, ite_true]
    rw [(stripPhase width a balanced).2, Finset.prod_mul_distrib]
  · push Not at balanced
    obtain ⟨i, bad⟩ := balanced
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right bad), zero_mul]
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right bad)).symm

end Undec.SingleConstraint
