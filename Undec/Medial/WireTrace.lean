module

public import Undec.Medial.WireContraction
public import Undec.Medial.PairedBoundary

/-! Close the two adjacent pairs of an inverse-wire loop cap. -/

@[expose] public section

namespace Undec.Medial

open scoped BigOperators Matrix

private def traceIndices (q : ℕ) :
    (Fin 2 → Fin q) × (Fin 2 → Fin q) ≃ (Fin 2 → Fin q) × (Fin 2 → Fin q) where
  toFun az := (![az.1 0, az.2 0], ![az.1 1, az.2 1])
  invFun st := (![st.1 0, st.2 0], ![st.1 1, st.2 1])
  left_inv _ := by apply Prod.ext <;> funext i <;> fin_cases i <;> rfl
  right_inv _ := by apply Prod.ext <;> funext i <;> fin_cases i <;> rfl

private theorem inverseLoopTensor_trace {K : Type} [Field K] {q : ℕ}
    (B : Matrix (Fin q) (Fin q) K) (symmetric : B.transpose = B) (invertible : IsUnit B.det)
    (factor : K) :
    (∑ s : Fin 2 → Fin q, (∑ t : Fin 2 → Fin q,
      factor * (inverseLoopTensor B).table (Fin.append s t) * B (t 1) (t 0)) * B (s 1) (s 0)) =
      factor * ((q : K) * ((q : K) + 1)) := by
  let F : (Fin 4 → Fin q) → K := (inverseLoopTensor B).table
  let f (s t : Fin 2 → Fin q) := factor * F (Fin.append s t) * B (t 1) (t 0) * B (s 1) (s 0)
  let ordinary := (loopTensor (K := K) (fun (i j : Fin q) => if i = j then 1 else 0)).table
  have sym (x y : Fin q) : B x y = B y x := congrFun (congrFun symmetric y) x
  calc
    _ = ∑ st : (Fin 2 → Fin q) × (Fin 2 → Fin q), f st.1 st.2 := by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun s _ => Finset.sum_mul _ _ _
    _ = ∑ az : (Fin 2 → Fin q) × (Fin 2 → Fin q),
        f (traceIndices q az).1 (traceIndices q az).2 :=
      (Equiv.sum_comp (traceIndices q) (fun st => f st.1 st.2)).symm
    _ = factor * ∑ a : Fin 2 → Fin q, ∑ z : Fin 2 → Fin q,
        F (interleave a z) * ∏ i : Fin 2, B (a i) (z i) := by
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      have input : Fin.append ![a 0,z 0] ![a 1,z 1] = interleave a z := by
        funext i
        fin_cases i <;> rfl
      change factor * F (Fin.append ![a 0,z 0] ![a 1,z 1]) * B (z 1) (a 1) * B (z 0) (a 0) = _
      rw [input, Fin.prod_univ_two, sym (z 1) (a 1), sym (z 0) (a 0)]
      ac_rfl
    _ = factor * ∑ a : Fin 2 → Fin q, ordinary (interleave a a) := by
      apply congrArg (factor * ·)
      exact Finset.sum_congr rfl fun a _ => loopTensor_contract_inverse B symmetric invertible a a
    _ = _ := by
      apply congrArg (factor * ·)
      rw [← Equiv.sum_comp (finTwoArrowEquiv (Fin q)).symm, Fintype.sum_prod_type,
        ← Network.EqualitySelectorClosure.payload_trace (K := K) q]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      have input : interleave ![x,y] ![x,y] = Fin.append (m := 2) (n := 2) (fun _ => x) (fun _ => y) := by
        funext i
        fin_cases i <;> rfl
      exact (congrArg ordinary input).trans (Paired.equalityPayload_eq _)

/-- The closed code is the original cap with two structural vertices
attached, and its value is the original scalar times `q(q+1)`. -/
theorem closeInverseLoop {K : Type} [Field K] {q : ℕ} {p : Palette K q} {c : Code}
    (B : Matrix (Fin q) (Fin q) K) (symmetric : B.transpose = B) (invertible : IsUnit B.det)
    (j : Fin p.right.length) (hj : p.right.get j = matrixWire B) (factor : K)
    (cap : c.Realizes p (fun a => factor * (inverseLoopTensor B).table a)) :
    let t := (c.closeBoundaryTail 2 j.val).closeBoundaryTail 0 j.val
    t.IsNetwork p ∧ holant p t = factor * ((q : K) * ((q : K) + 1)) := by
  let W : (Fin 2 → Fin q) → K := (matrixWire B).table
  have h₂ := cap.close (n := 2) j W hj
  have h₀ := h₂.close (n := 0) j W hj
  obtain ⟨network, value⟩ := h₀.closed
  refine ⟨network, value.trans ?_⟩
  have empty (s : Fin 2 → Fin q) : Fin.append (Fin.elim0 : Fin 0 → Fin q) s = s := by
    funext i
    fin_cases i <;> rfl
  simp only [empty]
  exact inverseLoopTensor_trace B symmetric invertible factor

end Undec.Medial
