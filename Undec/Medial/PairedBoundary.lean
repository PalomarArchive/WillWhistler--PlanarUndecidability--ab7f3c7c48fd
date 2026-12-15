module

public import Undec.Network.NonzeroCaps
public import Undec.Network.FirstFamilyWire

/-! Boundary contractions against an involutory paired wire. -/

@[expose] public section

namespace Undec.Medial.Paired

/-- Express the ordinary equality-wire payload in the row compiler's notation. -/
theorem equalityPayload_eq {K : Type} [CommSemiring K] {q : ℕ} (a : Fin 4 → Fin q) :
    (loopTensor (K := K) (fun i j => if i = j then 1 else 0)).table a =
      (Network.EqualitySelectorClosure.payload K q).table a := by
  rw [Network.EqualitySelectorClosure.table_payload]
  change (if a 0 = a 1 then (1 : K) else 0) * (if a 2 = a 3 then 1 else 0) +
    (if a 0 = a 3 then 1 else 0) * (if a 1 = a 2 then 1 else 0) = _
  have indicators (h j : Prop) [Decidable h] [Decidable j] :
      (if h ∧ j then (1 : K) else 0) = (if h then 1 else 0) * (if j then 1 else 0) := by
    by_cases h₁ : h <;> by_cases h₂ : j <;> simp [h₁, h₂]
  rw [indicators, indicators, add_comm]

end Undec.Medial.Paired

namespace Undec.Code.Realizes

open FirstFamily
open scoped BigOperators

private theorem pairingContract {K : Type} [CommSemiring K] {q : ℕ}
    (dual : Fin q → Fin q) (inv : Function.Involutive dual) (F : (Fin 2 → Fin q) → K) :
    (∑ b : Fin 2 → Fin q, F b * (pairing K dual).table (b ∘ Fin.revPerm)) =
      ∑ x : Fin q, F ![x, dual x] := by
  classical
  rw [← Equiv.sum_comp (finTwoArrowEquiv (Fin q)).symm, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  change (∑ y : Fin q, F ![x, y] * (if x = dual y then 1 else 0)) = _
  have matchDual (y : Fin q) : x = dual y ↔ y = dual x := by
    constructor
    · intro h
      rw [h, inv y]
    · intro h
      rw [h, inv x]
  simp only [matchDual, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Close two adjacent ports with a constraint enforcing the involution. -/
theorem closePairing {K : Type} [CommSemiring K] {q n : ℕ} {c : Code} {p : Palette K q}
    {V : (Fin (n + 2) → Fin q) → K} (h : c.Realizes p V) (j : Fin p.right.length)
    {dual : Fin q → Fin q} (inv : Function.Involutive dual) (hj : p.right.get j = pairing K dual) :
    (c.closeBoundaryTail n j.val).Realizes p
      (fun a => ∑ x : Fin q, V (Fin.append a ![x, dual x])) :=
  (h.close j (pairing K dual).table hj).congr fun a => pairingContract dual inv (fun b => V (Fin.append a b))

/-- Closing both ends of the paired payload gives the same nonzero trace as
the ordinary loop, including the projective coefficient of the actual cap. -/
theorem closePairedLoop {K : Type} [Field K] {q : ℕ} {c : Code} {p : Palette K q}
    {dual : Fin q → Fin q} (inv : Function.Involutive dual) (factor : K)
    (h : c.Realizes p (fun a => factor * (payload K dual).table a))
    (j : Fin p.right.length) (hj : p.right.get j = pairing K dual) :
    let t := (c.closeBoundaryTail 2 j.val).closeBoundaryTail 0 j.val
    t.IsNetwork p ∧ holant p t = factor * ((q : K) * ((q : K) + 1)) := by
  have h₂ := h.closePairing (n := 2) j inv hj
  have h₀ := h₂.closePairing (n := 0) j inv hj
  obtain ⟨hn, hv⟩ := h₀.closed
  refine ⟨hn, hv.trans ?_⟩
  simp only [← Finset.mul_sum]
  congr 1
  rw [← Network.EqualitySelectorClosure.payload_trace (K := K) q]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  let a : Fin 4 → Fin q := Fin.append (m := 2) (n := 2) (fun _ => x) (fun _ => y)
  have here : Fin.append (Fin.append (Fin.elim0 : Fin 0 → Fin q) ![x, dual x]) ![y, dual y] =
      ![a 0, dual (a 1), a 2, dual (a 3)] := by
    funext i
    fin_cases i <;> rfl
  rw [here, payload_flip_odd K dual inv]
  exact Medial.Paired.equalityPayload_eq a

end Undec.Code.Realizes
