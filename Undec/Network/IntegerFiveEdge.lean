module

public import Undec.Network.IntegerFiveCubic
public import Undec.Network.CapAttachment

/-! Two cubic constraints give an edge on the three-value block at the
signed Potts point of Theorem 9.20. -/

@[expose] public section

namespace Undec.IntegerFiveValues

open scoped BigOperators

/-- The binary table on the last three values, zero outside that block. -/
def signedEdgeEntry (x : Fin 2 → Fin 5) : ℤ :=
  if 2 ≤ (x 0).val ∧ 2 ≤ (x 1).val then
    if x 0 = x 1 then 6 else -3
  else 0

/-- The two constraints have opposite orders on their two internal wires. -/
abbrev cubicEdgeCode (label : ℕ) : Code :=
  ⟨6, [⟨label, [0, 2, 3]⟩, ⟨label, [1, 5, 4]⟩], [⟨0, [2, 4]⟩, ⟨0, [3, 5]⟩],
    [(0, true), (1, true)]⟩

variable {K : Type} [CommRing K] {p : Palette K 5}

theorem cubicEdgeCode_wellFormed (mode : p.equalities = true) (right : p.right = [])
    (j : Fin p.left.length) (signature : p.left.get j = cubicTensor K) :
    (cubicEdgeCode j.val).WellFormed p := by
  refine ⟨?_, ?_, ?_⟩
  · intro row mem
    change row ∈ [_, _] at mem
    rcases List.mem_cons.mp mem with eq | eq
    · subst row
      exact ⟨j.isLt, (congrArg Signature.arity signature).symm⟩
    · replace eq := List.mem_singleton.mp eq
      subst row
      exact ⟨j.isLt, (congrArg Signature.arity signature).symm⟩
  · intro row mem
    change row ∈ [_, _] at mem
    rcases List.mem_cons.mp mem with eq | eq
    · subst row
      exact Or.inr ⟨mode, (congrArg List.length right).symm, List.cons_ne_nil _ _⟩
    · replace eq := List.mem_singleton.mp eq
      subst row
      exact Or.inr ⟨mode, (congrArg List.length right).symm, List.cons_ne_nil _ _⟩
  · intro e
    exact of_decide_eq_true (by fin_cases e <;> rfl)

private def edgeRotation : Equiv.Perm (Fin 6 × Bool) where
  toFun d := (if d.2 then ![1,0,4,5,2,3] d.1 else ![2,5,3,0,1,4] d.1, d.2)
  invFun d := (if d.2 then ![1,0,4,5,2,3] d.1 else ![3,4,0,2,5,1] d.1, d.2)
  left_inv := by intro ⟨i,b⟩; cases b <;> fin_cases i <;> rfl
  right_inv := by intro ⟨i,b⟩; cases b <;> fin_cases i <;> rfl

private abbrev edgeMap : Core.Holant.Source.MapCode :=
  Core.Holant.Bridge.toMapCode ⟨6, [], []⟩ edgeRotation

private theorem edgeMap_planar : edgeMap.IsPlanar := by
  let rot : Fin 12 → Fin 12 := ![4,3,10,1,6,9,0,11,2,5,8,7]
  let pair : Fin 12 → Fin 12 := ![1,0,3,2,5,4,7,6,9,8,11,10]
  have hrot : (show Fin 12 → Fin 12 from edgeMap.rotation) = rot := by
    funext i
    fin_cases i <;> exact of_decide_eq_true rfl
  have hpair : (show Fin 12 → Fin 12 from edgeMap.pairing) = pair := by
    funext i
    fin_cases i <;> exact of_decide_eq_true rfl
  have tables : edgeMap = ⟨12, rot, pair⟩ := congrArg₂ (Core.Holant.Source.MapCode.mk 12) hrot hpair
  have cert : (⟨12, ![4,3,10,1,6,9,0,11,2,5,8,7], ![1,0,3,2,5,4,7,6,9,8,11,10]⟩ :
      Core.Holant.Source.MapCode).IsPlanar := by decide
  exact tables.symm ▸ cert

theorem cubicEdgeCode_isPlane (mode : p.equalities = true) (right : p.right = [])
    (j : Fin p.left.length) (signature : p.left.get j = cubicTensor K) :
    (cubicEdgeCode j.val).IsPlane := by
  let c := cubicEdgeCode j.val
  let h := cubicEdgeCode_wellFormed mode right j signature
  have matching : RotationMatches c edgeRotation := by
    have left (r : Row 6) (mem : r ∈ c.left) : ∀ i : Fin r.ports.length,
        edgeRotation (r.ports.get i, false) = (cyclicNext r.ports i, false) := by
      change r ∈ [_, _] at mem
      rcases List.mem_cons.mp mem with eq | eq
      · subst r
        intro i
        fin_cases i <;> simp [cyclicNext, edgeRotation]
      · replace eq := List.mem_singleton.mp eq
        subst r
        intro i
        fin_cases i <;> simp [cyclicNext, edgeRotation]
    have rightRows (r : Row 6) (mem : r ∈ c.right) : ∀ i : Fin r.ports.length,
        edgeRotation (r.ports.get i, true) = (cyclicNext r.ports i, true) := by
      change r ∈ [_, _] at mem
      rcases List.mem_cons.mp mem with eq | eq
      · subst r
        intro i
        fin_cases i <;> rfl
      · replace eq := List.mem_singleton.mp eq
        subst r
        intro i
        fin_cases i <;> rfl
    refine ⟨left, rightRows, fun i => ?_⟩
    change edgeRotation (cyclicNext ([(0, true), (1, true)] : List (Fin 6 × Bool)) i) =
      ([(0, true), (1, true)] : List (Fin 6 × Bool)).get i
    fin_cases i <;> simp [cyclicNext, edgeRotation]
  refine (c.isPlane_iff_toMapCode h).mpr ?_
  have eq := c.rotationMatches_unique h edgeRotation matching
  change (Core.Holant.Bridge.toMapCode c.toHolant (c.canonicalRotation h)).IsPlanar
  rw [← eq]
  exact edgeMap_planar

/-- Summing the two internal values gives the exact signed interaction. -/
theorem sum_cubicEntry_pair (x : Fin 2 → Fin 5) :
    (∑ z : Fin 2 → Fin 5, cubicEntry ![x 0, z 0, z 1] * cubicEntry ![x 1, z 1, z 0]) =
      signedEdgeEntry x := by
  revert x
  decide

theorem binaryEqualityValue (mode : p.equalities = true) (right : p.right = [])
    {n : ℕ} (s : Fin n → Fin 5) (a b : Fin n) :
    structuralValue p s ⟨0, [a,b]⟩ = if s a = s b then 1 else 0 := by
  have h : (∀ i ∈ [a,b], ∀ j ∈ [a,b], s i = s j) ↔ s a = s b := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨fun h => h a (Or.inl rfl) b (Or.inr rfl), ?_⟩
    intro h i hi j hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> simp [h]
  simp only [structuralValue, mode, right, List.length_nil, and_self, ite_true, h]

theorem cubicRowValue (j : Fin p.left.length) (signature : p.left.get j = cubicTensor K)
    {n : ℕ} (s : Fin n → Fin 5) (a b c : Fin n) :
    rowValue p.left s ⟨j.val, [a,b,c]⟩ = (cubicEntry ![s a, s b, s c] : K) := by
  rw [(⟨n, [], [], []⟩ : Code).rowValue_of_signature p.left ⟨j.val, [a,b,c]⟩ s j
    rfl signature rfl]
  change (cubicEntry (fun i : Fin 3 => s ([a,b,c].get i)) : K) = _
  have input : (fun i : Fin 3 => s ([a,b,c].get i)) = ![s a,s b,s c] := by
    funext i
    fin_cases i <;> rfl
  rw [input]

private def internalAssignment (x z : Fin 2 → Fin 5) : Fin 6 → Fin 5 :=
  ![x 0, x 1, z 0, z 1, z 0, z 1]

private theorem internalAssignment_prop (x z : Fin 2 → Fin 5) :
    (internalAssignment x z 0 = x 0 ∧ internalAssignment x z 1 = x 1) ∧
      (internalAssignment x z 2 = internalAssignment x z 4 ∧
       internalAssignment x z 3 = internalAssignment x z 5) :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

private def internalAssignmentEquiv (x : Fin 2 → Fin 5) :
    (Fin 2 → Fin 5) ≃ {s : Fin 6 → Fin 5 // (s 0 = x 0 ∧ s 1 = x 1) ∧ (s 2 = s 4 ∧ s 3 = s 5)} where
  toFun z := ⟨internalAssignment x z, internalAssignment_prop x z⟩
  invFun s := ![s.val 2, s.val 3]
  left_inv z := by
    funext i
    fin_cases i <;> rfl
  right_inv := by
    rintro ⟨s, ⟨h0,h1⟩, ⟨h2,h3⟩⟩
    apply Subtype.ext
    funext i
    fin_cases i
    · exact h0.symm
    · exact h1.symm
    · rfl
    · rfl
    · exact h2
    · exact h3

/-- The open two-cubic gadget has exactly the signed binary table. -/
theorem cubicEdgeCode_gadgetValue (mode : p.equalities = true) (right : p.right = [])
    (j : Fin p.left.length) (signature : p.left.get j = cubicTensor K) (x : Fin 2 → Fin 5) :
    gadgetValue p (cubicEdgeCode j.val) x = (signedEdgeEntry x : K) := by
  classical
  let f (s : Fin 6 → Fin 5) :=
    (cubicEntry ![s 0, s 2, s 3] : K) * (cubicEntry ![s 1, s 5, s 4] : K)
  let support (s : Fin 6 → Fin 5) := (s 0 = x 0 ∧ s 1 = x 1) ∧ (s 2 = s 4 ∧ s 3 = s 5)
  have boundary (s : Fin 6 → Fin 5) :
      (∀ i : Fin (cubicEdgeCode j.val).legs.length, s ((cubicEdgeCode j.val).legs.get i).1 = x i) ↔
        s 0 = x 0 ∧ s 1 = x 1 := by
    refine ⟨fun h => ⟨h 0, h 1⟩, ?_⟩
    rintro ⟨h0, h1⟩ i
    fin_cases i
    · exact h0
    · exact h1
  have summand (s : Fin 6 → Fin 5) :
      (if ∀ i : Fin (cubicEdgeCode j.val).legs.length, s ((cubicEdgeCode j.val).legs.get i).1 = x i
        then (cubicEdgeCode j.val).weight p s else 0) = if support s then f s else 0 := by
    simp only [boundary, Code.weight, cubicEdgeCode, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, cubicRowValue j signature, binaryEqualityValue mode right]
    by_cases hs : s 0 = x 0 ∧ s 1 = x 1 <;> by_cases h2 : s 2 = s 4 <;> by_cases h3 : s 3 = s 5 <;>
      simp [f, support, hs, h2, h3]
  unfold gadgetValue
  refine (Finset.sum_congr rfl (fun s _ => summand s)).trans ?_
  rw [← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
  rw [← Equiv.sum_comp (internalAssignmentEquiv x) (fun s => f s.val)]
  change (∑ z : Fin 2 → Fin 5, (cubicEntry ![x 0, z 0, z 1] : K) *
    (cubicEntry ![x 1, z 1, z 0] : K)) = (signedEdgeEntry x : K)
  simp only [← Int.cast_mul, ← Int.cast_sum, sum_cubicEntry_pair]

end Undec.IntegerFiveValues
