module

public import Undec.Medial.LoopReading
public import Undec.Network.Switch

/-! The two-state cables and selecting tensor for bipartite Holant on two values. -/

@[expose] public section

namespace Undec.Medial.RestrictedCables

open scoped BigOperators

/-- The bit at a strand of the cable in state `01` or `10`. -/
def strand (state position : Fin 2) : Fin 2 := if position = 0 then state else state.rev

/-- Read the physical strands in opposite orders on the two sides of an edge. -/
def port {n : ℕ} (structural : Bool) (i : Fin n) (position : Fin 2) : Fin (n * 2) :=
  finProdFinEquiv (i, if structural then position.rev else position)

/-- The assignment on the two physical strands of every cable. -/
def encode {n : ℕ} (structural : Bool) (a : Fin n → Fin 2) : Fin (n * 2) → Fin 2 := fun j =>
  let (i, position) := finProdFinEquiv.symm j
  strand (a i) (if structural then position.rev else position)

/-- Only complementary pairs encode a cable state. -/
def IsCabled {n : ℕ} (a : Fin (n * 2) → Fin 2) : Prop :=
  ∀ i : Fin n, a (port false i 1) = (a (port false i 0)).rev

instance {n : ℕ} (a : Fin (n * 2) → Fin 2) : Decidable (IsCabled a) :=
  inferInstanceAs (Decidable (∀ i : Fin n, a (port false i 1) = (a (port false i 0)).rev))

/-- The first strand in the orientation of the cable determines its state. -/
def decode {n : ℕ} (structural : Bool) (a : Fin (n * 2) → Fin 2) : Fin n → Fin 2 :=
  fun i => a (port structural i 0)

@[simp] theorem encode_port {n : ℕ} (side : Bool) (a : Fin n → Fin 2) (i : Fin n) (j : Fin 2) :
    encode side a (port side i j) = strand (a i) j := by
  cases side <;> simp [encode, port]

@[simp] theorem decode_encode {n : ℕ} (side : Bool) (a : Fin n → Fin 2) :
    decode side (encode side a) = a := by
  funext i
  rw [decode, encode_port]
  rfl

@[simp] theorem encode_isCabled {n : ℕ} (side : Bool) (a : Fin n → Fin 2) :
    IsCabled (encode side a) := by
  intro i
  cases side
  · simp [strand]
  · have h₁ : port false i 1 = port true i 0 := rfl
    have h₀ : port false i 0 = port true i 1 := rfl
    simp [h₁, h₀, strand]

theorem IsCabled.opposite {n : ℕ} {a : Fin (n * 2) → Fin 2} (ha : IsCabled a)
    (structural : Bool) (i : Fin n) : a (port structural i 1) = (a (port structural i 0)).rev := by
  cases structural
  · exact ha i
  · change a (port false i 0) = (a (port false i 1)).rev
    exact ((Fin.rev_rev _).symm).trans ((congrArg Fin.rev (ha i)).symm)

@[simp] theorem encode_decode {n : ℕ} {a : Fin (n * 2) → Fin 2} (ha : IsCabled a) (side : Bool) :
    encode side (decode side a) = a := by
  funext j
  obtain ⟨⟨i, t⟩, rfl⟩ := finProdFinEquiv.surjective j
  let s := if side then t.rev else t
  have he : port side i s = finProdFinEquiv (i, t) := by cases side <;> simp [port, s]
  rw [← he, encode_port]
  have h (k : Fin 2) : strand (decode side a i) k = a (port side i k) := by
    fin_cases k
    · rfl
    · exact (ha.opposite side i).symm
  exact h s

/-- Compatible physical assignments are in bijection with logical bit assignments. -/
def assignmentEquiv {n : ℕ} (side : Bool) :
    (Fin n → Fin 2) ≃ {a : Fin (n * 2) → Fin 2 // IsCabled a} where
  toFun a := ⟨encode side a, encode_isCabled side a⟩
  invFun a := decode side a.val
  left_inv := decode_encode side
  right_inv a := Subtype.ext (encode_decode a.property side)

/-- A sum supported on the two cable states is the sum over the logical states. -/
theorem sum_decode {K : Type} [AddCommMonoid K] {n : ℕ} (side : Bool) (f : (Fin n → Fin 2) → K) :
    (∑ a : Fin (n * 2) → Fin 2, if IsCabled a then f (decode side a) else 0) =
      ∑ a : Fin n → Fin 2, f a := by
  rw [← Finset.sum_filter]
  calc
    _ = ∑ a : {a : Fin (n * 2) → Fin 2 // IsCabled a}, f (decode side a.val) := by
      apply Finset.sum_subtype
      intro a
      simp
    _ = _ := Equiv.sum_comp (assignmentEquiv side).symm f

/-- A tensor on cables, extended by zero to assignments outside the `01` and `10` states. -/
def physicalTensor {K : Type} [Zero K] (side : Bool) (T : Undec.Signature K 2) :
    Undec.Signature K 2 where
  arity := T.arity * 2
  table a := if IsCabled a then T.table (decode side a) else 0

@[simp] theorem physicalTensor_encode {K : Type} [Zero K] (side : Bool)
    (T : Undec.Signature K 2) (a : Fin T.arity → Fin 2) :
    (physicalTensor side T).table (encode side a) = T.table a := by
  simp [physicalTensor]

/-- The structural equality junction on two oppositely oriented cables. -/
def junction (K : Type) [Zero K] [One K] : Undec.Signature K 2 :=
  physicalTensor true (Undec.equality K 2 2)

/-- One logical site of the loop tensor on two states. -/
def logicalPayload (K : Type) [Semiring K] : Undec.Signature K 2 :=
  Undec.Medial.loopTensor (fun i j => if i = j then 1 else 0)

/-- The loop tensor on four cables. Its entry at four identical states is two. -/
def payload (K : Type) [Semiring K] : Undec.Signature K 2 :=
  physicalTensor false (logicalPayload K)

/-- The last two logical ports choose one of the two loop smoothings. -/
def logicalSelector (K : Type) [Zero K] [One K] : Undec.Signature K 2 where
  arity := 6
  table a := if
      (a 4 = 0 ∧ a 5 = 0 ∧ a 0 = a 3 ∧ a 1 = a 2) ∨
      (a 4 = 1 ∧ a 5 = 1 ∧ a 0 = a 1 ∧ a 2 = a 3) then 1 else 0

/-- The paper's cabled selector, with four data cables and two selecting cables. -/
def selector (K : Type) [Zero K] [One K] : Undec.Signature K 2 :=
  physicalTensor false (logicalSelector K)

/-- The two selector terms are disjoint, giving entries in the prescribed binary alphabet. -/
theorem selector_entries {K : Type} [Zero K] [One K]
    (a : Fin 12 → Fin 2) : (selector K).table a = 0 ∨ (selector K).table a = 1 := by
  unfold selector physicalTensor logicalSelector
  dsimp only
  split_ifs <;> simp

/-- Equal selecting states sum to the two smoothings, with their multiplicities. -/
theorem selector_capping_sum {K : Type} [Semiring K] (a : Fin 4 → Fin 2) :
    (∑ tag : Fin 2, (selector K).table
        (encode false (Fin.append a (fun _ : Fin 2 => tag)))) =
      (payload K).table (encode false a) := by
  simp only [selector, payload, physicalTensor_encode, Fin.sum_univ_two, logicalSelector,
    logicalPayload, Undec.Medial.loopTensor]
  have h0 (t : Fin 2) : (Fin.append a (fun _ : Fin 2 => t)) 0 = a 0 := Fin.append_left a _ 0
  have h1 (t : Fin 2) : (Fin.append a (fun _ : Fin 2 => t)) 1 = a 1 := Fin.append_left a _ 1
  have h2 (t : Fin 2) : (Fin.append a (fun _ : Fin 2 => t)) 2 = a 2 := Fin.append_left a _ 2
  have h3 (t : Fin 2) : (Fin.append a (fun _ : Fin 2 => t)) 3 = a 3 := Fin.append_left a _ 3
  have h4 (t : Fin 2) : (Fin.append a (fun _ : Fin 2 => t)) 4 = t := Fin.append_right a _ 0
  have h5 (t : Fin 2) : (Fin.append a (fun _ : Fin 2 => t)) 5 = t := Fin.append_right a _ 1
  simp only [h0, h1, h2, h3, h4, h5]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  simp only [h01, h01.symm, false_and, true_and, or_false, false_or, and_self]
  have pair (p q : Prop) [Decidable p] [Decidable q] :
      (if p ∧ q then (1 : K) else 0) = (if p then 1 else 0) * (if q then 1 else 0) := by
    by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]
  rw [add_comm]
  exact congrArg₂ (· + ·) (pair _ _) (pair _ _)

end Undec.Medial.RestrictedCables
