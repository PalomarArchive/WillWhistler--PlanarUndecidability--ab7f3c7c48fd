module

public import Undec.Medial.RestrictedCables
public import Undec.Network.BipartiteCaps

/-! Cyclic group readings of the binary cable signatures. -/

@[expose] public section

namespace Undec.Lettering

open scoped BigOperators

variable {Γ : Type} {q : ℕ}

private theorem standardProduct (deg : Fin q → Γ) {n : ℕ} (x y : Fin n → Fin q) :
    (∏ i, (standard q deg).letter (x i) (y i)) = if x = y then 1 else 0 := by
  classical
  by_cases h : x = y
  · subst y
    simp
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- The standard lettering's coefficients are the tensor's entries. -/
theorem standard_coefficient (deg : Fin q → Γ) (S : Signature Qbar q) (a : Fin S.arity → Fin q) :
    (standard q deg).coefficient S a = S.table a := by
  classical
  have h := (standard q deg).tensor_expansion S a
  simp_rw [standardProduct deg, mul_ite, mul_one, mul_zero] at h
  simpa using h.symm

/-- Evaluating in point indicators on the structural side selects the specified entry. -/
theorem standard_onLetters (deg : Fin q → Γ) (S : Signature Qbar q) (a : Fin S.arity → Fin q) :
    S.onLetters (fun i => (standard q deg).letter (a i)) = S.table a := by
  classical
  unfold Signature.onLetters
  simp_rw [standardProduct deg, mul_ite, mul_one, mul_zero]
  simp

/-- Both equalities in each loop smoothing pair equal colours. -/
theorem standard_equalityLoop_readsTrivially [Group Γ] (deg : Fin q → Γ)
    (square : ∀ i, deg i ^ 2 = 1) :
    (standard q deg).ConstraintReadsTrivially
      (Medial.loopTensor (fun x y : Fin q => if x = y then 1 else 0)) := by
  intro a supported
  change Fin 4 → Fin q at a
  have entry := (standard_coefficient deg (Medial.loopTensor (fun x y : Fin q => if x = y then 1 else 0)) a) ▸ supported
  change ((if a 0 = a 1 then 1 else 0) * (if a 2 = a 3 then 1 else 0) +
    (if a 0 = a 3 then 1 else 0) * (if a 1 = a 2 then 1 else 0) : Qbar) ≠ 0 at entry
  have shape : (a 0 = a 1 ∧ a 2 = a 3) ∨ (a 0 = a 3 ∧ a 1 = a 2) := by
    by_contra no
    apply entry
    have first : ¬ (a 0 = a 1 ∧ a 2 = a 3) := fun h => no (Or.inl h)
    have second : ¬ (a 0 = a 3 ∧ a 1 = a 2) := fun h => no (Or.inr h)
    have firstTerm : ((if a 0 = a 1 then 1 else 0) * (if a 2 = a 3 then 1 else 0) : Qbar) = 0 := by
      by_cases h : a 0 = a 1
      · simp [h, show a 2 ≠ a 3 from fun eq => first ⟨h, eq⟩]
      · simp [h]
    have secondTerm : ((if a 0 = a 3 then 1 else 0) * (if a 1 = a 2 then 1 else 0) : Qbar) = 0 := by
      by_cases h : a 0 = a 3
      · simp [h, show a 1 ≠ a 2 from fun eq => second ⟨h, eq⟩]
      · simp [h]
    rw [firstTerm, secondTerm, zero_add]
  change deg (a 0) * (deg (a 1) * (deg (a 2) * (deg (a 3) * 1))) = 1
  rw [mul_one]
  rcases shape with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [← h₁, ← h₂, ← pow_two, square, mul_one, ← pow_two, square]
  · rw [← h₁, ← h₂, ← mul_assoc (deg (a 1)), ← pow_two, square, one_mul, ← pow_two, square]

end Undec.Lettering

namespace Undec.Medial.RestrictedCables

open scoped BigOperators

variable {Γ : Type} [Group Γ]

/-- The ordinary degree of the two letters in one cable state. -/
def stateDegree (deg : Fin 2 → Γ) (b : Fin 2) : Γ := deg b * deg b.rev

private def value (side : Bool) (deg : Fin 2 → Γ) {n : ℕ} (a : Fin n → Fin 2) : Γ :=
  (List.ofFn fun i => if side then (deg (a i))⁻¹ else deg (a i)).prod

private theorem value_encoded (side : Bool) (deg : Fin 2 → Γ) {n : ℕ} (a : Fin n → Fin 2) :
    value side deg (encode side a) = value side (stateDegree deg) a := by
  unfold value
  rw [List.ofFn_mul, List.prod_flatten]
  have hindex (i : Fin n) (j : Fin 2) (hj : i.val * 2 + j.val < n * 2) :
      encode side a ⟨i.val * 2 + j.val, hj⟩ = strand (a i) (if side then j.rev else j) := by
    have hi : (⟨i.val * 2 + j.val, hj⟩ : Fin (n * 2)) = finProdFinEquiv (i, j) := by
      apply Fin.ext
      simp [Nat.add_comm, Nat.mul_comm]
    rw [hi]
    simp only [encode, Equiv.symm_apply_apply]
  simp_rw [hindex, List.map_ofFn]
  apply congrArg List.prod
  apply congrArg List.ofFn
  funext i
  cases side <;> simp [List.ofFn_succ, strand, stateDegree, Fin.rev_zero]

/-- Each supported junction entry reads a square of an inverse cable degree. -/
theorem junction_readsTrivially (deg : Fin 2 → Γ) (square : ∀ i, (stateDegree deg i) ^ 2 = 1) :
    (Lettering.standard 2 deg).ReadsTrivially (junction Qbar) := by
  intro a ha
  change Fin (2 * 2) → Fin 2 at a
  have hnz : (junction Qbar).table a ≠ 0 := fun h =>
    ha ((Lettering.standard_onLetters deg (junction Qbar) a).trans h)
  have hc : IsCabled a := by
    by_contra hn
    apply hnz
    change (if IsCabled a then (equality Qbar 2 2).table (decode true a) else 0) = 0
    exact ite_eq_right hn
  let states : Fin 2 → Fin 2 := decode true a
  have hstates : ∀ i j, states i = states j := by
    by_contra hn
    apply hnz
    change (if IsCabled a then (if ∀ i j, states i = states j then 1 else 0) else 0) = 0
    rw [ite_eq_left hc, ite_eq_right hn]
  change value true deg a = 1
  calc
    _ = value true deg (encode true states) := congrArg (value true deg) (encode_decode hc true).symm
    _ = value true (stateDegree deg) states := value_encoded true deg states
    _ = 1 := by
      change ((stateDegree deg (states 0))⁻¹ * ((stateDegree deg (states 1))⁻¹ * 1)) = 1
      rw [mul_one, hstates 1 0, ← pow_two, inv_pow, square, inv_one]

/-- Each selector smoothing reads two paired involutions and then an identical selecting pair. -/
theorem selector_readsTrivially (deg : Fin 2 → Γ) (square : ∀ i, (stateDegree deg i) ^ 2 = 1) :
    (Lettering.standard 2 deg).ConstraintReadsTrivially (selector Qbar) := by
  intro a ha
  change Fin (6 * 2) → Fin 2 at a
  have hnz : (selector Qbar).table a ≠ 0 := fun h =>
    ha ((Lettering.standard_coefficient deg (selector Qbar) a).trans h)
  have hc : IsCabled a := by
    by_contra hn
    apply hnz
    change (if IsCabled a then (logicalSelector Qbar).table (decode false a) else 0) = 0
    exact ite_eq_right hn
  let states : Fin 6 → Fin 2 := decode false a
  have hstates :
      (states 4 = 0 ∧ states 5 = 0 ∧ states 0 = states 3 ∧ states 1 = states 2) ∨
      (states 4 = 1 ∧ states 5 = 1 ∧ states 0 = states 1 ∧ states 2 = states 3) := by
    by_contra hn
    apply hnz
    change (if IsCabled a then (logicalSelector Qbar).table states else 0) = 0
    rw [ite_eq_left hc]
    exact ite_eq_right hn
  change value false deg a = 1
  calc
    _ = value false deg (encode false states) := congrArg (value false deg) (encode_decode hc false).symm
    _ = value false (stateDegree deg) states := value_encoded false deg states
    _ = 1 := by
      let d : Fin 6 → Γ := stateDegree deg ∘ states
      change d 0 * (d 1 * (d 2 * (d 3 * (d 4 * (d 5 * 1))))) = 1
      rcases hstates with ⟨h4, h5, h03, h12⟩ | ⟨h4, h5, h01, h23⟩
      · have hsel : d 4 * d 5 = 1 := by simp [d, h4, h5, ← pow_two, square]
        have h12' : d 1 * d 2 = 1 := by simp [d, ← h12, ← pow_two, square]
        have h03' : d 0 * d 3 = 1 := by simp [d, ← h03, ← pow_two, square]
        rw [mul_one, hsel, mul_one, ← mul_assoc (d 1), h12', one_mul, h03']
      · have hsel : d 4 * d 5 = 1 := by simp [d, h4, h5, ← pow_two, square]
        have h01' : d 0 * d 1 = 1 := by simp [d, ← h01, ← pow_two, square]
        have h23' : d 2 * d 3 = 1 := by simp [d, ← h23, ← pow_two, square]
        rw [mul_one, hsel, mul_one, h23', mul_one, h01']

/-- The cabled loop has the same readings as the ordinary loop on its two cable states. -/
theorem payload_readsTrivially (deg : Fin 2 → Γ) (square : ∀ i, (stateDegree deg i) ^ 2 = 1) :
    (Lettering.standard 2 deg).ConstraintReadsTrivially (payload Qbar) := by
  intro a supported
  change Fin 8 → Fin 2 at a
  have table : (payload Qbar).table a ≠ 0 := (Lettering.standard_coefficient deg (payload Qbar) a) ▸ supported
  have cabled : IsCabled (n := 4) a := by
    by_contra h
    change (if IsCabled (n := 4) a then (logicalPayload Qbar).table (decode (n := 4) false a) else 0) ≠ 0 at table
    exact table (ite_eq_right h)
  let states := decode (n := 4) false a
  have entry : (logicalPayload Qbar).table states ≠ 0 := by
    change (if IsCabled (n := 4) a then (logicalPayload Qbar).table states else 0) ≠ 0 at table
    rwa [ite_eq_left cabled] at table
  change value false deg a = 1
  calc
    _ = value false deg (encode false states) := congrArg (value false deg) (encode_decode cabled false).symm
    _ = value false (stateDegree deg) states := value_encoded false deg states
    _ = 1 := by
      have support : (Lettering.standard 2 (stateDegree deg)).coefficient (logicalPayload Qbar) states ≠ 0 :=
        (Lettering.standard_coefficient _ _ _).symm ▸ entry
      exact Lettering.standard_equalityLoop_readsTrivially (stateDegree deg) square states support

end Undec.Medial.RestrictedCables
