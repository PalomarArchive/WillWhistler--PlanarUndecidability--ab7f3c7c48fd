module

public import Undec.Network.CyclicCharacters

/-! A lettering of two cyclic blocks by their Fourier functions. -/

@[expose] public section

namespace Undec.Fourier

variable {m n : ℕ} [NeZero m] [NeZero n]

abbrev Blocks (m n : ℕ) := ZMod m ⊕ ZMod n

/-- Number the points in the first block before the points in the second. -/
def blockNumber (m n : ℕ) [NeZero m] [NeZero n] : Blocks m n ≃ Fin (m + n) :=
  (Equiv.sumCongr (ZMod.finEquiv m).symm (ZMod.finEquiv n).symm).trans finSumFinEquiv

/-- A character extended by zero off its block. -/
noncomputable def blockLetter (r s : Qbar) : Blocks m n → Blocks m n → Qbar
  | .inl a, .inl x => cyclic r a x
  | .inr b, .inr y => cyclic s b y
  | .inl _, .inr _ | .inr _, .inl _ => 0

/-- Negate the index within the same block. -/
def dual : Blocks m n → Blocks m n
  | .inl a => .inl (-a)
  | .inr b => .inr (-b)

omit [NeZero m] [NeZero n] in
theorem dual_involutive : Function.Involutive (dual : Blocks m n → Blocks m n) := by
  intro a
  cases a <;> simp [dual]

def blockSize : Blocks m n → ℕ
  | .inl _ => m
  | .inr _ => n

theorem blockSize_pos (a : Blocks m n) : 0 < blockSize a := by
  cases a
  · exact Nat.pos_of_ne_zero (NeZero.ne m)
  · exact Nat.pos_of_ne_zero (NeZero.ne n)

theorem blockLetter_pairing (r s : Qbar) (hr : IsPrimitiveRoot r m) (hs : IsPrimitiveRoot s n)
    (a b : Blocks m n) :
    (∑ x : Blocks m n, blockLetter r s a x * blockLetter r s b x) =
      if b = dual a then (blockSize a : Qbar) else 0 := by
  classical
  cases a <;> cases b <;>
    simp [Fintype.sum_sum_type, blockLetter, cyclic_orthogonality r hr, cyclic_orthogonality s hs,
      add_eq_zero_iff_eq_neg, dual, blockSize] <;>
    congr 1 <;> exact propext ⟨fun h => by simpa using (congrArg Neg.neg h).symm,
      fun h => by simpa using (congrArg Neg.neg h).symm⟩

theorem blockLetter_independent (r s : Qbar) (hr : IsPrimitiveRoot r m) (hs : IsPrimitiveRoot s n) :
    LinearIndependent Qbar (blockLetter (m := m) (n := n) r s) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro g h a
  have atPoint (x : Blocks m n) : (∑ i : Blocks m n, g i * blockLetter r s i x) = 0 := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using congrFun h x
  have equation : g a * (blockSize a : Qbar) = 0 := by
    calc
      g a * (blockSize a : Qbar) =
          ∑ i : Blocks m n, g i * ∑ x : Blocks m n, blockLetter r s i x * blockLetter r s (dual a) x := by
        simp_rw [blockLetter_pairing r s hr hs, dual_involutive.injective.eq_iff,
          mul_ite, mul_zero]
        rw [Finset.sum_eq_single a]
        · simp
        · intro i _ hi
          simp [Ne.symm hi]
        · simp
      _ = ∑ x : Blocks m n, (∑ i : Blocks m n, g i * blockLetter r s i x) *
          blockLetter r s (dual a) x := by
        simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm
      _ = 0 := by simp [atPoint]
  exact (mul_eq_zero.mp equation).resolve_right (Nat.cast_ne_zero.mpr (blockSize_pos a).ne')

/-- Standard numbering of Fourier letters, with degrees from the two factor maps. -/
noncomputable def lettering {Γ : Type} [Group Γ] (r s : Qbar)
    (hr : IsPrimitiveRoot r m) (hs : IsPrimitiveRoot s n)
    (first : Multiplicative (ZMod m) →* Γ) (second : Multiplicative (ZMod n) →* Γ) :
    Lettering (m + n) Γ where
  letter := fun i x => blockLetter r s ((blockNumber m n).symm i) ((blockNumber m n).symm x)
  independent := by
    let e := blockNumber m n
    have indexed := (blockLetter_independent r s hr hs).comp e.symm e.symm.injective
    let pullback : (Blocks m n → Qbar) ≃ₗ[Qbar] (Fin (m + n) → Qbar) :=
      LinearEquiv.funCongrLeft Qbar Qbar e.symm
    exact indexed.map' pullback.toLinearMap (LinearMap.ker_eq_bot.mpr pullback.injective)
  deg := fun i => ((blockNumber m n).symm i).elim
    (fun a => first (Multiplicative.ofAdd a)) (fun b => second (Multiplicative.ofAdd b))

def leftIndex : Blocks m n → ZMod m := Sum.elim id (fun _ => 0)

def rightIndex : Blocks m n → ZMod n := Sum.elim (fun _ => 0) id

theorem prod_blockLetter_left (r s : Qbar) (hr : r ^ m = 1) (word : List (Blocks m n)) (x : ZMod m) :
    (word.map (fun a => blockLetter r s a (.inl x))).prod =
      if ∀ a ∈ word, a.isLeft then cyclic r (word.map leftIndex).sum x else 0 := by
  induction word with
  | nil => simp
  | cons a word ih =>
    cases a with
    | inl a =>
      have head : (∀ i ∈ (.inl a : Blocks m n) :: word, i.isLeft) ↔
          ∀ i ∈ word, i.isLeft := by
        simp only [List.forall_mem_cons, Sum.isLeft_inl, true_and]
      simp only [List.map_cons, List.prod_cons, ih, List.sum_cons, head]
      change cyclic r a x * _ = if ∀ i ∈ word, i.isLeft then
        cyclic r (a + (word.map leftIndex).sum) x else 0
      rw [cyclic_add_index r hr]
      split_ifs <;> simp
    | inr b => simp [blockLetter]

theorem prod_blockLetter_right (r s : Qbar) (hs : s ^ n = 1) (word : List (Blocks m n)) (x : ZMod n) :
    (word.map (fun a => blockLetter r s a (.inr x))).prod =
      if ∀ a ∈ word, a.isRight then cyclic s (word.map rightIndex).sum x else 0 := by
  induction word with
  | nil => simp
  | cons a word ih =>
    cases a with
    | inl a => simp [blockLetter]
    | inr b =>
      have head : (∀ i ∈ (.inr b : Blocks m n) :: word, i.isRight) ↔
          ∀ i ∈ word, i.isRight := by
        simp only [List.forall_mem_cons, Sum.isRight_inr, true_and]
      simp only [List.map_cons, List.prod_cons, ih, List.sum_cons, head]
      change cyclic s b x * _ = if ∀ i ∈ word, i.isRight then
        cyclic s (b + (word.map rightIndex).sum) x else 0
      rw [cyclic_add_index s hs]
      split_ifs <;> simp

theorem sum_blockLetter_products (r s : Qbar) (hr : IsPrimitiveRoot r m) (hs : IsPrimitiveRoot s n)
    (word : List (Blocks m n)) :
    (∑ x : Blocks m n, (word.map fun i => blockLetter r s i x).prod) =
      (if (∀ a ∈ word, a.isLeft) ∧ (word.map leftIndex).sum = 0 then (m : Qbar) else 0) +
      (if (∀ a ∈ word, a.isRight) ∧ (word.map rightIndex).sum = 0 then (n : Qbar) else 0) := by
  rw [Fintype.sum_sum_type]
  simp_rw [prod_blockLetter_left r s hr.pow_eq_one, prod_blockLetter_right r s hs.pow_eq_one]
  congr 1
  · by_cases hl : ∀ i ∈ word, (i : Blocks m n).isLeft
    · simp only [ite_eq_left hl, and_iff_right hl, cyclic_sum r hr]
    · simp only [hl, false_and, ite_false, Finset.sum_const_zero]
  · by_cases hh : ∀ i ∈ word, (i : Blocks m n).isRight
    · simp only [ite_eq_left hh, and_iff_right hh, cyclic_sum s hs]
    · simp only [hh, false_and, ite_false, Finset.sum_const_zero]

variable {Γ : Type} [Group Γ]

private def degree (first : Multiplicative (ZMod m) →* Γ) (second : Multiplicative (ZMod n) →* Γ) :
    Blocks m n → Γ :=
  Sum.elim (fun a => first (Multiplicative.ofAdd a)) (fun b => second (Multiplicative.ofAdd b))

theorem equality_value (r s : Qbar) (hr : IsPrimitiveRoot r m) (hs : IsPrimitiveRoot s n)
    (first : Multiplicative (ZMod m) →* Γ) (second : Multiplicative (ZMod n) →* Γ)
    {k : ℕ} (hk : 0 < k) (indices : Fin k → Fin (m + n)) :
    let word := List.ofFn fun i => (blockNumber m n).symm (indices i)
    (equality Qbar (m + n) k).onLetters (fun i => (lettering r s hr hs first second).letter (indices i)) =
      (if (∀ a ∈ word, a.isLeft) ∧ (word.map leftIndex).sum = 0 then (m : Qbar) else 0) +
      (if (∀ a ∈ word, a.isRight) ∧ (word.map rightIndex).sum = 0 then (n : Qbar) else 0) := by
  intro word
  have portProduct (x : Fin (m + n)) :
      (∏ i, (lettering r s hr hs first second).letter (indices i) x) =
        (word.map (fun a => blockLetter r s a ((blockNumber m n).symm x))).prod := by
    simp only [word, List.map_ofFn, Fin.prod_ofFn]
    rfl
  calc
    _ = ∑ x : Fin (m + n), ∏ i : Fin k, (lettering r s hr hs first second).letter (indices i) x :=
      Lettering.equality_onLetters hk _
    _ = ∑ x : Fin (m + n), (word.map (fun a => blockLetter r s a ((blockNumber m n).symm x))).prod := by
      simp_rw [portProduct]
    _ = _ := (Equiv.sum_comp (blockNumber m n).symm
      (fun x => (word.map fun a => blockLetter r s a x).prod)).trans
      (sum_blockLetter_products r s hr hs word)

private theorem inverseProduct_indices {v : ℕ} [NeZero v] (f : Multiplicative (ZMod v) →* Γ)
    (word : List (ZMod v)) :
    (word.map fun a => (f (Multiplicative.ofAdd a))⁻¹).prod =
      f (Multiplicative.ofAdd (-word.sum)) := by
  induction word with
  | nil => simp
  | cons a word ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, ih, neg_add]
    rw [← map_inv, ← map_mul]
    rfl

omit [NeZero n] in
private theorem reading_eq_one_of_left
    (first : Multiplicative (ZMod m) →* Γ) (second : Multiplicative (ZMod n) →* Γ)
    (word : List (Blocks m n)) (same : ∀ a ∈ word, a.isLeft) (sumZero : (word.map leftIndex).sum = 0) :
    (word.map fun a => (degree first second a)⁻¹).prod = 1 := by
  have factors : word.map (fun a => (degree first second a)⁻¹) =
      (word.map leftIndex).map (fun a => (first (Multiplicative.ofAdd a))⁻¹) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro a ha
    cases a with
    | inl i => rfl
    | inr i => simpa using same _ ha
  rw [factors, inverseProduct_indices, sumZero]
  simp

omit [NeZero m] in
private theorem reading_eq_one_of_right
    (first : Multiplicative (ZMod m) →* Γ) (second : Multiplicative (ZMod n) →* Γ)
    (word : List (Blocks m n)) (same : ∀ a ∈ word, a.isRight) (sumZero : (word.map rightIndex).sum = 0) :
    (word.map fun a => (degree first second a)⁻¹).prod = 1 := by
  have factors : word.map (fun a => (degree first second a)⁻¹) =
      (word.map rightIndex).map (fun a => (second (Multiplicative.ofAdd a))⁻¹) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro a ha
    cases a with
    | inl i => simpa using same _ ha
    | inr i => rfl
  rw [factors, inverseProduct_indices, sumZero]
  simp

/-- All positive arity equalities have trivial readings in the Fourier lettering. -/
theorem lettering_grades (r s : Qbar) (hr : IsPrimitiveRoot r m) (hs : IsPrimitiveRoot s n)
    (first : Multiplicative (ZMod m) →* Γ) (second : Multiplicative (ZMod n) →* Γ) :
    (lettering r s hr hs first second).Grades .csp := by
  intro k hk indices nonzero
  let word := List.ofFn fun i => (blockNumber m n).symm (indices i)
  have hvalue := equality_value r s hr hs first second hk indices
  change _ = (if (∀ a ∈ word, a.isLeft) ∧ (word.map leftIndex).sum = 0 then (m : Qbar) else 0) +
    (if (∀ a ∈ word, a.isRight) ∧ (word.map rightIndex).sum = 0 then (n : Qbar) else 0) at hvalue
  rw [hvalue] at nonzero
  have goalEq : (List.ofFn (fun j => ((lettering r s hr hs first second).deg (indices j))⁻¹)).prod =
      (word.map fun a => (degree first second a)⁻¹).prod := by
    simp only [word, List.map_ofFn]
    rfl
  rw [goalEq]
  by_cases hl : (∀ a ∈ word, a.isLeft) ∧ (word.map leftIndex).sum = 0
  · exact reading_eq_one_of_left first second word hl.1 hl.2
  by_cases hh : (∀ a ∈ word, a.isRight) ∧ (word.map rightIndex).sum = 0
  · exact reading_eq_one_of_right first second word hh.1 hh.2
  simp only [hl, hh, ite_false, add_zero, ne_eq, not_true_eq_false] at nonzero

/-- Any pointwise product of block characters is a single block character,
the constant unit for an empty product, or zero. -/
theorem prod_blockLetter_mem (r s : Qbar) (hr : r ^ m = 1) (hs : s ^ n = 1)
    (word : List (Blocks m n)) :
    (fun x => (word.map fun a => blockLetter r s a x).prod) ∈
      Set.range (blockLetter (m := m) (n := n) r s) ∪ {0, 1} := by
  classical
  by_cases empty : word = []
  · exact Or.inr (Or.inr (by simp [empty]; rfl))
  have notBoth : ¬((∀ a ∈ word, a.isLeft) ∧ ∀ a ∈ word, a.isRight) := by
    intro both
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ empty
    have left := both.1 a ha
    have right := both.2 a ha
    cases a <;> simp_all
  by_cases left : ∀ a ∈ word, a.isLeft
  · have right := fun h => notBoth ⟨left, h⟩
    refine Or.inl ⟨.inl (word.map leftIndex).sum, ?_⟩
    funext x
    cases x with
    | inl x =>
      change cyclic r (word.map leftIndex).sum x = _
      simpa only [ite_eq_left left] using (prod_blockLetter_left r s hr word x).symm
    | inr x =>
      change (0 : Qbar) = _
      simpa only [ite_eq_right right] using (prod_blockLetter_right r s hs word x).symm
  by_cases right : ∀ a ∈ word, a.isRight
  · refine Or.inl ⟨.inr (word.map rightIndex).sum, ?_⟩
    funext x
    cases x with
    | inl x =>
      change (0 : Qbar) = _
      simpa only [ite_eq_right left] using (prod_blockLetter_left r s hr word x).symm
    | inr x =>
      change cyclic s (word.map rightIndex).sum x = _
      simpa only [ite_eq_left right] using (prod_blockLetter_right r s hs word x).symm
  refine Or.inr (Or.inl ?_)
  funext x
  cases x with
  | inl x => simpa only [ite_eq_right left, Pi.zero_apply] using prod_blockLetter_left r s hr word x
  | inr x => simpa only [ite_eq_right right, Pi.zero_apply] using prod_blockLetter_right r s hs word x

/-- After pinning some legs of an equality to letters, the remaining arguments
must be constant. This tensor is in the state basis on its exposed legs. -/
noncomputable def pinnedEquality {q j : ℕ} {Γ : Type} (L : Lettering q Γ)
    (hj : 0 < j) (pinned : List (Fin q)) (x : Fin j → Fin q) : Qbar :=
  if ∀ i, x i = x ⟨0, hj⟩ then (pinned.map fun a => L.letter a (x ⟨0, hj⟩)).prod else 0

/-- For each number of exposed arguments the pinned equalities in the unscaled
Fourier basis form a finite set of actual tensors. -/
theorem finite_pinnedEqualities (r s : Qbar) (hr : IsPrimitiveRoot r m) (hs : IsPrimitiveRoot s n)
    (first : Multiplicative (ZMod m) →* Γ) (second : Multiplicative (ZMod n) →* Γ)
    {j : ℕ} (hj : 0 < j) :
    (Set.range (fun pinned => pinnedEquality (lettering r s hr hs first second) hj pinned)).Finite := by
  let e := blockNumber m n
  let patterns : Set (Blocks m n → Qbar) := Set.range (blockLetter r s) ∪ {0, 1}
  let extend (f : Blocks m n → Qbar) (x : Fin j → Fin (m + n)) : Qbar :=
    if ∀ i, x i = x ⟨0, hj⟩ then f (e.symm (x ⟨0, hj⟩)) else 0
  have hfinite : patterns.Finite := (Set.finite_range _).union (Set.toFinite _)
  apply (hfinite.image extend).subset
  rintro _ ⟨pinned, rfl⟩
  let word := pinned.map e.symm
  refine ⟨fun x => (word.map fun a => blockLetter r s a x).prod,
    prod_blockLetter_mem r s hr.pow_eq_one hs.pow_eq_one word, ?_⟩
  funext x
  simp only [extend, word, pinnedEquality, List.map_map]
  rfl

end Undec.Fourier
