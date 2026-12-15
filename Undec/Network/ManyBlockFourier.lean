module

public import Undec.Network.FiniteAbelianCharacters

/-! The normalized Fourier lettering of a finite family of finite abelian blocks. -/

@[expose] public section

namespace Undec.Fourier.ManyBlocks

open scoped BigOperators Classical Undec.Fourier.ManyBlocks

variable {ι : Type} (B : ι → Type) [∀ i, CommGroup (B i)] [∀ i, Fintype (B i)]

abbrev StateIndex := Σ i, B i

abbrev LetterIndex := Σ i, Character (B i)

/-- Restrict a character index to a block, with the trivial character as a default. -/
noncomputable def atBlock (b : ι) (a : LetterIndex B) : Character (B b) :=
  if h : a.1 = b then h ▸ a.2 else 1

omit [∀ i, Fintype (B i)] in
@[simp] theorem atBlock_mk (b : ι) (χ : Character (B b)) : atBlock B b ⟨b, χ⟩ = χ := by
  simp [atBlock]

/-- A character on its own block, extended by zero. -/
noncomputable def unscaledLetter (a : LetterIndex B) (x : StateIndex B) : Qbar :=
  if a.1 = x.1 then (atBlock B x.1 a) x.2 else 0

/-- The character extended by zero and multiplied by its block's normalization scalar. -/
noncomputable def normalizedLetter (a : LetterIndex B) (x : StateIndex B) : Qbar :=
  normalizer (B a.1) * unscaledLetter B a x

theorem normalizedLetter_atBlock (a : LetterIndex B) (b : ι) (x : B b) :
    normalizedLetter B a ⟨b, x⟩ = if a.1 = b then normalizer (B b) * (atBlock B b a) x else 0 := by
  by_cases h : a.1 = b
  · simp only [normalizedLetter, unscaledLetter, h, ite_true]
    exact congrArg (fun f => f * (atBlock B b a) x) (congrArg (fun i => normalizer (B i)) h)
  · simp only [normalizedLetter, unscaledLetter, h, ite_false, mul_zero]

/-- Inverse characters give the letter duality. -/
noncomputable def dual (a : LetterIndex B) : LetterIndex B := ⟨a.1, a.2⁻¹⟩

omit [∀ i, Fintype (B i)] in
theorem dual_involutive : Function.Involutive (dual B) := by
  rintro ⟨b, χ⟩
  exact congrArg (Sigma.mk b) (inv_inv χ)

/-- Under the fixed complex embedding the dual of a normalized letter is its conjugate. -/
theorem normalizedLetter_dual_conj (a : LetterIndex B) (x : StateIndex B) :
    complexEmbedding (normalizedLetter B (dual B a) x) = star (complexEmbedding (normalizedLetter B a x)) := by
  obtain ⟨b, χ⟩ := a
  obtain ⟨i, x⟩ := x
  by_cases same : b = i
  · subst i
    simp only [dual, normalizedLetter_atBlock, eq_self, ite_true, atBlock_mk, map_mul, normalizer_complex,
      character_inv_conj, star_mul]
    rw [show star (Real.sqrt ((Fintype.card (B b) : ℝ)⁻¹) : ℂ) = _ from Complex.conj_ofReal _]
    exact mul_comm _ _
  · simp [dual, normalizedLetter_atBlock, same]

/-- All the letters in the word belong to this block. -/
def InBlock (b : ι) (word : List (LetterIndex B)) : Prop :=
  ∀ a ∈ word, a.1 = b

/-- The product character of a word in a block. The default outside the block is immaterial. -/
noncomputable def blockProduct (b : ι) (word : List (LetterIndex B)) : Character (B b) :=
  (word.map (atBlock B b)).prod

theorem normalized_product_atBlock (b : ι) (word : List (LetterIndex B)) (x : B b) :
    (word.map fun a => normalizedLetter B a ⟨b, x⟩).prod =
      if InBlock B b word then normalizer (B b) ^ word.length * blockProduct B b word x else 0 := by
  induction word with
  | nil => simp [InBlock, blockProduct, MulChar.one_apply (Group.isUnit x)]
  | cons a word ih =>
    have inBlockCons : InBlock B b (a :: word) ↔ a.1 = b ∧ InBlock B b word := by
      simp only [InBlock, List.forall_mem_cons]
    rw [List.map_cons, List.prod_cons, ih]
    simp only [List.map_cons, List.prod_cons, normalizedLetter_atBlock, inBlockCons,
      List.length_cons, pow_succ, blockProduct, MulChar.mul_apply]
    by_cases head : a.1 = b <;> by_cases tail : InBlock B b word <;> simp only
      [head, tail, ite_true, ite_false, and_self, false_and, and_false, mul_zero, zero_mul]
    ring

variable [Fintype ι]

/-- Summing a product of normalized Fourier letters over the values. -/
theorem sum_normalized_product (word : List (LetterIndex B)) :
    (∑ x : StateIndex B, (word.map fun a => normalizedLetter B a x).prod) =
      ∑ b : ι, if InBlock B b word ∧ blockProduct B b word = 1 then
        normalizer (B b) ^ word.length * (Fintype.card (B b) : Qbar) else 0 := by
  rw [Fintype.sum_sigma]
  simp_rw [normalized_product_atBlock]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases onBlock : InBlock B b word
  · simp only [onBlock, ite_true, true_and, ← Finset.mul_sum, character_sum, mul_ite, mul_zero]
  · simp [onBlock]

/-- The bilinear pairing between normalized letters has the duality permutation as its matrix. -/
theorem letter_pairing (a b : LetterIndex B) :
    (∑ x : StateIndex B, normalizedLetter B a x * normalizedLetter B b x) =
      if b = dual B a then 1 else 0 := by
  obtain ⟨i, χ⟩ := a
  obtain ⟨j, ψ⟩ := b
  rw [Fintype.sum_sigma]
  simp_rw [normalizedLetter_atBlock]
  by_cases same : i = j
  · subst j
    rw [Finset.sum_eq_single i]
    · simpa [atBlock_mk, dual] using normalized_pairing χ ψ
    · intro b _ different
      simp [Ne.symm different]
    · simp
  · have unsame : (⟨j, ψ⟩ : LetterIndex B) ≠ dual B ⟨i, χ⟩ :=
      fun h => same (congrArg Sigma.fst h).symm
    rw [ite_eq_right unsame]
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hb : i = b
    · have hj : j ≠ b := fun eq => same (hb.trans eq.symm)
      simp [hj]
    · simp [hb]

omit [Fintype ι] in
/-- The normalized basis is complete on each block with the inverse-character copairing. -/
theorem block_copairing (b : ι) (x y : StateIndex B) :
    (∑ χ : Character (B b), normalizedLetter B ⟨b, χ⟩ x * normalizedLetter B ⟨b, χ⁻¹⟩ y) =
      if x = y ∧ x.1 = b then 1 else 0 := by
  obtain ⟨i, x⟩ := x
  obtain ⟨j, y⟩ := y
  simp_rw [normalizedLetter_atBlock]
  by_cases hi : i = b
  · subst i
    by_cases hj : j = b
    · subst j
      simpa [atBlock_mk] using normalized_copairing x y
    · simp [Ne.symm hj]
  · simp [hi, Ne.symm hi]

/-- The total number of Fourier letters is the sum of the block sizes. -/
theorem card_letterIndex :
    Fintype.card (LetterIndex B) = ∑ i : ι, Fintype.card (B i) := by
  simp only [Fintype.card_sigma, card_characters]

variable {q : ℕ} (cardinality : (∑ b : ι, Fintype.card (B b)) = q)

/-- Number the values by a domain of the total size. -/
noncomputable def stateNumber : StateIndex B ≃ Fin q :=
  Fintype.equivOfCardEq (by simpa only [Fintype.card_sigma, Fintype.card_fin] using cardinality)

/-- Number the Fourier characters by a domain of the same size as the values. -/
noncomputable def letterNumber : LetterIndex B ≃ Fin q :=
  Fintype.equivOfCardEq ((card_letterIndex B).trans (cardinality.trans (Fintype.card_fin q).symm))

private theorem independent : LinearIndependent Qbar (normalizedLetter B) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc a
  have zero (x : StateIndex B) : (∑ i, c i * normalizedLetter B i x) = 0 := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using congrFun hc x
  calc
    c a = ∑ i, c i * ∑ x, normalizedLetter B i x * normalizedLetter B (dual B a) x := by
      simp_rw [letter_pairing, (dual_involutive B).injective.eq_iff, mul_ite, mul_one, mul_zero]
      simp
    _ = ∑ x, (∑ i, c i * normalizedLetter B i x) * normalizedLetter B (dual B a) x := by
      simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    _ = _ := by simp [zero]

variable {Γ : Type} [Group Γ]

/-- The degrees are the images of the respective block characters. -/
def degree (hom : ∀ b, Character (B b) →* Γ) (a : LetterIndex B) : Γ :=
  hom a.1 a.2

omit [∀ i, Fintype (B i)] [Fintype ι] in
theorem degree_dual (hom : ∀ b, Character (B b) →* Γ) (a : LetterIndex B) :
    degree B hom (dual B a) = (degree B hom a)⁻¹ :=
  map_inv _ _

/-- The normalized Fourier letters, numbered as an actual basis of the finite domain. -/
noncomputable def lettering (hom : ∀ b, Character (B b) →* Γ) : Lettering q Γ where
  letter := fun a x => normalizedLetter B ((letterNumber B cardinality).symm a) ((stateNumber B cardinality).symm x)
  independent := by
    let states := stateNumber B cardinality
    let numbers := letterNumber B cardinality
    let coords : (StateIndex B → Qbar) ≃ₗ[Qbar] (Fin q → Qbar) :=
      LinearEquiv.funCongrLeft Qbar Qbar states.symm
    exact ((independent B).comp numbers.symm numbers.symm.injective).map' coords.toLinearMap
      (LinearMap.ker_eq_bot.mpr coords.injective)
  deg := fun a => degree B hom ((letterNumber B cardinality).symm a)

end Undec.Fourier.ManyBlocks
