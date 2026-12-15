module

public import Undec.Network.ManyBlockFourier
public import Undec.Network.EqualityTameness
public import Undec.Medial.LoopReading

/-! Equalities, tameness, copairings and loop readings for any finite abelian block family. -/

@[expose] public section

namespace Undec.Fourier.ManyBlocks

open scoped BigOperators Classical Undec.Fourier.ManyBlocks

variable {ι : Type} [Fintype ι] (B : ι → Type) [∀ i, CommGroup (B i)] [∀ i, Fintype (B i)]
variable {q : ℕ} (cardinality : (∑ b : ι, Fintype.card (B b)) = q)
variable {Γ : Type} [Group Γ] (hom : ∀ b, Character (B b) →* Γ)

noncomputable def indexWord {k : ℕ} (a : Fin k → Fin q) : List (LetterIndex B) :=
  List.ofFn ((letterNumber B cardinality).symm ∘ a)

/-- Each block contributes its size times the product of its normalization scalars
when all the arguments lie in that block and their product character is trivial. -/
theorem equality_value {k : ℕ} (positive : 0 < k) (a : Fin k → Fin q) :
    (equality Qbar q k).onLetters (fun i => (lettering B cardinality hom).letter (a i)) =
      ∑ b : ι, if InBlock B b (indexWord B cardinality a) ∧
        blockProduct B b (indexWord B cardinality a) = 1 then
        normalizer (B b) ^ k * (Fintype.card (B b) : Qbar) else 0 := by
  let e := stateNumber B cardinality
  let characters := (letterNumber B cardinality).symm ∘ a
  calc
    _ = ∑ x : Fin q, ∏ i : Fin k, normalizedLetter B (characters i) (e.symm x) :=
      Lettering.equality_onLetters positive (fun i x => normalizedLetter B (characters i) (e.symm x))
    _ = ∑ x : StateIndex B, ((indexWord B cardinality a).map fun c => normalizedLetter B c x).prod := by
      simp only [indexWord, List.map_ofFn, Fin.prod_ofFn]
      exact Equiv.sum_comp e.symm (fun x : StateIndex B => ∏ i : Fin k, normalizedLetter B (characters i) x)
    _ = _ := by
      rw [sum_normalized_product]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [show (indexWord B cardinality a).length = k by simp [indexWord]]

/-- The positive-arity equality vanishes when the letters belong to different blocks. -/
theorem equality_value_zero_of_mixed {k : ℕ} (positive : 0 < k) (a : Fin k → Fin q)
    (mixed : ∀ b, ¬ InBlock B b (indexWord B cardinality a)) :
    (equality Qbar q k).onLetters (fun i => (lettering B cardinality hom).letter (a i)) = 0 := by
  rw [equality_value B cardinality hom positive a]
  exact Finset.sum_eq_zero fun b _ => ite_eq_right (fun h => mixed b h.1)

/-- In a common block the value is the normalized block size if the characters
multiply to the trivial character, and zero otherwise. -/
theorem equality_value_of_block {k : ℕ} (positive : 0 < k) (a : Fin k → Fin q) (b : ι)
    (same : InBlock B b (indexWord B cardinality a)) :
    (equality Qbar q k).onLetters (fun i => (lettering B cardinality hom).letter (a i)) =
      if blockProduct B b (indexWord B cardinality a) = 1 then
        normalizer (B b) ^ k * (Fintype.card (B b) : Qbar) else 0 := by
  rw [equality_value B cardinality hom positive a, Finset.sum_eq_single b]
  · simp [same]
  · intro i _ different
    have apart : ¬ InBlock B i (indexWord B cardinality a) := by
      intro together
      let h := (letterNumber B cardinality).symm (a ⟨0, positive⟩)
      have mem : h ∈ indexWord B cardinality a := List.mem_ofFn.mpr ⟨⟨0, positive⟩, rfl⟩
      exact different ((together _ mem).symm.trans (same _ mem))
    simp [apart]
  · simp

/-- In a common block the nonzero equality value is exactly the block size to the power `1 - k/2`. -/
theorem equality_value_complex_of_block {k : ℕ} (positive : 0 < k) (a : Fin k → Fin q) (b : ι)
    (same : InBlock B b (indexWord B cardinality a)) :
    complexEmbedding ((equality Qbar q k).onLetters (fun i => (lettering B cardinality hom).letter (a i))) =
      if blockProduct B b (indexWord B cardinality a) = 1 then
        ((Fintype.card (B b) : ℝ) ^ (1 - (k : ℝ) / 2) : ℝ) else 0 := by
  rw [equality_value_of_block B cardinality hom positive a b same]
  split_ifs <;> simp only [normalizer_pow_mul_card_complex, map_zero, Complex.ofReal_zero]

omit [Fintype ι] [∀ i, Fintype (B i)] in
private theorem inverse_degree_product (b : ι) (word : List (LetterIndex B))
    (confined : InBlock B b word) :
    (word.map fun a => (degree B hom a)⁻¹).prod = hom b ((blockProduct B b word)⁻¹) := by
  calc
    _ = (((word.map (atBlock B b)).map Inv.inv).map (hom b)).prod := by
      congr 1
      simp only [List.map_map]
      apply List.map_congr_left
      rintro ⟨i, χ⟩ mem
      have same : i = b := confined _ mem
      subst i
      simp only [Function.comp_apply, atBlock_mk, degree, map_inv]
    _ = _ := by rw [← map_list_prod, ← List.prod_inv, blockProduct, map_inv]

/-- All positive-arity equalities grade the block-character lettering. -/
theorem lettering_grades : (lettering B cardinality hom).Grades .csp := by
  intro k positive a nonzero
  change Fin k → Fin q at a
  have alive : ∃ b, InBlock B b (indexWord B cardinality a) ∧ blockProduct B b (indexWord B cardinality a) = 1 := by
    by_contra no
    apply nonzero
    refine (equality_value B cardinality hom positive a).trans (Finset.sum_eq_zero fun b _ => ?_)
    exact ite_eq_right (fun h => no ⟨b, h⟩)
  obtain ⟨b, same, identity⟩ := alive
  change (List.ofFn fun i => (degree B hom ((letterNumber B cardinality).symm (a i)))⁻¹).prod = 1
  have words : (List.ofFn fun i => (degree B hom ((letterNumber B cardinality).symm (a i)))⁻¹) =
      (indexWord B cardinality a).map (fun t => (degree B hom t)⁻¹) := by
    simp only [indexWord, List.map_ofFn]
    rfl
  rw [words, inverse_degree_product B hom b _ same, identity, inv_one, map_one]

private noncomputable def patternValue (pattern : Option (Option (LetterIndex B))) (x : StateIndex B) : Qbar :=
  match pattern with
  | none => 1
  | some none => 0
  | some (some a) => unscaledLetter B a x

omit [Fintype ι] in
private theorem normalized_products_up_to_scalar (word : List (LetterIndex B)) :
    ∃ pattern scalar, ∀ x, (word.map fun a => normalizedLetter B a x).prod = scalar * patternValue B pattern x := by
  by_cases empty : word = []
  · subst word
    exact ⟨none, 1, fun _ => by simp [patternValue]⟩
  by_cases located : ∃ b, InBlock B b word
  · obtain ⟨b, same⟩ := located
    refine ⟨some (some ⟨b, blockProduct B b word⟩), normalizer (B b) ^ word.length, ?_⟩
    rintro ⟨i, x⟩
    rw [normalized_product_atBlock]
    by_cases hi : b = i
    · subst i
      simp [same, patternValue, unscaledLetter, atBlock_mk]
    · obtain ⟨a, mem⟩ := List.exists_mem_of_ne_nil word empty
      have mixed : ¬ InBlock B i word := fun other => hi ((same a mem).symm.trans (other a mem))
      simp [mixed, patternValue, unscaledLetter, hi]
  · refine ⟨some none, 1, ?_⟩
    rintro ⟨b, x⟩
    rw [normalized_product_atBlock]
    simp [patternValue, show ¬ InBlock B b word from fun same => located ⟨b, same⟩]

/-- All structural equalities are tame for the block-character lettering. -/
theorem lettering_tame (p : Palette Qbar q) (right : p.right = []) (equalities : p.equalities = true) :
    (lettering B cardinality hom).Tame p := by
  refine (lettering B cardinality hom).tame_of_finite_equality_products_up_to_scalar
    (fun pattern x => patternValue B pattern ((stateNumber B cardinality).symm x)) ?_ p right equalities
  intro word
  obtain ⟨pattern, scalar, values⟩ :=
    normalized_products_up_to_scalar B (word.map (letterNumber B cardinality).symm)
  refine ⟨pattern, scalar, fun x => ?_⟩
  simpa only [List.map_map, Function.comp_def, lettering] using values ((stateNumber B cardinality).symm x)

/-- The dual of a numbered character index. -/
noncomputable def dualIndex (a : Fin q) : Fin q :=
  letterNumber B cardinality (dual B ((letterNumber B cardinality).symm a))

theorem dualIndex_involutive : Function.Involutive (dualIndex B cardinality) := by
  intro a
  unfold dualIndex
  rw [Equiv.symm_apply_apply, dual_involutive B _, Equiv.apply_symm_apply]

theorem dualIndex_degree (a : Fin q) :
    (lettering B cardinality hom).deg (dualIndex B cardinality a) = ((lettering B cardinality hom).deg a)⁻¹ := by
  simp only [lettering, dualIndex, Equiv.symm_apply_apply, degree_dual]

private theorem letterPair (a b : Fin q) :
    (∑ x : Fin q, (lettering B cardinality hom).letter a x * (lettering B cardinality hom).letter b x) =
      if b = dualIndex B cardinality a then 1 else 0 := by
  let e := stateNumber B cardinality
  let v := (letterNumber B cardinality).symm
  calc
    _ = ∑ x : StateIndex B, normalizedLetter B (v a) x * normalizedLetter B (v b) x :=
      Equiv.sum_comp e.symm (fun x : StateIndex B => normalizedLetter B (v a) x * normalizedLetter B (v b) x)
    _ = _ := by
      rw [letter_pairing]
      have eq : v b = dual B (v a) ↔ b = dualIndex B cardinality a := by
        change _ ↔ b = (letterNumber B cardinality) (dual B (v a))
        exact (letterNumber B cardinality).symm_apply_eq
      simp only [eq]

/-- The equality wire evaluates to one on dual letters. -/
theorem binaryEquality_dual (a : Fin q) :
    (equality Qbar q 2).onLetters ![(lettering B cardinality hom).letter a,
      (lettering B cardinality hom).letter (dualIndex B cardinality a)] = 1 := by
  rw [Lettering.equality_onLetters (by decide : 0 < 2)]
  simpa only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, eq_self, ite_true] using
    letterPair B cardinality hom a (dualIndex B cardinality a)

theorem dualLetter_value (a : Fin q) :
    (lettering B cardinality hom).dualLetter a = (lettering B cardinality hom).letter (dualIndex B cardinality a) := by
  apply Lettering.dualLetter_eq
  intro b
  simpa only [dualIndex_involutive B cardinality a] using letterPair B cardinality hom (dualIndex B cardinality a) b

/-- Numbered Fourier letters have complex conjugates as their dual basis. -/
theorem dualLetter_conj (a x : Fin q) :
    complexEmbedding ((lettering B cardinality hom).dualLetter a x) =
      star (complexEmbedding ((lettering B cardinality hom).letter a x)) := by
  rw [dualLetter_value]
  simpa only [lettering, dualIndex, Equiv.symm_apply_apply] using
    normalizedLetter_dual_conj B ((letterNumber B cardinality).symm a) ((stateNumber B cardinality).symm x)

/-- The restricted equality copairing expands into the normalized dual pairs of its block. -/
theorem restricted_copairing (b : ι) (x y : Fin q) :
    (if x = y ∧ ((stateNumber B cardinality).symm x).1 = b then (1 : Qbar) else 0) =
      ∑ χ : Character (B b),
        (lettering B cardinality hom).letter (letterNumber B cardinality ⟨b, χ⟩) x *
          (lettering B cardinality hom).letter (letterNumber B cardinality ⟨b, χ⁻¹⟩) y := by
  simpa only [lettering, Equiv.symm_apply_apply, (stateNumber B cardinality).symm.injective.eq_iff] using
    (block_copairing B b ((stateNumber B cardinality).symm x) ((stateNumber B cardinality).symm y)).symm

/-- The loop payload of the binary equality reads the identity. -/
theorem equalityLoop_readsTrivially :
    (lettering B cardinality hom).ConstraintReadsTrivially
      (Medial.loopTensor (fun x y : Fin q => if x = y then 1 else 0)) := by
  let L := lettering B cardinality hom
  apply Medial.loopTensor_readsTrivially
  intro a b supported
  have coefficient : Medial.inverseWireCoefficient L (fun x y => if x = y then 1 else 0) a b =
      ∑ x, L.dualLetter a x * L.dualLetter b x := by
    simp only [Medial.inverseWireCoefficient, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul]
    simp
  have pair : (∑ x, L.dualLetter a x * L.dualLetter b x) =
      if dualIndex B cardinality b = a then 1 else 0 := by
    simp only [L, dualLetter_value]
    simpa only [dualIndex_involutive B cardinality a] using letterPair B cardinality hom (dualIndex B cardinality a)
      (dualIndex B cardinality b)
  have same : dualIndex B cardinality b = a := by
    by_contra h
    exact supported (coefficient.trans (pair.trans (ite_eq_right h)))
  have bdual : b = dualIndex B cardinality a := by
    simpa only [dualIndex_involutive B cardinality b] using congrArg (dualIndex B cardinality) same
  rw [bdual, dualIndex_degree, mul_inv_cancel]

end Undec.Fourier.ManyBlocks
