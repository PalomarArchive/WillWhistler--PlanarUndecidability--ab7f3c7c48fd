module

public import Undec.Group.HNN.BinaryCoproduct
public import Undec.Group.Homogenization

/-! Split quasimorphisms on a binary free product. -/

@[expose] public section

namespace Undec.BinaryCoproduct

open Filter
open scoped Topology

universe u

variable {L R : Type u}

/-- Sum the respective factor functions over the syllables. -/
def splitSyllableSum (f : L → ℝ) (g : R → ℝ) (word : List (L ⊕ R)) : ℝ :=
  (word.map (Sum.elim f g)).sum

@[simp] theorem splitSyllableSum_nil (f : L → ℝ) (g : R → ℝ) : splitSyllableSum f g [] = 0 := rfl

@[simp] theorem splitSyllableSum_cons (f : L → ℝ) (g : R → ℝ)
    (a : L ⊕ R) (word : List (L ⊕ R)) :
    splitSyllableSum f g (a :: word) = Sum.elim f g a + splitSyllableSum f g word := rfl

@[simp] theorem splitSyllableSum_append (f : L → ℝ) (g : R → ℝ)
    (first second : List (L ⊕ R)) :
    splitSyllableSum f g (first ++ second) = splitSyllableSum f g first + splitSyllableSum f g second := by
  simp only [splitSyllableSum, List.map_append, List.sum_append]

variable [Group L] [Group R]

/-- Sum the summand functions over the unique reduced word of a free-product element. -/
@[no_expose] noncomputable def splitValue (f : L → ℝ) (g : R → ℝ) (a : Product L R) : ℝ :=
  splitSyllableSum f g (exists_reduced_word a).choose

private theorem splitValue_reduced (f : L → ℝ) (g : R → ℝ) {word : List (L ⊕ R)} (reduced : IsReduced word) :
    splitValue f g (product word) = splitSyllableSum f g word := by
  obtain ⟨normal, equal⟩ := (exists_reduced_word (product word)).choose_spec
  unfold splitValue
  rw [eq_of_product_eq normal reduced equal]

private def invert (a : L ⊕ R) : L ⊕ R := Sum.map Inv.inv Inv.inv a

@[simp] private theorem side_invert (a : L ⊕ R) : side (invert a) = side a := by cases a <;> rfl

private theorem reduced_inverse {word : List (L ⊕ R)} (h : IsReduced word) :
    IsReduced (word.map invert).reverse := by
  constructor
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp ha)
    have hn := h.1 b hb
    cases b with
    | inl b => exact fun eq => hn (inv_eq_one.mp eq)
    | inr b => exact fun eq => hn (inv_eq_one.mp eq)
  · rw [List.isChain_reverse, List.isChain_map]
    exact h.2.imp fun a b hab => by simpa only [side_invert] using Ne.symm hab

private theorem product_inverse (word : List (L ⊕ R)) :
    product (word.map invert).reverse = (product word)⁻¹ := by
  unfold product
  rw [List.map_reverse, List.prod_inv_reverse, List.map_map, List.map_map]
  congr 2
  apply List.map_congr_left
  intro a _
  cases a <;> simp [invert]

private theorem splitSyllableSum_inverse {f : L → ℝ} {g : R → ℝ}
    (hf : Quasimorphism.Antisymmetric f) (hg : Quasimorphism.Antisymmetric g) (word : List (L ⊕ R)) :
    splitSyllableSum f g (word.map invert).reverse = -splitSyllableSum f g word := by
  have neg (a : L ⊕ R) : Sum.elim f g (invert a) = -Sum.elim f g a := by
    cases a with
    | inl a => exact hf a
    | inr a => exact hg a
  unfold splitSyllableSum
  rw [List.map_reverse, List.sum_reverse, List.map_map]
  simp only [Function.comp_def, neg]
  induction word with
  | nil => simp
  | cons a word ih => simp [ih, add_comm]

variable (f : Quasimorphism L) (g : Quasimorphism R)
  (hf : Quasimorphism.Antisymmetric f) (hg : Quasimorphism.Antisymmetric g)

include hf hg in
private theorem merge_syllables (a b : L ⊕ R) (same : side a = side b) :
    ∃ c : L ⊕ R, side c = side a ∧ syllable c = syllable a * syllable b ∧
      (¬ Nontrivial c → syllable c = 1 ∧ Sum.elim f g a + Sum.elim f g b = 0) ∧
      |Sum.elim f g c - Sum.elim f g a - Sum.elim f g b| ≤ max f.defectBound g.defectBound := by
  rcases a with a | a <;> rcases b with b | b
  · refine ⟨.inl (a * b), rfl, map_mul left _ _, ?_, (f.defect_le _ _).trans (le_max_left _ _)⟩
    intro trivial
    have relation : a * b = 1 := by simpa only [Nontrivial, not_not] using trivial
    have inverse : b = a⁻¹ := eq_inv_of_mul_eq_one_right relation
    exact ⟨by simp [relation], by simp only [Sum.elim_inl, inverse, hf a, add_neg_cancel]⟩
  · cases same
  · cases same
  · refine ⟨.inr (a * b), rfl, map_mul right _ _, ?_, (g.defect_le _ _).trans (le_max_right _ _)⟩
    intro trivial
    have relation : a * b = 1 := by simpa only [Nontrivial, not_not] using trivial
    have inverse : b = a⁻¹ := eq_inv_of_mul_eq_one_right relation
    exact ⟨by simp [relation], by simp only [Sum.elim_inr, inverse, hg a, add_neg_cancel]⟩

private theorem reduced_replace_head {b c : L ⊕ R} {word : List (L ⊕ R)}
    (reduced : IsReduced (b :: word)) (same : side c = side b) (nontrivial : Nontrivial c) :
    IsReduced (c :: word) := by
  cases word with
  | nil => exact isReduced_singleton nontrivial
  | cons d word =>
      obtain ⟨_, different, tail⟩ := isReduced_cons_cons.mp reduced
      exact isReduced_cons_cons.mpr ⟨nontrivial, same ▸ different, tail⟩

include hf hg in
private theorem splitValue_defect (first second : List (L ⊕ R)) (hf' : IsReduced first) (hg' : IsReduced second) :
    |splitValue f g (product first * product second) - splitSyllableSum f g first - splitSyllableSum f g second| ≤
      max f.defectBound g.defectBound := by
  have bound : 0 ≤ max f.defectBound g.defectBound := f.defectBound_nonneg.trans (le_max_left _ _)
  induction first using List.reverseRecOn generalizing second with
  | nil =>
      rw [product_nil, one_mul, splitValue_reduced f g hg']
      simpa using bound
  | append_singleton word a ih =>
      cases second with
      | nil =>
          rw [product_nil, mul_one, splitValue_reduced f g hf']
          simpa using bound
      | cons b rest =>
          by_cases same : side a = side b
          · obtain ⟨c, side_c, reads, canceled, defect⟩ := merge_syllables f g hf hg a b same
            have initial : IsReduced word :=
              ⟨fun x hx => hf'.1 x (List.mem_append_left _ hx), hf'.2.left_of_append⟩
            have shift : product (word ++ [a]) * product (b :: rest) = product word * (syllable c * product rest) := by
              rw [reads]
              simp only [product_append, product_cons, product_nil, mul_one, mul_assoc]
            by_cases nc : Nontrivial c
            · have replaced := reduced_replace_head hg' (side_c.trans same) nc
              have reduced : IsReduced (word ++ c :: rest) := initial.append replaced fun x hx y hy => by
                have hcy : c = y := by simpa using hy
                subst y
                rw [side_c]
                exact (List.isChain_append.mp hf'.2).2.2 x hx a (by simp)
              rw [shift, ← product_cons, ← product_append, splitValue_reduced f g reduced]
              simp only [splitSyllableSum_append, splitSyllableSum_cons, splitSyllableSum_nil, add_zero]
              obtain ⟨lower, upper⟩ := abs_le.mp defect
              exact abs_le.mpr ⟨by linarith, by linarith⟩
            · obtain ⟨one, values⟩ := canceled nc
              rw [shift, one, one_mul]
              have reduced := ih rest initial hg'.tail
              simp only [splitSyllableSum_append, splitSyllableSum_cons, splitSyllableSum_nil, add_zero]
              convert reduced using 1
              congr 1
              linarith
          · have reduced : IsReduced ((word ++ [a]) ++ b :: rest) := hf'.append hg' fun x hx y hy => by
              have ha : a = x := by simpa using hx
              have hb : b = y := by simpa using hy
              simpa only [← ha, ← hb] using same
            rw [← product_append, splitValue_reduced f g reduced, splitSyllableSum_append]
            simpa only [add_sub_cancel_left, sub_self, abs_zero] using bound

/-- The split quasimorphism sums the two factor quasimorphisms on reduced syllables.
Its specified defect bound is the larger of the two factor bounds. -/
noncomputable def splitQuasimorphism : Quasimorphism (Product L R) where
  toFun := splitValue f g
  defectBound := max f.defectBound g.defectBound
  defectBound_nonneg := f.defectBound_nonneg.trans (le_max_left _ _)
  defect_le x y := by
    obtain ⟨first, hfirst, rfl⟩ := exists_reduced_word x
    obtain ⟨second, hsecond, rfl⟩ := exists_reduced_word y
    simpa only [splitValue_reduced f g hfirst, splitValue_reduced f g hsecond] using
      splitValue_defect f g hf hg first second hfirst hsecond

theorem splitQuasimorphism_apply_reduced {word : List (L ⊕ R)} (reduced : IsReduced word) :
    splitQuasimorphism f g hf hg (product word) = splitSyllableSum f g word :=
  splitValue_reduced f g reduced

@[simp] theorem splitQuasimorphism_defectBound :
    (splitQuasimorphism f g hf hg).defectBound = max f.defectBound g.defectBound := rfl

theorem splitQuasimorphism_antisymmetric : Quasimorphism.Antisymmetric (splitQuasimorphism f g hf hg) := by
  intro a
  obtain ⟨word, reduced, rfl⟩ := exists_reduced_word a
  rw [← product_inverse, splitQuasimorphism_apply_reduced f g hf hg (reduced_inverse reduced),
    splitQuasimorphism_apply_reduced f g hf hg reduced, splitSyllableSum_inverse hf hg]

/-- A cyclically reduced word repeats without any loss of syllables under powers. -/
theorem splitQuasimorphism_apply_cyclic_power {word : List (L ⊕ R)} (reduced : IsReduced word)
    (seam : ∀ a ∈ word.getLast?, ∀ b ∈ word.head?, side a ≠ side b) (k : ℕ) :
    splitQuasimorphism f g hf hg (product word ^ k) = (k : ℝ) * splitSyllableSum f g word := by
  let repeated := (List.replicate k word).flatten
  have normal : IsReduced repeated := by
    by_cases empty : word = []
    · subst word
      simpa only [repeated, List.flatten_replicate_nil] using (isReduced_nil (L := L) (R := R))
    · constructor
      · intro a ha
        obtain ⟨part, hpart, hm⟩ := List.mem_flatten.mp ha
        exact reduced.1 a (List.eq_of_mem_replicate hpart ▸ hm)
      · apply (List.isChain_flatten (fun hm => empty (List.eq_of_mem_replicate hm).symm)).mpr
        exact ⟨fun part hp => (List.eq_of_mem_replicate hp).symm ▸ reduced.2,
          List.isChain_replicate_of_rel k seam⟩
  have eval : product repeated = product word ^ k := by
    simp only [repeated, product, List.map_flatten, List.map_replicate, List.prod_flatten, List.prod_replicate]
  rw [← eval, splitQuasimorphism_apply_reduced f g hf hg normal]
  simp only [splitSyllableSum, repeated, List.map_flatten, List.map_replicate,
    List.sum_flatten, List.sum_replicate, nsmul_eq_mul]

/-- Homogenization agrees with the split count on cyclically reduced words. -/
theorem splitQuasimorphism_homogenize_apply_cyclic {word : List (L ⊕ R)} (reduced : IsReduced word)
    (seam : ∀ a ∈ word.getLast?, ∀ b ∈ word.head?, side a ≠ side b) :
    ((splitQuasimorphism f g hf hg).homogenize (splitQuasimorphism_antisymmetric f g hf hg)) (product word) =
      splitSyllableSum f g word := by
  let F := splitQuasimorphism f g hf hg
  have same : (fun k : ℕ => F (product word ^ k) / (k : ℝ)) =ᶠ[atTop]
      fun _ => splitSyllableSum f g word := by
    filter_upwards [eventually_ne_atTop (0 : ℕ)] with k hk
    rw [show F (product word ^ k) = (k : ℝ) * splitSyllableSum f g word from
      splitQuasimorphism_apply_cyclic_power f g hf hg reduced seam k]
    exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hk)
  exact tendsto_nhds_unique (F.tendsto_homogenize (splitQuasimorphism_antisymmetric f g hf hg) _)
    (tendsto_const_nhds.congr' same.symm)

end Undec.BinaryCoproduct
