module

public import Undec.Network.EntriesAndDegrees
public import Undec.Network.SmallAlphabetGroups

/-! The homogeneous subalgebras of a CSP lettering and their finite abelian block groups. -/

@[expose] public section

namespace Undec.Lettering

open scoped BigOperators Classical

variable {q : ℕ} {Γ : Type} (L : Lettering q Γ)

/-- Functions whose nonzero lettering coordinates have the indicated degree. -/
noncomputable def degreeSpace (g : Γ) : Submodule Qbar (Fin q → Qbar) where
  carrier := {f | ∀ i, L.deg i ≠ g → L.basis.repr f i = 0}
  zero_mem' := by simp
  add_mem' := by
    intro f h hf hh i hi
    simp [hf i hi, hh i hi]
  smul_mem' := by
    intro c f hf i hi
    simp [hf i hi]

@[simp] theorem mem_degreeSpace {g : Γ} {f : Fin q → Qbar} :
    f ∈ L.degreeSpace g ↔ ∀ i, L.deg i ≠ g → L.basis.repr f i = 0 := Iff.rfl

theorem letter_mem_degreeSpace (i : Fin q) : L.letter i ∈ L.degreeSpace (L.deg i) := by
  intro j hj
  rw [← L.basis_apply i, Module.Basis.repr_self_apply]
  have hij : i ≠ j := fun eq => hj (congrArg L.deg eq.symm)
  simp [hij]

private theorem exists_nonzero_coord {f : Fin q → Qbar} (hf : f ≠ 0) :
    ∃ i, L.basis.repr f i ≠ 0 := by
  by_contra! hz
  exact hf (L.basis.repr.injective (by ext i; simpa using hz i))

private noncomputable def degreeProjection (g : Γ) (f : Fin q → Qbar) : Fin q → Qbar := by
  classical
  exact ∑ i, if L.deg i = g then L.basis.repr f i • L.letter i else 0

private theorem coord_degreeProjection (g : Γ) (f : Fin q → Qbar) (i : Fin q) :
    L.basis.repr (L.degreeProjection g f) i = if L.deg i = g then L.basis.repr f i else 0 := by
  classical
  change L.basis.coord i (L.degreeProjection g f) = _
  rw [degreeProjection, map_sum, Finset.sum_eq_single i]
  · by_cases hi : L.deg i = g
    · rw [ite_eq_left hi, ite_eq_left hi, map_smul, ← L.basis_apply, Module.Basis.coord_apply,
        Module.Basis.repr_self_apply, ite_eq_left rfl, smul_eq_mul, mul_one]
    · rw [ite_eq_right hi, ite_eq_right hi, map_zero]
  · intro j _ hji
    by_cases hj : L.deg j = g
    · rw [ite_eq_left hj, map_smul, ← L.basis_apply, Module.Basis.coord_apply,
        Module.Basis.repr_self_apply, ite_eq_right hji, smul_zero]
    · rw [ite_eq_right hj, map_zero]
  · simp

private theorem degreeProjection_mem (g : Γ) (f : Fin q → Qbar) :
    L.degreeProjection g f ∈ L.degreeSpace g := by
  intro i hi
  simp [L.coord_degreeProjection, hi]

private noncomputable def trace : (Fin q → Qbar) →ₗ[Qbar] Qbar where
  toFun f := ∑ x, f x
  map_add' f h := Finset.sum_add_distrib
  map_smul' c f := by simp [Finset.mul_sum, smul_eq_mul]

private theorem trace_mul_eq_sum (f h : Fin q → Qbar) :
    trace (f * h) = ∑ i, L.basis.repr f i * trace (L.letter i * h) := by
  conv_lhs => rw [← L.basis.sum_repr f]
  rw [Finset.sum_mul, map_sum]
  simp only [L.basis_apply, smul_mul_assoc, map_smul, smul_eq_mul]

variable [Group Γ]

private theorem trace_mul_letter_letter_zero (h₂ : L.Grades .holant) (i j : Fin q)
    (hne : L.deg j ≠ (L.deg i)⁻¹) : trace (L.letter i * L.letter j) = 0 := by
  by_contra hz
  exact hne (L.degree_inv_of_pairing_ne_zero h₂ i j hz)

private theorem trace_mul_letter_zero (h₂ : L.Grades .holant) {f : Fin q → Qbar} {g : Γ}
    (hf : f ∈ L.degreeSpace g) (j : Fin q) (hj : L.deg j ≠ g⁻¹) :
    trace (f * L.letter j) = 0 := by
  rw [L.trace_mul_eq_sum]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : L.deg i = g
  · rw [L.trace_mul_letter_letter_zero h₂ i j (by simpa [hi] using hj), mul_zero]
  · rw [hf i hi, zero_mul]

omit [Group Γ] in
private theorem eq_zero_of_trace_mul_letters_zero (f : Fin q → Qbar)
    (h : ∀ i, trace (f * L.letter i) = 0) : f = 0 := by
  funext x
  have hpoint : trace (Pi.single x (1 : Qbar) * f) = 0 := by
    rw [L.trace_mul_eq_sum]
    simp [mul_comm _ f, h]
  simpa [trace, Pi.single_apply, ite_mul] using hpoint

private theorem trace_mul_projection (h₂ : L.Grades .holant) (g : Γ) (f : Fin q → Qbar)
    (j : Fin q) (hj : L.deg j = g⁻¹) :
    trace (L.degreeProjection g f * L.letter j) = trace (f * L.letter j) := by
  classical
  rw [L.trace_mul_eq_sum, L.trace_mul_eq_sum f]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : L.deg i = g
  · simp [L.coord_degreeProjection, hi]
  · have hne : L.deg j ≠ (L.deg i)⁻¹ := by
      rw [hj]
      exact fun eq => hi (inv_injective eq.symm)
    simp [L.coord_degreeProjection, hi, L.trace_mul_letter_letter_zero h₂ i j hne]

/-- The binary equality pairs a homogeneous space with the inverse degree. -/
private theorem mem_degreeSpace_iff_trace (h₂ : L.Grades .holant) (f : Fin q → Qbar) (g : Γ) :
    f ∈ L.degreeSpace g ↔ ∀ j, L.deg j ≠ g⁻¹ → trace (f * L.letter j) = 0 := by
  classical
  refine ⟨fun hf j hj => L.trace_mul_letter_zero h₂ hf j hj, ?_⟩
  intro ht i hi
  have hp : L.degreeProjection (L.deg i) f = 0 := by
    apply L.eq_zero_of_trace_mul_letters_zero
    intro j
    by_cases hj : L.deg j = (L.deg i)⁻¹
    · rw [L.trace_mul_projection h₂ _ _ _ hj]
      exact ht j (by rw [hj]; exact fun eq => hi (inv_injective eq))
    · exact L.trace_mul_letter_zero h₂ (L.degreeProjection_mem _ _) j hj
  have hcoord := congrArg (fun u => L.basis.repr u i) hp
  simpa [L.coord_degreeProjection] using hcoord

private theorem trace_letter_zero (h₁ : L.ReadsTrivially (equality Qbar q 1))
    (i : Fin q) (hi : L.deg i ≠ 1) :
    trace (L.letter i) = 0 := by
  by_contra hz
  exact hi (L.degree_eq_one_of_sum_ne_zero h₁ i hz)

private theorem trace_mul_three_letters_zero (h₃ : L.ReadsTrivially (equality Qbar q 3))
    (i j k : Fin q)
    (hk : L.deg k ≠ (L.deg i * L.deg j)⁻¹) :
    trace (L.letter i * (L.letter j * L.letter k)) = 0 := by
  by_contra hz
  let letters : Fin 3 → Fin q := ![k, j, i]
  have heval : (equality Qbar q 3).onLetters (fun l => L.letter (letters l)) =
      trace (L.letter i * (L.letter j * L.letter k)) := by
    calc
      _ = ∑ x, ∏ k : Fin 3, L.letter (letters k) x := equality_onLetters (by decide : 0 < 3) _
      _ = _ := by simp [Fin.prod_univ_succ, letters, trace, mul_comm, mul_assoc]
  have reads := h₃ letters (heval ▸ hz)
  change (List.ofFn fun l : Fin 3 => (L.deg (letters l))⁻¹).prod = 1 at reads
  have heq : (L.deg k)⁻¹ * ((L.deg j)⁻¹ * (L.deg i)⁻¹) = 1 := by
    simpa [letters, List.ofFn_succ] using reads
  rw [← mul_inv_rev] at heq
  exact hk (by simpa only [inv_inv] using congrArg Inv.inv (mul_inv_eq_one.mp heq))

private theorem one_mem_degreeSpace_of_one_two (h₁ : L.ReadsTrivially (equality Qbar q 1))
    (h₂ : L.Grades .holant) : (1 : Fin q → Qbar) ∈ L.degreeSpace 1 := by
  rw [L.mem_degreeSpace_iff_trace h₂]
  intro i hi
  rw [one_mul]
  exact L.trace_letter_zero h₁ i (by simpa using hi)

/-- The unary equality makes the constant function homogeneous of neutral degree. -/
theorem one_mem_degreeSpace (hc : L.Grades .csp) : (1 : Fin q → Qbar) ∈ L.degreeSpace 1 :=
  L.one_mem_degreeSpace_of_one_two (hc 1 (by decide)) (hc 2 (by decide))

private theorem mul_mem_degreeSpace_of_two_three (h₂ : L.Grades .holant)
    (h₃ : L.ReadsTrivially (equality Qbar q 3)) {g h : Γ} {f u : Fin q → Qbar}
    (hf : f ∈ L.degreeSpace g) (hu : u ∈ L.degreeSpace h) :
    f * u ∈ L.degreeSpace (g * h) := by
  rw [L.mem_degreeSpace_iff_trace h₂]
  intro k hk
  rw [mul_assoc, L.trace_mul_eq_sum]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : L.deg i = g
  · rw [mul_left_comm, L.trace_mul_eq_sum]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun j _ => ?_)
    by_cases hj : L.deg j = h
    · rw [mul_left_comm, L.trace_mul_three_letters_zero h₃ i j k (by simpa [hi, hj] using hk), mul_zero]
    · rw [hu j hj, zero_mul]
  · rw [hf i hi, zero_mul]

/-- The ternary equality makes the decomposition by degree multiplicative. -/
theorem mul_mem_degreeSpace (hc : L.Grades .csp) {g h : Γ} {f u : Fin q → Qbar}
    (hf : f ∈ L.degreeSpace g) (hu : u ∈ L.degreeSpace h) : f * u ∈ L.degreeSpace (g * h) :=
  L.mul_mem_degreeSpace_of_two_three (hc 2 (by decide)) (hc 3 (by decide)) hf hu

/-- The unary, binary and ternary equalities suffice to grade all CSP equalities. -/
theorem grades_csp_of_one_two_three (h₁ : L.ReadsTrivially (equality Qbar q 1))
    (h₂ : L.ReadsTrivially (equality Qbar q 2)) (h₃ : L.ReadsTrivially (equality Qbar q 3)) :
    L.Grades .csp := by
  have homogeneous (letters : List (Fin q)) :
      (letters.map L.letter).prod ∈ L.degreeSpace (letters.map L.deg).prod := by
    induction letters with
    | nil => exact L.one_mem_degreeSpace_of_one_two h₁ h₂
    | cons i letters ih =>
        exact L.mul_mem_degreeSpace_of_two_three h₂ h₃ (L.letter_mem_degreeSpace i) ih
  have trace_neutral {g : Γ} {f : Fin q → Qbar}
      (hf : f ∈ L.degreeSpace g) (htrace : trace f ≠ 0) : g = 1 := by
    by_contra hg
    apply htrace
    have writes : trace f = ∑ i, L.basis.repr f i * trace (L.letter i) := by
      simpa only [mul_one] using L.trace_mul_eq_sum f 1
    rw [writes]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : L.deg i = g
    · rw [L.trace_letter_zero h₁ i (hi.trans_ne hg), mul_zero]
    · rw [hf i hi, zero_mul]
  intro k hk letters hnz
  change Fin k → Fin q at letters
  change (List.ofFn fun j : Fin k => (L.deg (letters j))⁻¹).prod = 1
  let word := (List.ofFn letters).reverse
  have values : trace (word.map L.letter).prod ≠ 0 := by
    rw [show word = (List.ofFn letters).reverse from rfl, List.map_reverse,
      List.prod_reverse, List.map_ofFn, List.prod_ofFn]
    change (∑ x, (∏ i, L.letter (letters i)) x) ≠ 0
    rw [show (∑ x, (∏ i, L.letter (letters i)) x) = ∑ x, ∏ i, L.letter (letters i) x by
      simp only [Finset.prod_apply]]
    exact (equality_onLetters (by omega : 0 < k) (fun i => L.letter (letters i))) ▸ hnz
  have neutral := trace_neutral (homogeneous word) values
  simpa only [word, List.map_reverse, List.prod_reverse_noncomm, List.map_ofFn,
    Function.comp_def, inv_eq_one] using neutral

/-- The degree-one functions form a unital subalgebra of the algebra of functions. -/
noncomputable def neutralAlgebra (hc : L.Grades .csp) : Subalgebra Qbar (Fin q → Qbar) where
  carrier := L.degreeSpace 1
  mul_mem' hf hu := by simpa using L.mul_mem_degreeSpace hc hf hu
  add_mem' := (L.degreeSpace 1).add_mem
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (L.degreeSpace 1).smul_mem c (L.one_mem_degreeSpace hc)

/-- Points in the same block agree on every neutral function. -/
noncomputable def blockSetoid : Setoid (Fin q) where
  r x y := ∀ f ∈ L.degreeSpace 1, f x = f y
  iseqv := ⟨fun _ _ _ => rfl, fun h f hf => (h f hf).symm,
    fun h h' f hf => (h f hf).trans (h' f hf)⟩

/-- The blocks of a lettering. -/
abbrev Block := Quotient L.blockSetoid

/-- The block containing the given point of the domain. -/
noncomputable def blockOf (x : Fin q) : L.Block := Quotient.mk _ x

theorem blockOf_surjective : Function.Surjective L.blockOf := Quotient.mk_surjective

instance : Finite L.Block := Finite.of_surjective _ L.blockOf_surjective

/-- The domain points in a given block. -/
abbrev BlockPoints (b : L.Block) := {x : Fin q // L.blockOf x = b}

/-- The indicator of a block in the function algebra. -/
noncomputable def blockIndicator (b : L.Block) (x : Fin q) : Qbar :=
  if L.blockOf x = b then 1 else 0

private theorem eq_on_block_of_mem_neutral {x y : Fin q} (hxy : L.blockOf x = L.blockOf y)
    {f : Fin q → Qbar} (hf : f ∈ L.degreeSpace 1) : f x = f y := by
  have h := Quotient.exact hxy
  exact h f hf

private theorem normalized_separator (hc : L.Grades .csp) (x y : Fin q)
    (hxy : L.blockOf x ≠ L.blockOf y) :
    ∃ f ∈ L.degreeSpace 1, f x = 1 ∧ f y = 0 := by
  have h : ¬ ∀ f ∈ L.degreeSpace 1, f x = f y := fun h => hxy (Quotient.sound h)
  push Not at h
  obtain ⟨f, hf, hne⟩ := h
  refine ⟨(f x - f y)⁻¹ • (f - f y • (1 : Fin q → Qbar)), ?_, ?_, ?_⟩
  · exact (L.degreeSpace 1).smul_mem _ ((L.degreeSpace 1).sub_mem hf
      ((L.degreeSpace 1).smul_mem _ (L.one_mem_degreeSpace hc)))
  · simp [smul_eq_mul, inv_mul_cancel₀ (sub_ne_zero.mpr hne)]
  · simp [smul_eq_mul]

/-- Each block indicator is a product of neutral functions separating points. -/
theorem blockIndicator_mem (hc : L.Grades .csp) (b : L.Block) :
    L.blockIndicator b ∈ L.degreeSpace 1 := by
  obtain ⟨x, rfl⟩ := L.blockOf_surjective b
  let others := {y : Fin q // L.blockOf y ≠ L.blockOf x}
  have hs (y : others) := L.normalized_separator hc x y.1 (Ne.symm y.2)
  choose f hf hone hzero using hs
  have hp : L.blockIndicator (L.blockOf x) = ∏ y : others, f y := by
    funext z
    rw [blockIndicator, Finset.prod_apply]
    by_cases hz : L.blockOf z = L.blockOf x
    · rw [ite_eq_left hz]
      symm
      exact Finset.prod_eq_one fun y _ => (L.eq_on_block_of_mem_neutral hz (hf y)).trans (hone y)
    · rw [ite_eq_right hz]
      exact (Finset.prod_eq_zero (Finset.mem_univ (⟨z, hz⟩ : others)) (hzero ⟨z, hz⟩)).symm
  rw [hp]
  exact (L.neutralAlgebra hc).prod_mem (fun y _ => hf y)

private theorem blockIndicator_ne_zero (b : L.Block) : L.blockIndicator b ≠ 0 := by
  obtain ⟨x, hx⟩ := L.blockOf_surjective b
  intro h
  have he := congrFun h x
  simp [blockIndicator, hx] at he

/-- A homogeneous function whose support is contained in one block. -/
def BlockHomogeneous (b : L.Block) (g : Γ) (f : Fin q → Qbar) : Prop :=
  f ∈ L.degreeSpace g ∧ ∀ x, L.blockOf x ≠ b → f x = 0

private theorem blockIndicator_mul_mem (hc : L.Grades .csp) {b : L.Block} {g : Γ}
    {f : Fin q → Qbar} (hf : f ∈ L.degreeSpace g) :
    L.BlockHomogeneous b g (L.blockIndicator b * f) := by
  refine ⟨?_, fun x hx => ?_⟩
  · simpa using L.mul_mem_degreeSpace hc (L.blockIndicator_mem hc b) hf
  · simp [blockIndicator, hx]

private theorem blockHomogeneous_mul (hc : L.Grades .csp) {b : L.Block} {g h : Γ}
    {f u : Fin q → Qbar} (hf : L.BlockHomogeneous b g f) (hu : L.BlockHomogeneous b h u) :
    L.BlockHomogeneous b (g * h) (f * u) := by
  exact ⟨L.mul_mem_degreeSpace hc hf.1 hu.1, fun x hx => by simp [hf.2 x hx]⟩

private theorem blockIndicator_mul_eq {b : L.Block} {g : Γ} {f : Fin q → Qbar}
    (hf : L.BlockHomogeneous b g f) : L.blockIndicator b * f = f := by
  funext x
  by_cases hx : L.blockOf x = b
  · simp [blockIndicator, hx]
  · simp [blockIndicator, hx, hf.2 x hx]

private theorem blockHomogeneous_smul {b : L.Block} {g : Γ} {f : Fin q → Qbar}
    (hf : L.BlockHomogeneous b g f) (c : Qbar) : L.BlockHomogeneous b g (c • f) := by
  exact ⟨(L.degreeSpace g).smul_mem c hf.1, fun x hx => by simp [hf.2 x hx]⟩

/-- The neutral part on a block is the line spanned by its indicator. -/
theorem block_neutral_eq_smul_indicator {b : L.Block} {f : Fin q → Qbar}
    (hf : L.BlockHomogeneous b 1 f) : ∃ c : Qbar, f = c • L.blockIndicator b := by
  obtain ⟨x, hx⟩ := L.blockOf_surjective b
  refine ⟨f x, funext fun y => ?_⟩
  by_cases hy : L.blockOf y = b
  · simpa [blockIndicator, hy] using L.eq_on_block_of_mem_neutral (hy.trans hx.symm) hf.1
  · simp [blockIndicator, hy, hf.2 y hy]

/-- Every nonzero homogeneous function on a block has a homogeneous inverse there. -/
theorem exists_block_inverse (hc : L.Grades .csp) {b : L.Block} {g : Γ} {f : Fin q → Qbar}
    (hf : L.BlockHomogeneous b g f) (hn : f ≠ 0) :
    ∃ u, L.BlockHomogeneous b g⁻¹ u ∧ f * u = L.blockIndicator b := by
  obtain ⟨j, hj⟩ : ∃ j, trace (f * L.letter j) ≠ 0 := by
    by_contra! hz
    exact hn (L.eq_zero_of_trace_mul_letters_zero f hz)
  have hd : L.deg j = g⁻¹ := by
    by_contra h
    exact hj (L.trace_mul_letter_zero (hc 2 (by decide)) hf.1 j h)
  let u := L.blockIndicator b * L.letter j
  have hu : L.BlockHomogeneous b g⁻¹ u := by
    rw [← hd]
    exact L.blockIndicator_mul_mem hc (L.letter_mem_degreeSpace j)
  have hfu : f * u = f * L.letter j := by
    dsimp [u]
    rw [← mul_assoc, mul_comm f _, L.blockIndicator_mul_eq hf]
  have hneutral : L.BlockHomogeneous b 1 (f * u) := by
    simpa using L.blockHomogeneous_mul hc hf hu
  obtain ⟨c, hmul⟩ := L.block_neutral_eq_smul_indicator hneutral
  have hcnz : c ≠ 0 := by
    intro hz
    apply hj
    rw [← hfu, hmul, hz, zero_smul, map_zero]
  refine ⟨c⁻¹ • u, L.blockHomogeneous_smul hu _, ?_⟩
  rw [mul_smul_comm, hmul, smul_smul, inv_mul_cancel₀ hcnz, one_smul]

private theorem block_nonzero_at (hc : L.Grades .csp) {b : L.Block} {g : Γ} {f : Fin q → Qbar}
    (hf : L.BlockHomogeneous b g f) (hn : f ≠ 0) (x : L.BlockPoints b) : f x ≠ 0 := by
  obtain ⟨u, _, hmul⟩ := L.exists_block_inverse hc hf hn
  intro hz
  have h := congrFun hmul x.val
  simp [blockIndicator, x.property, hz] at h

/-- Each nonzero homogeneous space on a block is one-dimensional. -/
theorem block_homogeneous_proportional (hc : L.Grades .csp) {b : L.Block} {g : Γ}
    {f v : Fin q → Qbar} (hf : L.BlockHomogeneous b g f) (hn : f ≠ 0)
    (hv : L.BlockHomogeneous b g v) : ∃ c : Qbar, v = c • f := by
  obtain ⟨u, hu, hmul⟩ := L.exists_block_inverse hc hf hn
  have hneutral : L.BlockHomogeneous b 1 (u * v) := by
    simpa using L.blockHomogeneous_mul hc hu hv
  obtain ⟨c, h⟩ := L.block_neutral_eq_smul_indicator hneutral
  refine ⟨c, ?_⟩
  calc
    v = (f * u) * v := by rw [hmul, L.blockIndicator_mul_eq hv]
    _ = f * (u * v) := mul_assoc _ _ _
    _ = c • f := by rw [h, mul_smul_comm, mul_comm f _, L.blockIndicator_mul_eq hf]

omit [Group Γ] in
private theorem degree_eq_of_nonzero {g h : Γ} {f : Fin q → Qbar}
    (hf : f ∈ L.degreeSpace g) (hh : f ∈ L.degreeSpace h) (hn : f ≠ 0) : g = h := by
  obtain ⟨i, hi⟩ := L.exists_nonzero_coord hn
  have hg : L.deg i = g := by by_contra hne; exact hi (hf i hne)
  have hh' : L.deg i = h := by by_contra hne; exact hi (hh i hne)
  exact hg.symm.trans hh'

private theorem blockIndicator_homogeneous (hc : L.Grades .csp) (b : L.Block) :
    L.BlockHomogeneous b 1 (L.blockIndicator b) :=
  ⟨L.blockIndicator_mem hc b, fun x hx => by simp [blockIndicator, hx]⟩

private theorem block_mul_nonzero (hc : L.Grades .csp) {b : L.Block} {g h : Γ}
    {f u : Fin q → Qbar} (hf : L.BlockHomogeneous b g f) (hu : L.BlockHomogeneous b h u)
    (hfne : f ≠ 0) (hune : u ≠ 0) : f * u ≠ 0 := by
  obtain ⟨x, hx⟩ := L.blockOf_surjective b
  intro hzero
  have he := congrFun hzero x
  exact (mul_ne_zero (L.block_nonzero_at hc hf hfne ⟨x, hx⟩)
    (L.block_nonzero_at hc hu hune ⟨x, hx⟩)) he

/-- The degrees occurring on a block form a subgroup of the degree group. -/
noncomputable def blockGroup (hc : L.Grades .csp) (b : L.Block) : Subgroup Γ where
  carrier := {g | ∃ f, f ≠ 0 ∧ L.BlockHomogeneous b g f}
  one_mem' := by
    exact ⟨L.blockIndicator b, L.blockIndicator_ne_zero b, L.blockIndicator_homogeneous hc b⟩
  mul_mem' := by
    rintro g h ⟨f, hfne, hf⟩ ⟨u, hune, hu⟩
    exact ⟨f * u, L.block_mul_nonzero hc hf hu hfne hune, L.blockHomogeneous_mul hc hf hu⟩
  inv_mem' := by
    rintro g ⟨f, hfne, hf⟩
    obtain ⟨u, hu, hmul⟩ := L.exists_block_inverse hc hf hfne
    refine ⟨u, fun hz => L.blockIndicator_ne_zero b ?_, hu⟩
    rw [hz, mul_zero] at hmul
    exact hmul.symm

theorem blockGroup_commutes (hc : L.Grades .csp) (b : L.Block) {g h : Γ}
    (hg : g ∈ L.blockGroup hc b) (hh : h ∈ L.blockGroup hc b) : g * h = h * g := by
  obtain ⟨f, hfne, hf⟩ := hg
  obtain ⟨u, hune, hu⟩ := hh
  have hfu := (L.blockHomogeneous_mul hc hf hu).1
  have huf := (L.blockHomogeneous_mul hc hu hf).1
  rw [mul_comm u f] at huf
  exact L.degree_eq_of_nonzero hfu huf (L.block_mul_nonzero hc hf hu hfne hune)

@[instance_reducible] noncomputable def blockGroupCommGroup (hc : L.Grades .csp) (b : L.Block) :
    CommGroup ↥(L.blockGroup hc b) :=
  { (inferInstance : Group ↥(L.blockGroup hc b)) with
    mul_comm := fun g h => Subtype.ext (L.blockGroup_commutes hc b g.property h.property) }

instance blockGroupFinite (hc : L.Grades .csp) (b : L.Block) : Finite (L.blockGroup hc b) := by
  have hsubset : (L.blockGroup hc b : Set Γ) ⊆ Set.range L.deg := by
    rintro g ⟨f, hfne, hf⟩
    obtain ⟨i, hi⟩ := L.exists_nonzero_coord hfne
    exact ⟨i, by by_contra hn; exact hi (hf.1 i hn)⟩
  exact ((Set.finite_range L.deg).subset hsubset).to_subtype

/-- A block has as many degrees as it has points. -/
theorem natCard_blockGroup (hc : L.Grades .csp) (b : L.Block) :
    Nat.card (L.blockGroup hc b) = Nat.card (L.BlockPoints b) := by
  let D := L.blockGroup hc b
  let : Fintype D := Fintype.ofFinite _
  have hw : ∀ g : D, ∃ f, f ≠ 0 ∧ L.BlockHomogeneous b g.val f := fun g => g.property
  choose f fnz fh using hw
  let v (g : D) (x : L.BlockPoints b) := f g x.val
  have independent : LinearIndependent Qbar v := by
    rw [Fintype.linearIndependent_iff]
    intro c hz g
    have hsum : ∑ h : D, c h • f h = 0 := by
      funext x
      by_cases hx : L.blockOf x = b
      · simpa [v, Finset.sum_apply] using congrFun hz (⟨x, hx⟩ : L.BlockPoints b)
      · simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply]
        exact Finset.sum_eq_zero fun h _ => by rw [(fh h).2 x hx, smul_zero]
    obtain ⟨i, hi⟩ := L.exists_nonzero_coord (fnz g)
    have hd : L.deg i = g.val := by by_contra hne; exact hi ((fh g).1 i hne)
    have hcoord := congrArg (L.basis.coord i) hsum
    simp only [map_sum, map_smul, map_zero, Module.Basis.coord_apply, smul_eq_mul] at hcoord
    rw [Finset.sum_eq_single g] at hcoord
    · exact (mul_eq_zero.mp hcoord).resolve_right hi
    · intro h _ hne
      have hdeg : L.deg i ≠ h.val := fun he => hne (Subtype.ext (he.symm.trans hd))
      rw [(fh h).1 i hdeg, mul_zero]
    · simp
  have restricted_letter (i : Fin q) : (fun x : L.BlockPoints b => L.letter i x.val) ∈
      Submodule.span Qbar (Set.range v) := by
    let u := L.blockIndicator b * L.letter i
    have hu : L.BlockHomogeneous b (L.deg i) u := L.blockIndicator_mul_mem hc (L.letter_mem_degreeSpace i)
    have he (x : L.BlockPoints b) : u x.val = L.letter i x.val := by simp [u, blockIndicator, x.property]
    by_cases huz : u = 0
    · have hz : (fun x : L.BlockPoints b => L.letter i x.val) = 0 := by
        funext x
        simp [← he x, huz]
      rw [hz]
      exact Submodule.zero_mem _
    · let g : D := ⟨L.deg i, ⟨u, huz, hu⟩⟩
      obtain ⟨c, hprop⟩ := L.block_homogeneous_proportional hc (fh g) (fnz g) hu
      have h : (fun x : L.BlockPoints b => L.letter i x.val) = c • v g := by
        funext x
        rw [← he x]
        exact congrFun hprop x.val
      rw [h]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩)
  have spans : Submodule.span Qbar (Set.range v) = ⊤ := by
    apply top_unique
    intro u _
    let w (x : Fin q) := if hx : L.blockOf x = b then u ⟨x, hx⟩ else 0
    have he : u = ∑ i, L.basis.repr w i • (fun x : L.BlockPoints b => L.letter i x.val) := by
      funext x
      simpa [Finset.sum_apply, w, x.property] using (congrFun (L.basis.sum_repr w) x.val).symm
    rw [he]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (restricted_letter i)
  have hcard := Module.finrank_eq_card_basis (Module.Basis.mk independent spans.ge)
  simpa [Nat.card_eq_fintype_card, D] using hcard.symm

/-- Every letter has its degree in some block group. -/
theorem degree_mem_blockGroup (hc : L.Grades .csp) (i : Fin q) :
    ∃ b, L.deg i ∈ L.blockGroup hc b := by
  obtain ⟨x, hx⟩ : ∃ x, L.letter i x ≠ 0 := by
    by_contra! hz
    exact L.independent.ne_zero i (funext hz)
  let b := L.blockOf x
  refine ⟨b, L.blockIndicator b * L.letter i, ?_, L.blockIndicator_mul_mem hc (L.letter_mem_degreeSpace i)⟩
  intro hzero
  apply hx
  simpa [blockIndicator, b] using congrFun hzero x

/-- The subgroups on the blocks generate the group generated by the letters. -/
theorem closure_iUnion_blockGroup (hc : L.Grades .csp)
    (generates : Subgroup.closure (Set.range L.deg) = ⊤) :
    Subgroup.closure (⋃ b, (L.blockGroup hc b : Set Γ)) = ⊤ := by
  apply top_unique
  rw [← generates, Subgroup.closure_le]
  rintro _ ⟨i, rfl⟩
  obtain ⟨b, hb⟩ := L.degree_mem_blockGroup hc i
  exact Subgroup.subset_closure (Set.mem_iUnion.mpr ⟨b, hb⟩)

/-- Grading the first three equalities partitions the domain into blocks with
generating finite abelian subgroups of the corresponding orders. -/
theorem csp_block_subgroups (generates : Subgroup.closure (Set.range L.deg) = ⊤)
    (first : L.ReadsTrivially (equality Qbar q 1))
    (second : L.ReadsTrivially (equality Qbar q 2))
    (third : L.ReadsTrivially (equality Qbar q 3)) :
    Function.Surjective L.blockOf ∧ ∃ H : L.Block → Subgroup Γ,
      (∀ b, Finite (H b) ∧ Nat.card (H b) = Nat.card (L.BlockPoints b) ∧
        ∀ g ∈ H b, ∀ h ∈ H b, g * h = h * g) ∧
      Subgroup.closure (⋃ b, (H b : Set Γ)) = ⊤ := by
  let grades := L.grades_csp_of_one_two_three first second third
  exact ⟨L.blockOf_surjective, L.blockGroup grades,
    fun b => ⟨inferInstance, L.natCard_blockGroup grades b, fun _ hg _ hh => L.blockGroup_commutes grades b hg hh⟩,
    L.closure_iUnion_blockGroup grades generates⟩

/-- The sum of the block-group orders is the number of domain values. -/
theorem sum_natCard_blockGroup (hc : L.Grades .csp) [Fintype L.Block] :
    ∑ b : L.Block, Nat.card (L.blockGroup hc b) = q := by
  simp_rw [L.natCard_blockGroup hc, Nat.card_eq_fintype_card]
  simpa only [Fintype.card_sigma, Fintype.card_fin] using
    Fintype.card_congr (Equiv.sigmaFiberEquiv L.blockOf)

end Undec.Lettering

namespace Undec

/-- A CSP degree group is a quotient of the free product of the groups on its blocks. -/
theorem cspAlphabet (q : ℕ) (Γ : Type) [Group Γ] (h : Occurs .csp q Γ) :
    ∃ (m : ℕ) (A : Fin m → Type) (_ : ∀ k, CommGroup (A k))
      (_ : ∀ k, Finite (A k)), ∑ k, Nat.card (A k) = q ∧
      ∃ f : Monoid.CoprodI A →* Γ, Function.Surjective f := by
  obtain ⟨L, generates, grades⟩ := h
  let : Fintype L.Block := Fintype.ofFinite _
  let e := Fintype.equivFin L.Block
  let m := Fintype.card L.Block
  let A (k : Fin m) := ↥(L.blockGroup grades (e.symm k))
  let comm (k : Fin m) : CommGroup (A k) := L.blockGroupCommGroup grades (e.symm k)
  let fint (k : Fin m) : Finite (A k) := L.blockGroupFinite grades (e.symm k)
  have hsum : ∑ k : Fin m, Nat.card (A k) = q := by
    rw [← L.sum_natCard_blockGroup grades]
    exact (Fintype.sum_equiv e (fun b => Nat.card (L.blockGroup grades b))
      (fun k => Nat.card (A k)) (by intro b; simp [A])).symm
  let f : Monoid.CoprodI A →* Γ := Monoid.CoprodI.lift fun k => (L.blockGroup grades (e.symm k)).subtype
  refine ⟨m, A, comm, fint, hsum, f, MonoidHom.range_eq_top.mp ?_⟩
  apply top_unique
  rw [← L.closure_iUnion_blockGroup grades generates, Subgroup.closure_le]
  intro g hg
  obtain ⟨b, hb⟩ := Set.mem_iUnion.mp hg
  have hi : g ∈ L.blockGroup grades (e.symm (e b)) := by simpa using hb
  let d : A (e b) := ⟨g, hi⟩
  exact ⟨Monoid.CoprodI.of d, Monoid.CoprodI.lift_of _ d⟩

/-- Every element of a finite subgroup of order at most one is the identity. -/
theorem eq_one_of_subgroup_card_le_one {Γ : Type} [Group Γ]
    (H : Subgroup Γ) [Finite H] (hcard : Nat.card H ≤ 1) {g : Γ} (hg : g ∈ H) : g = 1 := by
  let : Fintype H := Fintype.ofFinite H
  let : Subsingleton H := Fintype.card_le_one_iff_subsingleton.mp (by
    simpa only [Nat.card_eq_fintype_card] using hcard)
  exact congrArg Subtype.val (Subsingleton.elim (⟨g, hg⟩ : H) 1)

/-- A subgroup of order two consists of the identity and an involution. -/
theorem subgroup_card_two {Γ : Type} [Group Γ] (H : Subgroup Γ) [Finite H]
    (hcard : Nat.card H = 2) : ∃ a : Γ, a * a = 1 ∧ ∀ g ∈ H, g = 1 ∨ g = a := by
  classical
  let : Fintype H := Fintype.ofFinite H
  have h : (Finset.univ : Finset H).card = 2 := by
    simpa only [Nat.card_eq_fintype_card, Finset.card_univ] using hcard
  obtain ⟨u, v, _, huv⟩ := Finset.card_eq_two.mp h
  have every (g : H) : g = u ∨ g = v := by
    have hg := Finset.mem_univ g
    simpa only [huv, Finset.mem_insert, Finset.mem_singleton] using hg
  obtain ⟨a, ha⟩ : ∃ a : H, ∀ g : H, g = 1 ∨ g = a := by
    rcases every 1 with he | he
    · exact ⟨v, fun g => by simpa only [← he] using every g⟩
    · exact ⟨u, fun g => by simpa only [← he, or_comm] using every g⟩
  have hsq : a ^ 2 = 1 := by simpa only [hcard] using pow_card_eq_one' (x := a)
  refine ⟨a.val, congrArg Subtype.val (by simpa only [pow_two] using hsq), ?_⟩
  intro g hg
  exact (ha ⟨g, hg⟩).imp (congrArg Subtype.val) (congrArg Subtype.val)

/-- At most four values in planar CSP can grade only virtually abelian groups. -/
theorem csp_small_virtuallyAbelian {q : ℕ} {Γ : Type} [Group Γ]
    (hq : q ≤ 4) (h : Occurs .csp q Γ) : VirtuallyAbelian Γ := by
  classical
  obtain ⟨L, generates, grades⟩ := h
  let : Fintype L.Block := Fintype.ofFinite _
  let size (b : L.Block) := Nat.card (L.blockGroup grades b)
  have hsum : ∑ b, size b = q := L.sum_natCard_blockGroup grades
  by_cases large : ∃ b, 3 ≤ size b
  · obtain ⟨b, hb⟩ := large
    have small (c : L.Block) (hcb : c ≠ b) : size c ≤ 1 := by
      have hpair : size c + size b ≤ q := calc
        _ = ∑ d ∈ ({c, b} : Finset L.Block), size d := (Finset.sum_pair hcb).symm
        _ ≤ ∑ d, size d := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        _ = q := hsum
      omega
    have top : L.blockGroup grades b = ⊤ := by
      apply top_unique
      rw [← generates, Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      change L.deg i ∈ L.blockGroup grades b
      obtain ⟨c, hc⟩ := L.degree_mem_blockGroup grades i
      by_cases hcb : c = b
      · simpa only [hcb] using hc
      · rw [eq_one_of_subgroup_card_le_one _ (small c hcb) hc]
        exact Subgroup.one_mem _
    refine ⟨⊤, inferInstance, fun g _ g' _ => L.blockGroup_commutes grades b ?_ ?_⟩ <;>
      rw [top] <;> exact Subgroup.mem_top _
  · let active := Finset.univ.filter fun b : L.Block => 2 ≤ size b
    have active_card : active.card ≤ 2 := by
      have hweight : active.card * 2 ≤ q := calc
        _ = ∑ _ ∈ active, (2 : ℕ) := by simp
        _ ≤ ∑ b ∈ active, size b := Finset.sum_le_sum fun b hb => (Finset.mem_filter.mp hb).2
        _ ≤ ∑ b, size b := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        _ = q := hsum
      omega
    have active_group (b : L.Block) (hb : b ∈ active) :
        ∃ a : Γ, a * a = 1 ∧ ∀ g ∈ L.blockGroup grades b, g = 1 ∨ g = a := by
      have hle : size b ≤ 2 := by by_contra! hl; exact large ⟨b, hl⟩
      have hge : 2 ≤ size b := (Finset.mem_filter.mp hb).2
      exact subgroup_card_two _ (le_antisymm hle hge)
    obtain ⟨a, b, ha, hb, cover⟩ : ∃ a b : Γ, a * a = 1 ∧ b * b = 1 ∧
        ∀ c ∈ active, ∀ g ∈ L.blockGroup grades c, g = 1 ∨ g = a ∨ g = b := by
      have alternatives : active.card = 0 ∨ active.card = 1 ∨ active.card = 2 := by omega
      rcases alternatives with hzero | hone | htwo
      · refine ⟨1, 1, one_mul _, one_mul _, ?_⟩
        rw [Finset.card_eq_zero.mp hzero]
        simp
      · obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hone
        obtain ⟨a, ha, hcover⟩ := active_group c (by simp [hc])
        refine ⟨a, 1, ha, one_mul _, fun d hd g hg => ?_⟩
        have hdc : d = c := by simpa only [hc, Finset.mem_singleton] using hd
        subst d
        exact (hcover g hg).imp_right Or.inl
      · obtain ⟨c, d, _, hcd⟩ := Finset.card_eq_two.mp htwo
        obtain ⟨a, ha, hca⟩ := active_group c (by simp [hcd])
        obtain ⟨b, hb, hdb⟩ := active_group d (by simp [hcd])
        refine ⟨a, b, ha, hb, fun e he g hg => ?_⟩
        have hecd : e = c ∨ e = d := by simpa only [hcd, Finset.mem_insert, Finset.mem_singleton] using he
        rcases hecd with rfl | rfl
        · exact (hca g hg).imp_right Or.inl
        · exact (hdb g hg).imp_right Or.inr
    apply virtuallyAbelian_of_two_involutions a b ha hb
    apply top_unique
    rw [← generates, Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    obtain ⟨c, hc⟩ := L.degree_mem_blockGroup grades i
    by_cases hactive : c ∈ active
    · rcases cover c hactive _ hc with hone | ha | hb
      · rw [hone]
        exact Subgroup.one_mem _
      · exact Subgroup.subset_closure (by simp [ha])
      · exact Subgroup.subset_closure (by simp [hb])
    · have hsmall : size c ≤ 1 := by
        by_contra! hl
        exact hactive (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩)
      rw [eq_one_of_subgroup_card_le_one _ hsmall hc]
      exact Subgroup.one_mem _

end Undec
