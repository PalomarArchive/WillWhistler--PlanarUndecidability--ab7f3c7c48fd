module

public import Mathlib.GroupTheory.CoprodI

/-! Binary free products with the normal-form API of Mathlib's indexed coproduct. -/

@[expose] public section

namespace Undec.BinaryCoproduct

open Monoid.CoprodI (of)

universe u

/-- The left and right group indexed by `false` and `true`. -/
def Factor (L R : Type u) : Bool → Type u
  | false => L
  | true => R

instance (L R : Type u) [Group L] [Group R] (b : Bool) : Group (Factor L R b) := by
  cases b
  · exact ‹Group L›
  · exact ‹Group R›

abbrev Product (L R : Type u) [Group L] [Group R] := Monoid.CoprodI (Factor L R)

variable {L R : Type u} [Group L] [Group R]

def left : L →* Product L R := of (M := Factor L R) (i := false)

def right : R →* Product L R := of (M := Factor L R) (i := true)

theorem left_injective : Function.Injective (left : L →* Product L R) :=
  Monoid.CoprodI.of_injective (M := Factor L R) false

theorem right_injective : Function.Injective (right : R →* Product L R) :=
  Monoid.CoprodI.of_injective (M := Factor L R) true

private def liftFactors {G : Type*} [Monoid G] (f : L →* G) (g : R →* G) :
    (b : Bool) → Factor L R b →* G
  | false => f
  | true => g

/-- Build a map out of the binary free product. -/
def lift {G : Type*} [Monoid G] (f : L →* G) (g : R →* G) : Product L R →* G :=
  Monoid.CoprodI.lift (fun
    | false => f
    | true => g)

@[simp] theorem lift_left {G : Type*} [Monoid G] (f : L →* G) (g : R →* G) (x : L) :
    lift f g (left x) = f x := Monoid.CoprodI.lift_of (liftFactors f g) (i := false) x

@[simp] theorem lift_right {G : Type*} [Monoid G] (f : L →* G) (g : R →* G) (x : R) :
    lift f g (right x) = g x := Monoid.CoprodI.lift_of (liftFactors f g) (i := true) x

theorem hom_ext {G : Type*} [Monoid G] {f g : Product L R →* G}
    (hl : f.comp left = g.comp left) (hr : f.comp right = g.comp right) : f = g := by
  apply Monoid.CoprodI.ext_hom
  intro i
  cases i
  · exact hl
  · exact hr

theorem range_le_of_factors {G : Type*} [Group G] (f : Product L R →* G) (S : Subgroup G)
    (hl : ∀ a, f (left a) ∈ S) (hr : ∀ b, f (right b) ∈ S) : f.range ≤ S := by
  rintro _ ⟨x, rfl⟩
  induction x using Monoid.CoprodI.induction_on with
  | one => rw [map_one]; exact S.one_mem
  | of i a =>
    cases i
    · exact hl a
    · exact hr a
  | mul a b ha hb => rw [map_mul]; exact S.mul_mem ha hb

/-- The index of the factor supplying a syllable. -/
def side : L ⊕ R → Bool
  | .inl _ => false
  | .inr _ => true

def Nontrivial : L ⊕ R → Prop
  | .inl g => g ≠ 1
  | .inr h => h ≠ 1

/-- A normal expression alternates nonidentity syllables from the two factors. -/
def IsReduced (l : List (L ⊕ R)) : Prop :=
  (∀ a ∈ l, Nontrivial a) ∧ l.IsChain fun a b => side a ≠ side b

def syllable : L ⊕ R → Product L R
  | .inl g => left g
  | .inr h => right h

def product (l : List (L ⊕ R)) : Product L R := (l.map syllable).prod

@[simp] theorem product_nil : product ([] : List (L ⊕ R)) = 1 := rfl

@[simp] theorem product_cons (a : L ⊕ R) (l : List (L ⊕ R)) :
    product (a :: l) = syllable a * product l := rfl

@[simp] theorem product_append (l r : List (L ⊕ R)) : product (l ++ r) = product l * product r := by
  simp [product]

@[simp] theorem syllable_left (g : L) : syllable (.inl g : L ⊕ R) = left g := rfl

@[simp] theorem syllable_right (h : R) : syllable (.inr h : L ⊕ R) = right h := rfl

private def toSigma : L ⊕ R → Σ b, Factor L R b
  | .inl g => ⟨false, g⟩
  | .inr h => ⟨true, h⟩

private def ofSigma : (Σ b, Factor L R b) → L ⊕ R
  | ⟨false, g⟩ => .inl g
  | ⟨true, h⟩ => .inr h

omit [Group L] [Group R] in
private theorem toSigma_injective : Function.Injective (toSigma : L ⊕ R → _) :=
  Function.LeftInverse.injective (g := ofSigma) (fun a => by cases a <;> rfl)

omit [Group L] [Group R] in
@[simp] private theorem toSigma_ofSigma (a : Σ b, Factor L R b) : toSigma (ofSigma a) = a := by
  obtain ⟨b, a⟩ := a
  cases b <;> rfl

omit [Group L] [Group R] in
private theorem toSigma_fst (a : L ⊕ R) : (toSigma a).1 = side a := by cases a <;> rfl

private def normalWord (l : List (L ⊕ R)) (hl : IsReduced l) : Monoid.CoprodI.Word (Factor L R) where
  toList := l.map toSigma
  ne_one := by
    rintro _ ha
    obtain ⟨a, hmem, rfl⟩ := List.mem_map.mp ha
    have hn := hl.1 a hmem
    cases a <;> exact hn
  chain_ne := by
    rw [List.isChain_map]
    simpa only [toSigma_fst] using hl.2

private theorem prod_normalWord (l : List (L ⊕ R)) (hl : IsReduced l) :
    (normalWord l hl).prod = product l := by
  simp only [Monoid.CoprodI.Word.prod, normalWord, product, List.map_map]
  congr 2
  funext a
  cases a <;> rfl

/-- Distinct reduced expressions represent distinct elements of the free product. -/
theorem eq_of_product_eq {l r : List (L ⊕ R)} (hl : IsReduced l) (hr : IsReduced r)
    (h : product l = product r) : l = r := by
  classical
  let _ (i : Bool) : DecidableEq (Factor L R i) := Classical.decEq _
  let e := Monoid.CoprodI.Word.equiv (M := Factor L R)
  have hp : e.symm (normalWord l hl) = e.symm (normalWord r hr) :=
    (prod_normalWord l hl).trans (h.trans (prod_normalWord r hr).symm)
  exact (List.map_injective_iff.mpr toSigma_injective)
    (congrArg Monoid.CoprodI.Word.toList (e.symm.injective hp))

/-- Every element of the binary free product admits a reduced expression. -/
theorem exists_reduced_word (x : Product L R) : ∃ l, IsReduced l ∧ product l = x := by
  classical
  let _ (i : Bool) : DecidableEq (Factor L R i) := Classical.decEq _
  let e := Monoid.CoprodI.Word.equiv (M := Factor L R)
  let w := e x
  let l := w.toList.map ofSigma
  have hl : IsReduced l := by
    constructor
    · intro a ha
      obtain ⟨⟨b, q⟩, hq, rfl⟩ := List.mem_map.mp ha
      have hn := w.ne_one ⟨b, q⟩ hq
      cases b <;> exact hn
    · change (w.toList.map ofSigma).IsChain _
      rw [List.isChain_map]
      exact w.chain_ne.imp (fun a b hab => by simpa only [← toSigma_fst, toSigma_ofSigma] using hab)
  have he : normalWord l hl = w := by
    apply Monoid.CoprodI.Word.ext
    simp [normalWord, l, List.map_map, Function.comp_def]
  exact ⟨l, hl, (prod_normalWord l hl).symm.trans (he ▸ e.symm_apply_apply x)⟩

section Map

variable {L' R' : Type u} [Group L'] [Group R']

/-- Apply homomorphisms to the two factors of a binary free product. -/
def productMap (f : L →* L') (g : R →* R') : Product L R →* Product L' R' :=
  lift (left.comp f) (right.comp g)

@[simp] theorem productMap_left (f : L →* L') (g : R →* R') (x : L) :
    productMap f g (left x) = left (f x) := by simp [productMap]

@[simp] theorem productMap_right (f : L →* L') (g : R →* R') (x : R) :
    productMap f g (right x) = right (g x) := by simp [productMap]

theorem isReduced_map (f : L →* L') (g : R →* R')
    (hf : Function.Injective f) (hg : Function.Injective g)
    {l : List (L ⊕ R)} (hl : IsReduced l) : IsReduced (l.map (Sum.map f g)) := by
  constructor
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    have hn := hl.1 b hb
    cases b with
    | inl x => exact fun he => hn (hf (he.trans (map_one f).symm))
    | inr y => exact fun he => hn (hg (he.trans (map_one g).symm))
  · rw [List.isChain_map]
    exact hl.2.imp (fun a b h => by cases a <;> cases b <;> exact h)

@[simp] theorem product_map (f : L →* L') (g : R →* R') (l : List (L ⊕ R)) :
    product (l.map (Sum.map f g)) = productMap f g (product l) := by
  induction l with
  | nil => simp
  | cons a l ih => cases a <;> simp [ih]

theorem productMap_injective (f : L →* L') (g : R →* R')
    (hf : Function.Injective f) (hg : Function.Injective g) : Function.Injective (productMap f g) := by
  intro x y h
  obtain ⟨l, hl, rfl⟩ := exists_reduced_word x
  obtain ⟨r, hr, rfl⟩ := exists_reduced_word y
  have hm := eq_of_product_eq (isReduced_map f g hf hg hl) (isReduced_map f g hf hg hr)
    (by simpa only [product_map] using h)
  have hi : Function.Injective (Sum.map f g) := by
    intro a b h
    cases a <;> cases b <;> simp_all [hf.eq_iff, hg.eq_iff]
  exact congrArg product ((List.map_injective_iff.mpr hi) hm)

end Map

theorem isReduced_nil : IsReduced ([] : List (L ⊕ R)) := ⟨by simp, List.isChain_nil⟩

theorem isReduced_singleton {a : L ⊕ R} (ha : Nontrivial a) : IsReduced [a] :=
  ⟨by simpa, List.isChain_singleton a⟩

theorem IsReduced.append {l r : List (L ⊕ R)} (hl : IsReduced l) (hr : IsReduced r)
    (hjoin : ∀ x ∈ l.getLast?, ∀ y ∈ r.head?, side x ≠ side y) : IsReduced (l ++ r) :=
  ⟨fun a ha => (List.mem_append.mp ha).elim (hl.1 a) (hr.1 a), hl.2.append hr.2 hjoin⟩

theorem IsReduced.tail {a : L ⊕ R} {l : List (L ⊕ R)} (h : IsReduced (a :: l)) : IsReduced l :=
  ⟨fun b hb => h.1 b (List.mem_cons_of_mem _ hb), h.2.tail⟩

theorem isReduced_cons_cons {a b : L ⊕ R} {l : List (L ⊕ R)} :
    IsReduced (a :: b :: l) ↔ Nontrivial a ∧ side a ≠ side b ∧ IsReduced (b :: l) := by
  simp only [IsReduced, List.forall_mem_cons, List.isChain_cons_cons]
  tauto

theorem notMem_range_left_of_right_syllable {l : List (L ⊕ R)} (hl : IsReduced l) {r : R}
    (hr : Sum.inr r ∈ l) : product l ∉ (left : L →* Product L R).range := by
  rintro ⟨x, hx⟩
  by_cases h : x = 1
  · subst x
    rw [map_one] at hx
    have he := eq_of_product_eq hl isReduced_nil hx.symm
    simp [he] at hr
  · have he := eq_of_product_eq hl (isReduced_singleton (a := Sum.inl x) h) (by simpa using hx.symm)
    simp [he] at hr

theorem notMem_range_right_of_left_syllable {l : List (L ⊕ R)} (hl : IsReduced l) {x : L}
    (hx : Sum.inl x ∈ l) : product l ∉ (right : R →* Product L R).range := by
  rintro ⟨r, hr⟩
  by_cases h : r = 1
  · subst r
    rw [map_one] at hr
    have he := eq_of_product_eq hl isReduced_nil hr.symm
    simp [he] at hx
  · have he := eq_of_product_eq hl (isReduced_singleton (a := Sum.inr r) h) (by simpa using hr.symm)
    simp [he] at hx

/-- Treat a possibly trivial coefficient as an empty word or one left syllable. -/
noncomputable def leftWord (g : L) : List (L ⊕ R) := by
  classical
  exact if g = 1 then [] else [Sum.inl g]

/-- Treat a possibly trivial coefficient as an empty word or one right syllable. -/
noncomputable def rightWord (h : R) : List (L ⊕ R) := by
  classical
  exact if h = 1 then [] else [Sum.inr h]

@[simp] theorem product_leftWord (g : L) : product (leftWord (R := R) g) = left g := by
  by_cases h : g = 1 <;> simp [leftWord, h]

@[simp] theorem product_rightWord (h : R) : product (rightWord (L := L) h) = right h := by
  by_cases hx : h = 1 <;> simp [rightWord, hx]

end Undec.BinaryCoproduct
