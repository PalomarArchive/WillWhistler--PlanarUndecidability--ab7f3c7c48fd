module

public import Undec.Group.HNN.BinaryCoproduct
public import Undec.Group.HNN.FreeProductExpressions
public import Mathlib.Algebra.Group.Fin.Basic

/-! The stems in the free product of a group with an involution (Lemma 7.4). -/

@[expose] public section

namespace Undec.Stems

open BinaryCoproduct
open FreeProductExpressions (SignedLetter Expression opposite signedValue evaluate)
open Multiplicative (ofAdd)

abbrev C₂ := Multiplicative (Fin 2)

def marker : C₂ := ofAdd 1

@[simp] theorem marker_ne_one : marker ≠ 1 := by decide

@[simp] theorem marker_mul_self : marker * marker = 1 := by decide

variable {H : Type} [Group H] {n : ℕ}

private abbrev Step (H : Type) (n : ℕ) := SignedLetter (Fin n) × H

private def initialExponent (a : SignedLetter (Fin n)) : ℤ :=
  if a.2 then (a.1.val : ℤ) + 1 else -((a.1.val : ℤ) + 2)

private def finalExponent (a : SignedLetter (Fin n)) : ℤ :=
  if a.2 then (a.1.val : ℤ) + 2 else -((a.1.val : ℤ) + 1)

private theorem initialExponent_ne_zero (a : SignedLetter (Fin n)) : initialExponent a ≠ 0 := by
  obtain ⟨a, b⟩ := a
  cases b <;> simp [initialExponent] <;> omega

private theorem finalExponent_ne_zero (a : SignedLetter (Fin n)) : finalExponent a ≠ 0 := by
  obtain ⟨a, b⟩ := a
  cases b <;> simp [finalExponent] <;> omega

private theorem mergeExponent_ne_zero (a b : SignedLetter (Fin n)) (h : b ≠ opposite a) :
    finalExponent a + initialExponent b ≠ 0 := by
  obtain ⟨a, s⟩ := a
  obtain ⟨b, t⟩ := b
  cases s <;> cases t <;> simp [finalExponent, initialExponent, opposite, Fin.ext_iff] at h ⊢ <;> omega

private theorem gap_ne_one (v : H) (hv : Function.Injective fun k : ℤ => v ^ k)
    {k : ℤ} (hk : k ≠ 0) : v ^ k ≠ 1 :=
  fun h => hk (hv (h.trans (zpow_zero v).symm))

private theorem markerInv : (right marker : Product H C₂)⁻¹ = right marker := by
  apply inv_eq_of_mul_eq_one_right
  rw [← map_mul, marker_mul_self, map_one]

private theorem marker_mul_marker_mul (g : Product H C₂) :
    right marker * (right marker * g) = g := by
  rw [← mul_assoc, ← map_mul, marker_mul_self, map_one, one_mul]

/-- The `j+1`st stem `b v^(j+1) b v^(j+2) b`. -/
def stem (v : H) (j : Fin n) : Product H C₂ :=
  right marker * left (v ^ ((j.val : ℤ) + 1)) * right marker *
    left (v ^ ((j.val : ℤ) + 2)) * right marker

private theorem signedValue_stem (v : H) (a : SignedLetter (Fin n)) :
    signedValue (stem v) a = right marker * left (v ^ initialExponent a) * right marker *
      left (v ^ finalExponent a) * right marker := by
  obtain ⟨j, b⟩ := a
  cases b with
  | true => simp [signedValue, stem, initialExponent, finalExponent]
  | false =>
    simp only [signedValue, Bool.false_eq_true, ite_false, stem,
      initialExponent, finalExponent, mul_inv_rev, zpow_neg, map_inv, markerInv, mul_assoc]

/-- The suffix after the initial marker and the first gap of the current stem. -/
private noncomputable def suffix (v : H) : Step H n → List (Step H n) → List (H ⊕ C₂)
  | a, [] => [Sum.inr marker, Sum.inl (v ^ finalExponent a.1), Sum.inr marker] ++ leftWord a.2
  | a, b :: l => by
    classical
    exact if a.2 = 1 then
      Sum.inr marker :: Sum.inl (v ^ (finalExponent a.1 + initialExponent b.1)) :: suffix v b l
    else
      Sum.inr marker :: Sum.inl (v ^ finalExponent a.1) :: Sum.inr marker :: Sum.inl a.2 ::
        Sum.inr marker :: Sum.inl (v ^ initialExponent b.1) :: suffix v b l

@[simp] private theorem head?_suffix (v : H) (a : Step H n) (l : List (Step H n)) :
    (suffix v a l).head? = some (Sum.inr marker) := by
  cases l with
  | nil => rfl
  | cons b l => by_cases h : a.2 = 1 <;> simp [suffix, h]

private theorem reduced_suffix (v : H) (hv : Function.Injective fun k : ℤ => v ^ k)
    (a : Step H n) (l : List (Step H n))
    (hl : (a :: l).IsChain fun a b => a.2 = 1 → b.1 ≠ opposite a.1) :
    IsReduced (suffix v a l) := by
  induction l generalizing a with
  | nil =>
    have he := gap_ne_one v hv (finalExponent_ne_zero a.1)
    by_cases h : a.2 = 1 <;>
      simp [suffix, leftWord, h, BinaryCoproduct.IsReduced, List.isChain_cons_cons, BinaryCoproduct.Nontrivial,
        side, he]
  | cons b l ih =>
    have ⟨hpair, hchain⟩ := List.isChain_cons_cons.mp hl
    have ht := ih b hchain
    have hjoin : ∀ k : ℤ, k ≠ 0 → IsReduced (Sum.inl (v ^ k) :: suffix v b l) := by
      intro k hk
      have hp := (isReduced_singleton (a := (Sum.inl (v ^ k) : H ⊕ C₂))) (gap_ne_one v hv hk)
      exact hp.append ht (by simp [side])
    by_cases h : a.2 = 1
    · simpa [suffix, h, isReduced_cons_cons, BinaryCoproduct.Nontrivial, side] using
        hjoin _ (mergeExponent_ne_zero a.1 b.1 (hpair h))
    · have he := gap_ne_one v hv (finalExponent_ne_zero a.1)
      simpa [suffix, h, isReduced_cons_cons, BinaryCoproduct.Nontrivial, side, he] using
        hjoin _ (initialExponent_ne_zero b.1)

private theorem product_suffix (v : H) (a : Step H n) (l : List (Step H n)) :
    product (suffix v a l) = right marker * left (v ^ finalExponent a.1) * right marker *
      left a.2 * (l.map fun p => signedValue (stem v) p.1 * left p.2).prod := by
  induction l generalizing a with
  | nil => simp [suffix, mul_assoc]
  | cons b l ih =>
    by_cases h : a.2 = 1 <;>
      simp [suffix, h, ih b, signedValue_stem, zpow_add, mul_assoc, marker_mul_marker_mul]

/-- A neighboring syllable is a nontrivial power of the gap generator. -/
def PowerGap (v : H) (a : Option (H ⊕ C₂)) : Prop :=
  ∃ k : ℤ, k ≠ 0 ∧ a = some (Sum.inl (v ^ k))

private theorem powerGap_pow (v : H) {k : ℤ} (hk : k ≠ 0) :
    PowerGap v (some (Sum.inl (v ^ k))) := ⟨k, hk, rfl⟩

/-- Every marker has a power gap on at least one side. -/
def Protected (v : H) : Option (H ⊕ C₂) → List (H ⊕ C₂) → Prop
  | _, [] => True
  | _, .inl g :: l => Protected v (some (.inl g)) l
  | prev, .inr b :: l =>
      (PowerGap v prev ∨ PowerGap v l.head?) ∧ Protected v (some (.inr b)) l

private theorem protected_suffix (v : H) (a : Step H n) (l : List (Step H n))
    (hl : (a :: l).IsChain fun a b => a.2 = 1 → b.1 ≠ opposite a.1)
    (pre : Option (H ⊕ C₂)) : Protected v pre (suffix v a l) := by
  induction l generalizing a pre with
  | nil =>
    have hp := powerGap_pow v (finalExponent_ne_zero a.1)
    by_cases h : a.2 = 1 <;> simp [suffix, leftWord, h, Protected, hp]
  | cons b l ih =>
    have ⟨hpair, hchain⟩ := List.isChain_cons_cons.mp hl
    by_cases h : a.2 = 1
    · have hp := powerGap_pow v (mergeExponent_ne_zero a.1 b.1 (hpair h))
      simp [suffix, h, Protected, hp, ih b hchain]
    · have hp := powerGap_pow v (finalExponent_ne_zero a.1)
      have hq := powerGap_pow v (initialExponent_ne_zero b.1)
      simp [suffix, h, Protected, hp, hq, ih b hchain]

private noncomputable def normal (v : H) (w : Expression H (Fin n)) : List (H ⊕ C₂) :=
  leftWord w.head ++ match w.letters with
  | [] => []
  | a :: l => Sum.inr marker :: Sum.inl (v ^ initialExponent a.1) :: suffix v a l

private theorem normal_form (v : H) (hv : Function.Injective fun k : ℤ => v ^ k)
    (w : Expression H (Fin n)) :
    IsReduced (normal v w) ∧ product (normal v w) = evaluate left (stem v) w ∧
      Protected v none (normal v w) ∧ (w.letters ≠ [] → Sum.inr marker ∈ normal v w) := by
  obtain ⟨z, l, hl⟩ := w
  cases l with
  | nil => by_cases h : z = 1 <;>
      simp [normal, leftWord, h, evaluate, Protected, BinaryCoproduct.IsReduced, BinaryCoproduct.Nontrivial]
  | cons a l =>
    have hn := reduced_suffix v hv a l hl
    let g := v ^ initialExponent a.1
    have hg : g ≠ 1 := gap_ne_one v hv (initialExponent_ne_zero a.1)
    have hstart : IsReduced (Sum.inr marker :: Sum.inl g :: suffix v a l) := by
      apply isReduced_cons_cons.mpr
      refine ⟨marker_ne_one, by simp [side], ?_⟩
      exact (isReduced_singleton (a := Sum.inl g) hg).append hn (by simp [side])
    have hp := powerGap_pow v (initialExponent_ne_zero a.1)
    have hprotected := protected_suffix v a l hl (some (Sum.inl (v ^ initialExponent a.1)))
    refine ⟨?_, ?_, ?_, ?_⟩
    · by_cases h : z = 1
      · simpa [normal, leftWord, h, g] using hstart
      · simpa [normal, leftWord, h, g] using
          (isReduced_singleton (a := Sum.inl z) h).append hstart (by simp [side])
    · simp [normal, evaluate, product_suffix, signedValue_stem, mul_assoc]
    · by_cases h : z = 1 <;>
        simp [normal, leftWord, h, Protected, hp, hprotected]
    · simp [normal]

/-- The stem subgroup is a free product of the gap group and the free group on the stems. -/
theorem stem_lift_injective (v : H) (hv : Function.Injective fun k : ℤ => v ^ k) :
    Function.Injective (FreeProductExpressions.lift (left : H →* Product H C₂)
      (stem v : Fin n → Product H C₂)) := by
  refine FreeProductExpressions.lift_injective_of_nonempty left (stem v) left_injective ?_
  intro w hw h
  obtain ⟨hr, he, _, hmarker⟩ := normal_form v hv w
  apply notMem_range_left_of_right_syllable hr (hmarker hw)
  exact ⟨1, (map_one left).trans (h.symm.trans he.symm)⟩

/-- Each marker in the free-product normal form of an element of the stem subgroup
has a nontrivial power of `v` on at least one side. -/
theorem protected_of_mem_stem_range (v : H) (hv : Function.Injective fun k : ℤ => v ^ k)
    {l : List (H ⊕ C₂)} (hl : IsReduced l)
    (h : product l ∈ (FreeProductExpressions.lift left (stem v : Fin n → Product H C₂)).range) :
    Protected v none l := by
  rw [FreeProductExpressions.lift_range] at h
  obtain ⟨w, hw⟩ := FreeProductExpressions.exists_expression left (stem v) h
  obtain ⟨hr, he, hp, _⟩ := normal_form v hv w
  exact eq_of_product_eq hr hl (he.trans hw) ▸ hp

end Undec.Stems
