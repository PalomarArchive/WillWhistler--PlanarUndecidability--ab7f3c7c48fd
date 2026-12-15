module

public import Undec.Group.Quasimorphism
public import Mathlib.Tactic.Group

/-! Bounding a quasimorphism on finite-alphabet words in a normal finite-index subgroup. -/

public section

namespace Undec.Quasimorphism

variable {G : Type*} [Group G] (H : Subgroup G) [H.Normal]

private noncomputable def cosetRepresentative (coset : G ⧸ H) : G := by
  classical
  exact if coset = 1 then 1 else Quotient.out coset

@[simp] private theorem cosetRepresentative_one : cosetRepresentative H 1 = 1 := by
  classical
  simp [cosetRepresentative]

@[simp] private theorem mk_cosetRepresentative (coset : G ⧸ H) :
    QuotientGroup.mk' H (cosetRepresentative H coset) = coset := by
  classical
  unfold cosetRepresentative
  split
  · simp_all
  · exact Quotient.out_eq coset

private noncomputable def schreierStep (coset : G ⧸ H) (g : G) : H :=
  ⟨cosetRepresentative H coset * g *
      (cosetRepresentative H (coset * QuotientGroup.mk' H g))⁻¹,
    (QuotientGroup.eq_one_iff _).mp (by
      change QuotientGroup.mk' H _ = 1
      simp only [map_mul, map_inv, mk_cosetRepresentative, mul_inv_cancel])⟩

private noncomputable def schreierFactors (coset : G ⧸ H) : List G → List H
  | [] => []
  | g :: gs => schreierStep H coset g ::
      schreierFactors (coset * QuotientGroup.mk' H g) gs

private theorem schreierFactors_prod (coset : G ⧸ H) (gs : List G) :
    ((schreierFactors H coset gs).prod : G) =
      cosetRepresentative H coset * gs.prod *
        (cosetRepresentative H (coset * QuotientGroup.mk' H gs.prod))⁻¹ := by
  induction gs generalizing coset with
  | nil => simp [schreierFactors]
  | cons g gs ih =>
    simp only [schreierFactors, List.prod_cons, Subgroup.coe_mul, ih, schreierStep, map_mul,
      mul_assoc]
    group

private theorem abs_schreierFactors_le {α : Type*} (letter : α → G) (f : Quasimorphism H)
    (hf : Homogeneous f) (B : ℝ)
    (bound : ∀ coset i, |f (schreierStep H coset (letter i))| ≤ B)
    (coset : G ⧸ H) (word : List α) :
    |f (schreierFactors H coset (word.map letter)).prod| ≤
      (word.length : ℝ) * (B + f.defectBound) := by
  induction word generalizing coset with
  | nil => simp [schreierFactors, hf.map_one]
  | cons i rest ih =>
    change |f (schreierStep H coset (letter i) *
      (schreierFactors H (coset * QuotientGroup.mk' H (letter i)) (rest.map letter)).prod)| ≤ _
    have hsum := f.abs_mul_le (schreierStep H coset (letter i))
      (schreierFactors H (coset * QuotientGroup.mk' H (letter i)) (rest.map letter)).prod
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith [ih (coset * QuotientGroup.mk' H (letter i)), bound coset i]

/-- A word in finitely many letters whose product belongs to a normal finite-index
subgroup has quasimorphism value bounded by a constant times its length. -/
theorem exists_abs_word_bound [H.FiniteIndex] {α : Type*} [Finite α] (letter : α → G)
    (f : Quasimorphism H) (hf : Homogeneous f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (word : List α) (h : (word.map letter).prod ∈ H),
      |f ⟨(word.map letter).prod, h⟩| ≤ (word.length : ℝ) * C := by
  let values : (G ⧸ H) × α → ℝ := fun ci => |f (schreierStep H ci.1 (letter ci.2))|
  obtain ⟨B, bound⟩ := (Set.finite_range values).bddAbove
  refine ⟨max B 0 + f.defectBound,
    add_nonneg (le_max_right B 0) f.defectBound_nonneg, fun word h => ?_⟩
  have hs : ∀ coset i, |f (schreierStep H coset (letter i))| ≤ max B 0 :=
    fun coset i => (bound ⟨(coset, i), rfl⟩).trans (le_max_left B 0)
  have hprod : (schreierFactors H 1 (word.map letter)).prod = ⟨(word.map letter).prod, h⟩ := by
    apply Subtype.ext
    rw [schreierFactors_prod, show QuotientGroup.mk' H (word.map letter).prod = 1 from
      (QuotientGroup.eq_one_iff _).mpr h]
    simp
  simpa only [hprod] using abs_schreierFactors_le H letter f hf (max B 0) hs 1 word

end Undec.Quasimorphism
