module

public import Undec.Group.HNN.CoordinateLift
public import Undec.Group.HNN.RegularCoordinate
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-! A three-involution carrier with a fourth-power relation on one side. -/

@[expose] public section

namespace Undec.DihedralCoordinate

open Subgroup
open DihedralGroup (r sr)
open FiniteCoordinate (range_fin_three)
open RegularCoordinate (Ambient shift)

abbrev D := DihedralGroup 4

private def indexLabel (i : ZMod 4) : Option (Fin 3) :=
  if i = 0 then none else if i = 1 then some 0 else if i = 2 then some 2 else some 1

/-- The labels on the four right orbits of `sr 0`. -/
@[no_expose] def label : D → Option (Fin 3)
  | .r i => indexLabel i
  | .sr i => indexLabel (-i)

theorem label_mul_reflect (d : D) : label (d * sr 0) = label d := by
  cases d <;> simp [label]

theorem label_eq_none (d : D) : label d = none ↔ d = 1 ∨ d = sr 0 := by
  cases d with
  | r i => fin_cases i <;> decide
  | sr i => fin_cases i <;> decide

variable {G : Type*} [Group G] (t : Fin 3 → G)

/-- One lamp for each dihedral translate of the labels. -/
def lamp (j : D) (i : D) : G := (label (i * j)).elim 1 t

private theorem lamp_square (ht : ∀ i, t i ^ 2 = 1) (j : D) :
    lamp t j ^ 2 = (1 : D → G) := by
  funext i
  change ((label (i * j)).elim 1 t) ^ 2 = 1
  cases label (i * j) with
  | none => simp
  | some a => exact ht a

@[simp] theorem lamp_one_rotation_one : lamp t (r 1) 1 = t 0 := by
  rw [lamp, one_mul, show label (r 1) = some 0 by decide]; rfl

@[simp] theorem lamp_one_rotation_two : lamp t (r 2) 1 = t 2 := by
  rw [lamp, one_mul, show label (r 2) = some 2 by decide]; rfl

@[simp] theorem lamp_one_rotation_three : lamp t (r 3) 1 = t 1 := by
  rw [lamp, one_mul, show label (r 3) = some 1 by decide]; rfl

private theorem lamp_reflect_rotation_one : lamp t (r 1) (sr 0) = t 1 := by
  rw [lamp, show label (sr 0 * r 1) = some 1 by decide]; rfl

private theorem lamp_reflect_rotation_two : lamp t (r 2) (sr 0) = t 2 := by
  rw [lamp, show label (sr 0 * r 2) = some 2 by decide]; rfl

private theorem project_one_surjective (hgen : closure {t 0, t 1, t 2} = ⊤) :
    Function.Surjective (FiniteCoordinate.project (lamp t) 1) := by
  apply FiniteCoordinate.project_surjective
  apply top_unique
  rw [← hgen, closure_le]
  intro g hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  rcases hg with rfl | rfl | rfl
  · exact subset_closure ⟨r 1, lamp_one_rotation_one t⟩
  · exact subset_closure ⟨r 3, lamp_one_rotation_three t⟩
  · exact subset_closure ⟨r 2, lamp_one_rotation_two t⟩

private theorem perfect_le_of_killed_letter (P N : Subgroup G)
    [Group.IsPerfect P] [N.Normal] (hgen : closure {t 0, t 1, t 2} = ⊤)
    (ht : ∀ i, t i ^ 2 = 1) (j : Fin 3) (hkill : t j ∈ N) : P ≤ N := by
  let π := QuotientGroup.mk' N
  have hs := CoordinateLift.generated_image π (QuotientGroup.mk'_surjective N) _ _ _ hgen
  have he : π (t j) = 1 := (QuotientGroup.eq_one_iff _).mpr hkill
  have ht' (i : Fin 3) : (π (t i)) ^ 2 = 1 := by rw [← map_pow, ht, map_one]
  have hs' (x y : G ⧸ N) (h : closure {x, y, (1 : G ⧸ N)} = ⊤)
      (hx : x ^ 2 = 1) (hy : y ^ 2 = 1) : P ≤ N := by
    let : Group.IsSolvable (G ⧸ N) := CoordinateLift.solvable_of_three x y 1 h hx hy
      (Commute.one_left _) (Commute.one_left _)
    exact CoordinateLift.perfect_le_of_solvable_quotient P N
  fin_cases j
  · change π (t 0) = 1 at he
    apply hs' (π (t 1)) (π (t 2)) ?_ (ht' 1) (ht' 2)
    rw [← hs, he]
    congr 1
    ext a
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  · change π (t 1) = 1 at he
    apply hs' (π (t 0)) (π (t 2)) ?_ (ht' 0) (ht' 2)
    rw [← hs, he]
    congr 1
    ext a
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  · change π (t 2) = 1 at he
    exact hs' _ _ (he ▸ hs) (ht' 0) (ht' 1)

private theorem perfect_le_projectedKernel (P : Subgroup G) [Group.IsPerfect P]
    (hgen : closure {t 0, t 1, t 2} = ⊤) (ht : ∀ i, t i ^ 2 = 1)
    (h12 : (t 1 * t 2) ^ 2 = 1) (i : D) (hi : i ≠ 1) :
    P ≤ FiniteCoordinate.projectedKernel (lamp t) 1 i := by
  let N := FiniteCoordinate.projectedKernel (lamp t) 1 i
  let : N.Normal := FiniteCoordinate.projectedKernel_normal _ 1 i (project_one_surjective t hgen)
  by_cases hreflect : i = sr 0
  · subst i
    have h := FiniteCoordinate.mem_projectedKernel_of_mem (lamp t) 1 (sr 0)
      ((FiniteCoordinate.generated (lamp t)).pow_mem
        ((FiniteCoordinate.generated (lamp t)).mul_mem
          (FiniteCoordinate.generator_mem (lamp t) (r 1))
          (FiniteCoordinate.generator_mem (lamp t) (r 2))) 2)
    have hzero : ((lamp t (r 1) * lamp t (r 2)) ^ 2) (sr 0) = 1 := by
      change (lamp t (r 1) (sr 0) * lamp t (r 2) (sr 0)) ^ 2 = 1
      simpa only [lamp_reflect_rotation_one, lamp_reflect_rotation_two]
    apply CoordinateLift.perfect_le_of_square P N (t 0) (t 1) (t 2) hgen
      (ht 0) (ht 1) (ht 2) (CoordinateLift.commute_of_sq_mul_eq_one (ht 1) (ht 2) h12).symm
    simpa only [Pi.pow_apply, Pi.mul_apply, lamp_one_rotation_one, lamp_one_rotation_two]
      using h hzero
  · have hlabel : label i⁻¹ ≠ none := by
      intro h
      rcases (label_eq_none _).mp h with h | h
      · exact hi (inv_eq_one.mp h)
      · exact hreflect (by
          have e := congrArg Inv.inv h
          simpa only [inv_inv, DihedralGroup.inv_sr] using e)
    cases he : label i⁻¹ with
    | none => exact (hlabel he).elim
    | some j =>
      apply perfect_le_of_killed_letter t P N hgen ht j
      have hzero : lamp t i⁻¹ i = 1 := by
        rw [lamp, mul_inv_cancel, (label_eq_none 1).mpr (Or.inl rfl)]
        rfl
      simpa only [lamp, one_mul, he, Option.elim_some]
        using FiniteCoordinate.mem_projectedKernel_of_mem (lamp t) 1 i
          (FiniteCoordinate.generator_mem (lamp t) i⁻¹) hzero

/-- The three letters, with two pure reflections and one lamp. -/
def ambientLetters : Fin 3 → Ambient D G :=
  ![SemidirectProduct.inr (sr 3), SemidirectProduct.inl (lamp t 1), SemidirectProduct.inr (sr 0)]

def carrier : Subgroup (Ambient D G) := closure (Set.range (ambientLetters t))

abbrev Carrier := carrier t

def letters (i : Fin 3) : Carrier t :=
  ⟨ambientLetters t i, subset_closure ⟨i, rfl⟩⟩

theorem letters_generate : closure {letters t 0, letters t 1, letters t 2} = ⊤ := by
  apply (map_subtype_inj (H := carrier t)).mp
  rw [← range_fin_three, MonoidHom.map_closure, ← Set.range_comp,
    Subgroup.map_top, Subgroup.range_subtype]
  rfl

theorem letters_square (ht : ∀ i, t i ^ 2 = 1) (i : Fin 3) : letters t i ^ 2 = 1 := by
  apply Subtype.ext
  fin_cases i
  · change (SemidirectProduct.inr (sr 3) : Ambient D G) ^ 2 = 1
    rw [← map_pow, pow_two, DihedralGroup.sr_mul_self, map_one]
  · change (SemidirectProduct.inl (lamp t 1) : Ambient D G) ^ 2 = 1
    rw [← map_pow, lamp_square t ht 1, map_one]
  · change (SemidirectProduct.inr (sr 0) : Ambient D G) ^ 2 = 1
    rw [← map_pow, pow_two, DihedralGroup.sr_mul_self, map_one]

theorem letters_reflections :
    (letters t 0 * letters t 2) ^ 4 = 1 := by
  apply Subtype.ext
  change ((SemidirectProduct.inr (sr 3) : Ambient D G) * SemidirectProduct.inr (sr 0)) ^ 4 = 1
  rw [← map_mul, ← map_pow, show (sr 3 : D) * sr 0 = r 1 by decide,
    DihedralGroup.r_one_pow_n, map_one]

/-- The product of the two marked reflections projects to the quarter-turn. -/
theorem letters_reflections_orderOf : orderOf (letters t 0 * letters t 2) = 4 := by
  let projection : Carrier t →* D := SemidirectProduct.rightHom.comp (carrier t).subtype
  have turn : projection (letters t 0 * letters t 2) = r 1 := by
    change (sr 3 : D) * sr 0 = r 1
    decide
  apply Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one (letters_reflections t))
  have order := orderOf_map_dvd projection (letters t 0 * letters t 2)
  rwa [turn, DihedralGroup.orderOf_r_one] at order

theorem letters_orderOf (ht : ∀ i, t i ^ 2 = 1) (active : t 0 ≠ 1) (i : Fin 3) :
    orderOf (letters t i) = 2 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  apply orderOf_eq_prime (letters_square t ht i)
  intro eq
  fin_cases i
  · have h := congrArg (fun g : Carrier t => g.val.right) eq
    exact (by decide : (sr 3 : D) ≠ 1) h
  · have h := congrArg (fun g : Carrier t => g.val.left (r 1 : D)) eq
    change lamp t 1 (r 1) = 1 at h
    have read : lamp t 1 (r 1) = t 0 := by
      calc
        _ = lamp t (r 1) 1 := by simp only [lamp, mul_one, one_mul]
        _ = _ := lamp_one_rotation_one t
    exact active (read.symm.trans h)
  · have h := congrArg (fun g : Carrier t => g.val.right) eq
    exact (by decide : (sr 0 : D) ≠ 1) h

theorem letters_commute : Commute (letters t 1) (letters t 2) := by
  apply Subtype.ext
  apply SemidirectProduct.ext
  · funext i
    change lamp t 1 i * (1 : G) = 1 * lamp t 1 (i * sr 0)
    simp [lamp, label_mul_reflect]
  · change 1 * sr 0 = sr 0 * (1 : D)
    simp

theorem letters_one_mul_two_square (ht : ∀ i, t i ^ 2 = 1) :
    (letters t 1 * letters t 2) ^ 2 = 1 := by
  rw [(letters_commute t).mul_pow, letters_square t ht, letters_square t ht, one_mul]

private theorem inr_mem (d : D) : (SemidirectProduct.inr d : Ambient D G) ∈ carrier t := by
  have hturn : (SemidirectProduct.inr (r 1) : Ambient D G) ∈ carrier t := by
    rw [← show (sr 3 : D) * sr 0 = r 1 by decide, map_mul]
    exact (carrier t).mul_mem (letters t 0).property (letters t 2).property
  have hr (i : ZMod 4) : (SemidirectProduct.inr (r i) : Ambient D G) ∈ carrier t := by
    rw [← ZMod.natCast_zmod_val i, ← DihedralGroup.r_one_pow, map_pow]
    exact (carrier t).pow_mem hturn i.val
  cases d with
  | r i => exact hr i
  | sr i =>
    rw [← show (sr 0 : D) * r i = sr i by simp, map_mul]
    exact (carrier t).mul_mem (letters t 2).property (hr i)

theorem inl_lamp_mem (j : D) : (SemidirectProduct.inl (lamp t j) : Ambient D G) ∈ carrier t := by
  have he : shift D G j (lamp t 1) = lamp t j := by
    funext i
    simp [lamp]
  rw [← he, ← RegularCoordinate.inr_conj_inl]
  exact (carrier t).mul_mem ((carrier t).mul_mem (inr_mem t j) (letters t 1).property)
    ((carrier t).inv_mem (inr_mem t j))

theorem inl_mem (x : D → G) (hx : x ∈ FiniteCoordinate.generated (lamp t)) :
    (SemidirectProduct.inl x : Ambient D G) ∈ carrier t := by
  have h : FiniteCoordinate.generated (lamp t) ≤ (carrier t).comap SemidirectProduct.inl := by
    rw [FiniteCoordinate.generated, closure_le]
    rintro _ ⟨j, rfl⟩
    exact inl_lamp_mem t j
  exact h hx

/-- Embed a perfect subgroup in the identity lamp coordinate. -/
def embed (P : Subgroup G) [Group.IsPerfect P] (hgen : closure {t 0, t 1, t 2} = ⊤)
    (ht : ∀ i, t i ^ 2 = 1) (h12 : (t 1 * t 2) ^ 2 = 1) : P →* Carrier t :=
  (SemidirectProduct.inl.comp ((FiniteCoordinate.point (1 : D)).comp P.subtype)).codRestrict
    (carrier t) (by
      intro p
      apply inl_mem
      exact FiniteCoordinate.point_mem _ _ (project_one_surjective t hgen)
        P (perfect_le_projectedKernel t P hgen ht h12) p)

/-- A lamp-only element with the value `t 0 * t 1` in the identity coordinate. -/
def stable : Carrier t :=
  ⟨SemidirectProduct.inl (lamp t (r 1) * lamp t (r 3)), by
    rw [map_mul]
    exact (carrier t).mul_mem (inl_lamp_mem t (r 1)) (inl_lamp_mem t (r 3))⟩

@[simp] theorem stable_left_one : (stable t).val.left 1 = t 0 * t 1 := by
  change lamp t (r 1) 1 * lamp t (r 3) 1 = _
  simp

end Undec.DihedralCoordinate
