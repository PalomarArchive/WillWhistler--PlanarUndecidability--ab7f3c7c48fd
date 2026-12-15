module

public import Undec.Group.HNN.Defect
public import Undec.Group.HNN.TestWords

/-! The homogeneous counts and the test-word separation of Section 7.1. -/

@[expose] public section

namespace Undec.HNN

open Filter
open scoped Pointwise Topology

variable {G : Type*} [Group G] {A B : Subgroup G}

/-- The homogenized pair count, with defect bound two. -/
noncomputable def homogeneousPairQuasimorphism (φ : A ≃* B) :
    Quasimorphism (HNNExtension G A B φ) :=
  (pairQuasimorphism φ).homogenize (pairQuasimorphism_antisymmetric φ)

/-- The homogenized window count, with defect bound four. -/
noncomputable def homogeneousWindowQuasimorphism (φ : A ≃* B) :
    Quasimorphism (HNNExtension G A B φ) :=
  (windowQuasimorphism φ).homogenize (windowQuasimorphism_antisymmetric φ)

@[simp] theorem homogeneousPairQuasimorphism_defectBound (φ : A ≃* B) :
    (homogeneousPairQuasimorphism φ).defectBound = 2 := by
  simp [homogeneousPairQuasimorphism, pairQuasimorphism]

@[simp] theorem homogeneousWindowQuasimorphism_defectBound (φ : A ≃* B) :
    (homogeneousWindowQuasimorphism φ).defectBound = 4 := by
  norm_num [homogeneousWindowQuasimorphism, windowQuasimorphism]

theorem homogeneousPairQuasimorphism_homogeneous (φ : A ≃* B) :
    Quasimorphism.Homogeneous (homogeneousPairQuasimorphism φ) :=
  (pairQuasimorphism φ).homogenize_homogeneous (pairQuasimorphism_antisymmetric φ)

theorem homogeneousWindowQuasimorphism_homogeneous (φ : A ≃* B) :
    Quasimorphism.Homogeneous (homogeneousWindowQuasimorphism φ) :=
  (windowQuasimorphism φ).homogenize_homogeneous (windowQuasimorphism_antisymmetric φ)

/-- The homogeneous pair count is one on the pair test word. -/
theorem homogeneousPairQuasimorphism_pairTestWord (φ : A ≃* B) (w : G)
    (h : w ∉ (B : Set G) * (A : Set G)) :
    homogeneousPairQuasimorphism φ (pairTestWord φ w) = 1 := by
  have hlimit := ((pairQuasimorphism φ).tendsto_homogenize
    (pairQuasimorphism_antisymmetric φ) (pairTestWord φ w)).comp (tendsto_add_atTop_nat 1)
  have eqv (n : ℕ) :
      pairQuasimorphism φ (pairTestWord φ w ^ (n + 1)) / ((n + 1 : ℕ) : ℝ) = 1 := by
    change (pairCount φ (pairTestWord φ w ^ (n + 1)) : ℝ) / _ = 1
    rw [pairCount_pairTestWord_pow φ w h]
    push_cast
    exact div_self (by positivity)
  exact tendsto_nhds_unique hlimit (tendsto_const_nhds.congr fun n => (eqv n).symm)

/-- The homogeneous window count is two on the window test word. -/
theorem homogeneousWindowQuasimorphism_windowTestWord (φ : A ≃* B) (w : G)
    (hba : w ∉ (B : Set G) * (A : Set G)) (hab : w ∉ (A : Set G) * (B : Set G)) :
    homogeneousWindowQuasimorphism φ (windowTestWord φ w) = 2 := by
  have hlimit := ((windowQuasimorphism φ).tendsto_homogenize
    (windowQuasimorphism_antisymmetric φ) (windowTestWord φ w)).comp (tendsto_add_atTop_nat 1)
  have hzero : Tendsto (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).comp (tendsto_add_atTop_nat 1)
  have htwo : Tendsto (fun n : ℕ => 2 - 1 / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 2) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hzero
  have eqv (n : ℕ) :
      2 - 1 / ((n + 1 : ℕ) : ℝ) =
        windowQuasimorphism φ (windowTestWord φ w ^ (n + 1)) / ((n + 1 : ℕ) : ℝ) := by
    change _ = (windowCount φ (windowTestWord φ w ^ (n + 1)) : ℝ) / _
    rw [windowCount_windowTestWord_pow φ w hba hab]
    push_cast
    field_simp
    ring
  exact tendsto_nhds_unique hlimit (htwo.congr eqv)

/-- A subgroup separated from the products of the associated subgroups is detected
by the two homogeneous counts on the corresponding test words. -/
theorem test_words (φ : A ≃* B) {C : Subgroup G}
    (hsep : ∀ x ∈ C, x ∈ (B : Set G) * (A : Set G) → x = 1) (w : C) :
    (w = 1 → pairTestWord φ (w : G) = 1 ∧ windowTestWord φ (w : G) = 1) ∧
      (w ≠ 1 → homogeneousPairQuasimorphism φ (pairTestWord φ (w : G)) = 1 ∧
        homogeneousWindowQuasimorphism φ (windowTestWord φ (w : G)) = 2) := by
  constructor
  · rintro rfl
    exact ⟨pairTestWord_one φ, windowTestWord_one φ⟩
  · intro hn
    have hwn : (w : G) ≠ 1 := fun he => hn (Subtype.ext he)
    obtain ⟨hba, hab⟩ := separated_mem_notMem_products hsep w.property hwn
    exact ⟨homogeneousPairQuasimorphism_pairTestWord φ w hba,
      homogeneousWindowQuasimorphism_windowTestWord φ w hba hab⟩

end Undec.HNN
