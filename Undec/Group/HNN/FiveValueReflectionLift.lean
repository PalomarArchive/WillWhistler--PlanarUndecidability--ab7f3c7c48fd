module

public import Undec.Group.HNN.DihedralCoordinateLift
public import Undec.Group.HNN.FiveValuePresentation
public import Undec.Group.HNN.ReflectionTriples

/-! The signed count on the two successive finite-coordinate lifts. -/

@[expose] public section

namespace Undec.FiveValues.Reflection

open SmallPresentationStatements (FP)
open CoordinateLift (windowWord map_windowWord)
open FiniteCoordinate (point)

variable {I G : Type*} [Group G] [DecidableEq I]

private theorem windowWord_point (a : I → G) (i : I) (x : G) :
    windowWord a (point i x) = point i (windowWord (a i) x) := by
  funext j
  change Pi.evalMonoidHom (fun _ : I => G) j (windowWord a (point i x)) = _
  rw [map_windowWord]
  change windowWord (a j) (point i x j) = point i (windowWord (a i) x) j
  by_cases h : j = i
  · subst j
    simp
  · simp [h]

noncomputable section

variable {n m : ℕ} (P : FP n m) [Group.IsPerfect P.Group]
  (hn : ∀ i, TwoLetters.displayed P i ≠ 1) (hi : Function.Injective (TwoLetters.displayed P))

local notation "d" => ThreeInvolutions.PresentationData P hn hi
local notation "Γ₀" => ThreeInvolutions.Ambient d
local notation "t₀" => ThreeInvolutions.letters d
local notation "H" => DihedralCoordinate.Carrier t₀
local notation "t₁" => DihedralCoordinate.letters t₀
local notation "D₈" => DihedralCoordinate.D
local notation "D₆" => ReflectionTriples.D

/-- The original group in a single coordinate of the dihedral lift. -/
def innerEmbedding : P.Group →* H :=
  let f := FiveValues.baseEmbedding P hn hi
  let : Group.IsPerfect f.range := Group.IsPerfect.range f
  (DihedralCoordinate.embed t₀ f.range
    (ThreeInvolutions.letters_generate d (PresentedGroup.closure_range_of P.relSet))
    (ThreeInvolutions.letters_square d) (ThreeInvolutions.letters_one_mul_two_square d)).comp
      f.rangeRestrict

theorem innerEmbedding_val (x : P.Group) :
    (innerEmbedding P hn hi x).val =
      SemidirectProduct.inl (point (1 : D₈) (FiveValues.baseEmbedding P hn hi x)) := rfl

omit [Group.IsPerfect P.Group] in
/-- A fixed positive word for the inner element whose identity coordinate is the stable letter. -/
theorem exists_stableWord :
    ∃ w : List (Fin 3), (w.map t₁).prod = DihedralCoordinate.stable t₀ :=
  FiniteCoordinate.exists_word_of_mem t₁
    (DihedralCoordinate.letters_square t₀ (ThreeInvolutions.letters_square d)) (by
      rw [FiniteCoordinate.range_fin_three, DihedralCoordinate.letters_generate]
      exact Subgroup.mem_top _)

/-- A fixed positive word lifting one source generator in the identity coordinate. -/
theorem exists_outerWord (j : Fin n) :
    ∃ w : List (Fin 3), (w.map (ReflectionTriples.tuple t₁)).prod =
      point (1 : D₆) (innerEmbedding P hn hi (TwoLetters.displayed P j)) := by
  let f := innerEmbedding P hn hi
  let : Group.IsPerfect f.range := Group.IsPerfect.range f
  exact ReflectionTriples.exists_word_point t₁ f.range
    (DihedralCoordinate.letters_generate t₀)
    (DihedralCoordinate.letters_square t₀ (ThreeInvolutions.letters_square d))
    (DihedralCoordinate.letters_one_mul_two_square t₀ (ThreeInvolutions.letters_square d))
    (DihedralCoordinate.letters_reflections t₀) (f.rangeRestrict (TwoLetters.displayed P j))

/-- The inner window test lands entirely in one old even coordinate. -/
def innerWindow (x : P.Group) : H :=
  windowWord (DihedralCoordinate.stable t₀) (innerEmbedding P hn hi x)

def originalWindow (x : P.Group) : ThreeInvolutions.Extension d :=
  HNN.windowTestWord (ThreeInvolutions.associatedIso d) (ThreeInvolutions.firstCopy x)

theorem innerWindow_val (x : P.Group) :
    (innerWindow P hn hi x).val = SemidirectProduct.inl
      (point (1 : D₈) (ThreeInvolutions.inclusion d (originalWindow P hn hi x))) := by
  change (DihedralCoordinate.carrier t₀).subtype (innerWindow P hn hi x) = _
  rw [innerWindow, map_windowWord]
  change windowWord (SemidirectProduct.inl (DihedralCoordinate.stable t₀).val.left)
    (innerEmbedding P hn hi x).val = _
  rw [innerEmbedding_val, ← map_windowWord, windowWord_point, DihedralCoordinate.stable_left_one,
    ThreeInvolutions.letters_zero_mul_one]
  have h : windowWord (ThreeInvolutions.stable d) (ThreeInvolutions.firstEmbedding d x) =
      originalWindow P hn hi x := by
    simp [originalWindow, HNN.windowTestWord_eq, ThreeInvolutions.stable,
      ThreeInvolutions.firstEmbedding, windowWord, mul_assoc]
  change SemidirectProduct.inl (point (1 : D₈) (windowWord
    (ThreeInvolutions.inclusion d (ThreeInvolutions.stable d))
    (ThreeInvolutions.inclusion d (ThreeInvolutions.firstEmbedding d x)))) = _
  rw [← map_windowWord, h]

/-- Trivial dihedral shift and old even elements in every lamp. -/
def innerSubgroup : Subgroup H :=
  (RegularCoordinate.coordinateSubgroup D₈ (ThreeInvolutions.even d)).comap
    (DihedralCoordinate.carrier t₀).subtype

instance : (innerSubgroup P hn hi).Normal := by unfold innerSubgroup; infer_instance

instance : (innerSubgroup P hn hi).FiniteIndex := by unfold innerSubgroup; infer_instance

def innerToCoordinates : innerSubgroup P hn hi →*
    RegularCoordinate.coordinateSubgroup D₈ (ThreeInvolutions.even d) :=
  ((DihedralCoordinate.carrier t₀).subtype.comp (innerSubgroup P hn hi).subtype).codRestrict
    _ (fun x => x.property)

/-- Sum the old window count over the eight inner coordinates. -/
def innerCount : Quasimorphism (innerSubgroup P hn hi) :=
  (RegularCoordinate.weightedSum (ThreeInvolutions.even d) (ThreeInvolutions.windowCount d)
    (fun _ : D₈ => 1) (by simp)).pullback (innerToCoordinates P hn hi)

omit [Group.IsPerfect P.Group] in
theorem innerCount_defectBound : (innerCount P hn hi).defectBound = 32 := by
  norm_num [innerCount, DihedralCoordinate.D, DihedralGroup.card]

omit [Group.IsPerfect P.Group] in
theorem innerCount_homogeneous : Quasimorphism.Homogeneous (innerCount P hn hi) :=
  (RegularCoordinate.weightedSum_homogeneous _ _
    (ThreeInvolutions.windowCount_homogeneous d) _ _).pullback _

omit [Group.IsPerfect P.Group] in
theorem innerCount_invariant (g : H) (x : innerSubgroup P hn hi) :
    innerCount P hn hi
      ⟨g * x.val * g⁻¹, Subgroup.Normal.conj_mem inferInstance _ x.property g⟩ =
      innerCount P hn hi x := by
  have h := RegularCoordinate.weightedSum_conjugate (ThreeInvolutions.even d)
    (ThreeInvolutions.windowCount d) (ThreeInvolutions.windowCount_invariant d)
    (fun _ : D₈ => 1) (by simp) g.val (innerToCoordinates P hn hi x) 1 (by simp)
  change _ = _ at h
  rw [one_mul] at h
  exact h

theorem innerWindow_mem (x : P.Group) : innerWindow P hn hi x ∈ innerSubgroup P hn hi := by
  change (innerWindow P hn hi x).val ∈ RegularCoordinate.coordinateSubgroup D₈ (ThreeInvolutions.even d)
  rw [innerWindow_val, RegularCoordinate.mem_coordinateSubgroup]
  refine ⟨rfl, fun i => ?_⟩
  change point (1 : D₈) (ThreeInvolutions.inclusion d (originalWindow P hn hi x)) i ∈ _
  by_cases h : i = 1
  · subst i
    rw [FiniteCoordinate.point_apply_same]
    exact ⟨_, rfl⟩
  · rw [FiniteCoordinate.point_apply_ne h]
    exact Subgroup.one_mem _

def innerWindowElement (x : P.Group) : innerSubgroup P hn hi :=
  ⟨innerWindow P hn hi x, by exact innerWindow_mem P hn hi x⟩

theorem innerCount_window (x : P.Group) (hx : x ≠ 1) :
    innerCount P hn hi (innerWindowElement P hn hi x) = 2 := by
  let y := ThreeInvolutions.evenEquiv d (originalWindow P hn hi x)
  have hl : (innerToCoordinates P hn hi (innerWindowElement P hn hi x)).val.left =
      point (1 : D₈) y.val :=
    congrArg SemidirectProduct.left (innerWindow_val P hn hi x)
  have h := RegularCoordinate.weightedSum_point (ThreeInvolutions.even d)
    (ThreeInvolutions.windowCount d) (ThreeInvolutions.windowCount_homogeneous d)
    (fun _ : D₈ => 1) (by simp) (innerToCoordinates P hn hi (innerWindowElement P hn hi x)) 1 y hl
  change innerCount P hn hi (innerWindowElement P hn hi x) = _
  rw [show innerCount P hn hi (innerWindowElement P hn hi x) = 1 * ThreeInvolutions.windowCount d y
    from h, one_mul]
  exact (ThreeInvolutions.windowCount_evenEquiv _ _).trans ((ThreeInvolutions.test_words d x).2 hx).2

/-- The ambient group of six ordered tuples with their regular shifts. -/
abbrev AmbientGroup := RegularCoordinate.Ambient D₆ H

def ambientLetters : Fin 2 → AmbientGroup P hn hi := ReflectionTriples.letters t₁

/-- Trivial outer shift and all six inner coordinates in their finite-index subgroup. -/
def ambientSubgroup : Subgroup (AmbientGroup P hn hi) :=
  RegularCoordinate.coordinateSubgroup D₆ (innerSubgroup P hn hi)

instance : (ambientSubgroup P hn hi).Normal := by unfold ambientSubgroup; infer_instance

instance : (ambientSubgroup P hn hi).FiniteIndex := by unfold ambientSubgroup; infer_instance

/-- Sum over the positive orientation and subtract the sum over the other. -/
def ambientCount : Quasimorphism (ambientSubgroup P hn hi) :=
  RegularCoordinate.weightedSum (innerSubgroup P hn hi) (innerCount P hn hi)
    ReflectionTriples.orientation ReflectionTriples.orientation_abs

omit [Group.IsPerfect P.Group] in
theorem ambientCount_defectBound : (ambientCount P hn hi).defectBound = 192 := by
  norm_num [ambientCount, innerCount_defectBound, ReflectionTriples.D, Fintype.card_perm]

omit [Group.IsPerfect P.Group] in
theorem ambientCount_homogeneous : Quasimorphism.Homogeneous (ambientCount P hn hi) :=
  RegularCoordinate.weightedSum_homogeneous _ _ (innerCount_homogeneous P hn hi) _ _

omit [Group.IsPerfect P.Group] in
theorem ambientCount_positive_conj (g : AmbientGroup P hn hi) (x : ambientSubgroup P hn hi)
    (hsgn : ReflectionTriples.signHom H g = 1) :
    ambientCount P hn hi (RegularCoordinate.conjugate (innerSubgroup P hn hi) g x) =
      ambientCount P hn hi x := by
  change Equiv.Perm.sign g.right = 1 at hsgn
  have h := RegularCoordinate.weightedSum_conjugate (innerSubgroup P hn hi) (innerCount P hn hi)
    (innerCount_invariant P hn hi) ReflectionTriples.orientation ReflectionTriples.orientation_abs
    g x 1 (fun i => by
      rw [one_mul, ReflectionTriples.orientation_mul,
        ReflectionTriples.orientation_of_sign_one hsgn, mul_one])
  simpa only [ambientCount, one_mul] using h

omit [Group.IsPerfect P.Group] in
theorem ambientCount_mirror (x : ambientSubgroup P hn hi) :
    ambientCount P hn hi (RegularCoordinate.conjugate (innerSubgroup P hn hi)
      (SemidirectProduct.inr ReflectionTriples.reflection) x) = -ambientCount P hn hi x := by
  have h := RegularCoordinate.weightedSum_conjugate (innerSubgroup P hn hi) (innerCount P hn hi)
    (innerCount_invariant P hn hi) ReflectionTriples.orientation ReflectionTriples.orientation_abs
    (SemidirectProduct.inr ReflectionTriples.reflection) x (-1) (fun i => by
      change _ = -1 * ReflectionTriples.orientation (i * ReflectionTriples.reflection)
      rw [ReflectionTriples.orientation_mul, ReflectionTriples.orientation_reflection]
      ring)
  simpa only [ambientCount, neg_one_mul] using h

/-- Place the inner test in the positive identity coordinate. -/
def ambientWindow (x : P.Group) : ambientSubgroup P hn hi :=
  ⟨SemidirectProduct.inl (point (1 : D₆) (innerWindow P hn hi x)), by
    change _ ∈ RegularCoordinate.coordinateSubgroup D₆ (innerSubgroup P hn hi)
    rw [RegularCoordinate.mem_coordinateSubgroup]
    refine ⟨rfl, fun i => ?_⟩
    change point (1 : D₆) (innerWindow P hn hi x) i ∈ _
    by_cases h : i = 1
    · subst i
      rw [FiniteCoordinate.point_apply_same]
      exact innerWindow_mem P hn hi x
    · rw [FiniteCoordinate.point_apply_ne h]
      exact Subgroup.one_mem _⟩

theorem ambientCount_window (x : P.Group) (hx : x ≠ 1) :
    ambientCount P hn hi (ambientWindow P hn hi x) = 2 := by
  have h := RegularCoordinate.weightedSum_point (innerSubgroup P hn hi) (innerCount P hn hi)
    (innerCount_homogeneous P hn hi) ReflectionTriples.orientation ReflectionTriples.orientation_abs
    (ambientWindow P hn hi x) 1 (innerWindowElement P hn hi x) rfl
  rw [ReflectionTriples.orientation_one, one_mul, innerCount_window P hn hi x hx] at h
  exact h

theorem windowWord_outer_point (a : D₆ → H) (hₐ : a 1 = DihedralCoordinate.stable t₀)
    (x : P.Group) :
    windowWord (SemidirectProduct.inl a : AmbientGroup P hn hi)
      (SemidirectProduct.inl (point (1 : D₆) (innerEmbedding P hn hi x))) =
    (ambientWindow P hn hi x).val := by
  rw [← map_windowWord, windowWord_point, hₐ]
  rfl

end

end Undec.FiveValues.Reflection
