module

public import Undec.Group.HNN.FiniteCoordinateLift
public import Undec.Group.Quasimorphism
public import Mathlib.GroupTheory.SemidirectProduct

/-! Coordinate quasimorphisms on regular finite permutation extensions. -/

@[expose] public section

namespace Undec.Quasimorphism

/-- Pull a count back along a group homomorphism with the same defect bound. -/
def pullback {G H : Type*} [Group G] [Group H] (q : Quasimorphism H) (f : G →* H) :
    Quasimorphism G where
  toFun g := q (f g)
  defectBound := q.defectBound
  defectBound_nonneg := q.defectBound_nonneg
  defect_le x y := by rw [map_mul]; exact q.defect_le (f x) (f y)

@[simp] theorem pullback_apply {G H : Type*} [Group G] [Group H]
    (q : Quasimorphism H) (f : G →* H) (x : G) :
    q.pullback f x = q (f x) := rfl

@[simp] theorem pullback_defectBound {G H : Type*} [Group G] [Group H]
    (q : Quasimorphism H) (f : G →* H) :
    (q.pullback f).defectBound = q.defectBound := rfl

theorem Homogeneous.pullback {G H : Type*} [Group G] [Group H] {q : Quasimorphism H}
    (hq : Homogeneous q) (f : G →* H) : Homogeneous (q.pullback f) := by
  intro x n
  change q (f (x ^ n)) = (n : ℝ) * q (f x)
  rw [map_zpow]
  exact hq _ _

end Undec.Quasimorphism

namespace Undec.RegularCoordinate

open scoped BigOperators

variable {D Γ : Type*} [Group D] [Group Γ]

/-- The right regular shifts of a direct power, acting by pullback. -/
def shift (D Γ : Type*) [Group D] [Group Γ] : D →* MulAut (D → Γ) where
  toFun d :=
    { toFun := fun x i => x (i * d)
      invFun := fun x i => x (i * d⁻¹)
      left_inv := fun x => funext fun i => by simp [mul_assoc]
      right_inv := fun x => funext fun i => by simp [mul_assoc]
      map_mul' := fun _ _ => rfl }
  map_one' := MulEquiv.ext fun x => funext fun i => by change x (i * 1) = x i; rw [mul_one]
  map_mul' a b := MulEquiv.ext fun x => funext fun i => by
    change x (i * (a * b)) = x (i * a * b)
    rw [mul_assoc]

@[simp] theorem shift_apply (d : D) (x : D → Γ) (i : D) :
    shift D Γ d x i = x (i * d) := rfl

abbrev Ambient (D Γ : Type*) [Group D] [Group Γ] :=
  SemidirectProduct (D → Γ) D (shift D Γ)

theorem inr_conj_inl (g : D) (x : D → Γ) :
    (SemidirectProduct.inr g : Ambient D Γ) * SemidirectProduct.inl x *
      (SemidirectProduct.inr g)⁻¹ = SemidirectProduct.inl (shift D Γ g x) := by
  rw [← map_inv, ← SemidirectProduct.inl_aut]

theorem conj_inl (g : Ambient D Γ) (x : D → Γ) :
    g * SemidirectProduct.inl x * g⁻¹ =
      SemidirectProduct.inl (g.left * shift D Γ g.right x * g.left⁻¹) := by
  calc
    _ = SemidirectProduct.inl g.left *
        (SemidirectProduct.inr g.right * SemidirectProduct.inl x *
          SemidirectProduct.inr g.right⁻¹) * (SemidirectProduct.inl g.left)⁻¹ := by
      conv_lhs => rw [← SemidirectProduct.inl_left_mul_inr_right g]
      simp only [mul_inv_rev, map_inv, mul_assoc]
    _ = _ := by
      rw [← SemidirectProduct.inl_aut]
      simp only [map_mul, map_inv]

/-- Quotient every coefficient in the wreath product by the same subgroup. -/
def quotient (D : Type*) [Group D] (K : Subgroup Γ) [K.Normal] :
    Ambient D Γ →* Ambient D (Γ ⧸ K) where
  toFun x := ⟨fun i => QuotientGroup.mk' K (x.left i), x.right⟩
  map_one' := SemidirectProduct.ext (funext fun _ => map_one _) rfl
  map_mul' x y := SemidirectProduct.ext (funext fun i => by
    change QuotientGroup.mk' K (x.left i * y.left (i * x.right)) = _
    exact map_mul _ _ _) rfl

/-- Trivial shift and all coefficients in the given subgroup. -/
def coordinateSubgroup (D : Type*) [Group D] (K : Subgroup Γ) [K.Normal] :
    Subgroup (Ambient D Γ) :=
  (quotient D K).ker

instance (D : Type*) [Group D] (K : Subgroup Γ) [K.Normal] :
    (coordinateSubgroup D K).Normal := inferInstanceAs ((quotient D K).ker.Normal)

instance (D : Type*) [Group D] [Finite D] (K : Subgroup Γ) [K.Normal] [K.FiniteIndex] :
    (coordinateSubgroup D K).FiniteIndex := by
  let : Finite (Ambient D (Γ ⧸ K)) := Finite.of_equiv
    ((D → Γ ⧸ K) × D) SemidirectProduct.equivProd.symm
  constructor
  rw [coordinateSubgroup, Subgroup.index_ker]
  exact Nat.card_ne_zero.mpr ⟨inferInstance, inferInstance⟩

theorem mem_coordinateSubgroup (K : Subgroup Γ) [K.Normal] (g : Ambient D Γ) :
    g ∈ coordinateSubgroup D K ↔ g.right = 1 ∧ ∀ i, g.left i ∈ K := by
  change (⟨fun i => QuotientGroup.mk' K (g.left i), g.right⟩ : Ambient D (Γ ⧸ K)) = 1 ↔ _
  constructor
  · intro h
    refine ⟨congrArg SemidirectProduct.right h, fun i => ?_⟩
    exact (QuotientGroup.eq_one_iff (g.left i)).mp
      (congrFun (congrArg SemidirectProduct.left h) i)
  · rintro ⟨hr, hl⟩
    exact SemidirectProduct.ext (funext fun i => (QuotientGroup.eq_one_iff _).mpr (hl i)) hr

/-- Evaluation at a coordinate is multiplicative on the coordinate subgroup. -/
def coordinate (K : Subgroup Γ) [K.Normal] (i : D) : coordinateSubgroup D K →* K where
  toFun x := ⟨x.val.left i, ((mem_coordinateSubgroup K x.val).mp x.property).2 i⟩
  map_one' := Subtype.ext rfl
  map_mul' x y := by
    apply Subtype.ext
    have hx := ((mem_coordinateSubgroup K x.val).mp x.property).1
    change x.val.left i * y.val.left (i * x.val.right) = x.val.left i * y.val.left i
    rw [hx, mul_one]

def conjugate (K : Subgroup Γ) [K.Normal] (g : Ambient D Γ)
    (x : coordinateSubgroup D K) : coordinateSubgroup D K :=
  ⟨g * x.val * g⁻¹, Subgroup.Normal.conj_mem inferInstance _ x.property g⟩

theorem coordinate_conjugate (K : Subgroup Γ) [K.Normal] (g : Ambient D Γ)
    (x : coordinateSubgroup D K) (i : D) :
    coordinate K i (conjugate K g x) =
      ⟨g.left i * (coordinate K (i * g.right) x).val * (g.left i)⁻¹,
        Subgroup.Normal.conj_mem inferInstance _ (coordinate K (i * g.right) x).property _⟩ := by
  apply Subtype.ext
  have hx : x.val = SemidirectProduct.inl x.val.left :=
    SemidirectProduct.ext rfl (((mem_coordinateSubgroup K x.val).mp x.property).1)
  change (g * x.val * g⁻¹).left i = g.left i * x.val.left (i * g.right) * (g.left i)⁻¹
  conv_lhs => rw [hx, conj_inl]
  rfl

variable [Fintype D]

/-- A sum of coordinate quasimorphisms with bounded real weights. -/
noncomputable def weightedSum (K : Subgroup Γ) [K.Normal] (q : Quasimorphism K)
    (weight : D → ℝ) (hweight : ∀ i, |weight i| ≤ 1) : Quasimorphism (coordinateSubgroup D K) where
  toFun x := ∑ i, weight i * q (coordinate K i x)
  defectBound := Fintype.card D * q.defectBound
  defectBound_nonneg := mul_nonneg (Nat.cast_nonneg _) q.defectBound_nonneg
  defect_le x y := by
    simp only [← Finset.sum_sub_distrib, ← mul_sub, map_mul]
    calc
      _ ≤ ∑ i, |weight i * (q (coordinate K i x * coordinate K i y) -
          q (coordinate K i x) - q (coordinate K i y))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : D, q.defectBound := Finset.sum_le_sum fun i _ => by
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_right (hweight i) (abs_nonneg _)).trans
          (by simpa using q.defect_le (coordinate K i x) (coordinate K i y))
      _ = _ := by simp [nsmul_eq_mul]

@[simp] theorem weightedSum_defectBound (K : Subgroup Γ) [K.Normal] (q : Quasimorphism K)
    (weight : D → ℝ) (hweight : ∀ i, |weight i| ≤ 1) :
    (weightedSum K q weight hweight).defectBound = Fintype.card D * q.defectBound := rfl

theorem weightedSum_homogeneous (K : Subgroup Γ) [K.Normal] (q : Quasimorphism K)
    (hq : Quasimorphism.Homogeneous q) (weight : D → ℝ) (hweight : ∀ i, |weight i| ≤ 1) :
    Quasimorphism.Homogeneous (weightedSum K q weight hweight) := by
  intro x k
  change (∑ i, weight i * q (coordinate K i (x ^ k))) =
    (k : ℝ) * ∑ i, weight i * q (coordinate K i x)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zpow, hq]
  ring

/-- An ambient conjugation acts on the weighted count by its effect on the coordinate weights. -/
theorem weightedSum_conjugate (K : Subgroup Γ) [K.Normal] (q : Quasimorphism K)
    (hq : ∀ (g : Γ) (x : K),
      q ⟨g * x.val * g⁻¹, Subgroup.Normal.conj_mem inferInstance _ x.property g⟩ = q x)
    (weight : D → ℝ) (hweight : ∀ i, |weight i| ≤ 1)
    (g : Ambient D Γ) (x : coordinateSubgroup D K) (factor : ℝ)
    (hshift : ∀ i, weight i = factor * weight (i * g.right)) :
    weightedSum K q weight hweight (conjugate K g x) =
      factor * weightedSum K q weight hweight x := by
  change (∑ i, weight i * q (coordinate K i (conjugate K g x))) =
    factor * ∑ i, weight i * q (coordinate K i x)
  simp only [coordinate_conjugate, hq]
  rw [Finset.mul_sum]
  calc
    _ = ∑ i, factor * (weight (i * g.right) * q (coordinate K (i * g.right) x)) :=
      Finset.sum_congr rfl fun i _ => by rw [hshift i, mul_assoc]
    _ = _ := Equiv.sum_comp (Equiv.mulRight g.right) (fun i => factor * (weight i * q (coordinate K i x)))

theorem weightedSum_point [DecidableEq D] (K : Subgroup Γ) [K.Normal] (q : Quasimorphism K)
    (hq : Quasimorphism.Homogeneous q) (weight : D → ℝ) (hweight : ∀ i, |weight i| ≤ 1)
    (x : coordinateSubgroup D K) (i : D) (k : K)
    (hx : x.val.left = FiniteCoordinate.point i k.val) :
    weightedSum K q weight hweight x = weight i * q k := by
  change (∑ j, weight j * q (coordinate K j x)) = _
  rw [Finset.sum_eq_single i]
  · have hi : coordinate K i x = k := Subtype.ext (by
      change x.val.left i = k.val
      rw [hx, FiniteCoordinate.point_apply_same])
    rw [hi]
  · intro j _ hji
    have hj : coordinate K j x = 1 := Subtype.ext (by
      change x.val.left j = 1
      rw [hx, FiniteCoordinate.point_apply_ne hji])
    simp [hj, hq.map_one]
  · simp

end Undec.RegularCoordinate
