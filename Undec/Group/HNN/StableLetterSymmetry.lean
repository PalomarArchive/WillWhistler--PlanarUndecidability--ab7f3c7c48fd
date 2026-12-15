module

public import Undec.Group.HNN.HomogeneousCounts

/-! The HNN symmetry exchanging the associated subgroups and inverting the stable letter. -/

@[expose] public section

namespace Undec.HNN

open HNNExtension (of t toSubgroup)
open DoubleCoset (doubleCoset mem_doubleCoset)
open Filter

variable {G : Type*} [Group G] {A B : Subgroup G} {φ : A ≃* B}

/-- An involution of the base which interchanges the associated subgroups and reverses `φ`. -/
structure ReversingData (φ : A ≃* B) where
  base : G ≃* G
  base_involutive : Function.Involutive base
  swap : ∀ x : G, base x ∈ B ↔ x ∈ A
  compatible : ∀ x : A, base (φ x : G) = (φ.symm ⟨base (x : G), (swap x).2 x.property⟩ : G)

namespace ReversingData

variable (d : ReversingData φ)

private theorem swap_signed (u : ℤˣ) (x : G) :
    d.base x ∈ toSubgroup A B (-u) ↔ x ∈ toSubgroup A B u := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact d.swap x
  · simpa only [neg_neg, HNNExtension.toSubgroup_one, HNNExtension.toSubgroup_neg_one,
      d.base_involutive x] using (d.swap (d.base x)).symm

/-- Extend the involution to the HNN extension, sending `t` to `t⁻¹`. -/
def extensionHom : HNNExtension G A B φ →* HNNExtension G A B φ :=
  HNNExtension.lift (of.comp d.base.toMonoidHom) t⁻¹ fun a => by
    change t⁻¹ * of (d.base (a : G)) = of (d.base (φ a : G)) * t⁻¹
    rw [d.compatible a]
    exact HNNExtension.inv_t_mul_of ⟨d.base (a : G), (d.swap a).2 a.property⟩

@[simp] theorem extensionHom_of (x : G) : d.extensionHom (of x) = of (d.base x) := by
  simp [extensionHom]

@[simp] theorem extensionHom_t : d.extensionHom t = t⁻¹ := by simp [extensionHom]

theorem extensionHom_involutive : Function.Involutive d.extensionHom := by
  have h : d.extensionHom.comp d.extensionHom = MonoidHom.id _ := by
    apply HNNExtension.hom_ext
    · ext x
      simp [d.base_involutive x]
    · simp
  intro x
  exact DFunLike.congr_fun h x

/-- The symmetry of order dividing two on the extension. -/
def extension : HNNExtension G A B φ ≃* HNNExtension G A B φ :=
  { d.extensionHom with
    toFun := d.extensionHom
    invFun := d.extensionHom
    left_inv := d.extensionHom_involutive
    right_inv := d.extensionHom_involutive }

@[simp] theorem extension_apply (g : HNNExtension G A B φ) : d.extension g = d.extensionHom g := rfl

private def flipSyllable (a : Syllable G) : Syllable G := (-a.1, d.base a.2)

private def flipWord (w : ReducedWord G A B) : ReducedWord G A B where
  head := d.base w.head
  toList := w.toList.map d.flipSyllable
  chain := by
    rw [List.isChain_map]
    apply w.chain.imp
    intro a b hab h
    exact congrArg Neg.neg (hab ((d.swap_signed a.1 a.2).mp h))

private theorem extensionHom_stablePower (a : ℤˣ) :
    d.extensionHom (stablePower φ a) = stablePower φ (-a) := by
  simp [stablePower, zpow_neg]

private theorem prod_flipWord (w : ReducedWord G A B) :
    (d.flipWord w).prod φ = d.extensionHom (w.prod φ) := by
  rw [prod_eq_head_mul_syllableProduct, prod_eq_head_mul_syllableProduct, map_mul, extensionHom_of]
  change of (d.base w.head) * syllableProduct φ (w.toList.map d.flipSyllable) = _
  congr 1
  induction w.toList with
  | nil => simp
  | cons a l ih =>
    simp [flipSyllable, ih, extensionHom_stablePower]

private def flipPair (p : PairClass G) : PairClass G := (-p.1, -p.2.1, d.base '' p.2.2)

private theorem pairClass_flipSyllable (a b : Syllable G) :
    pairClass A B (d.flipSyllable a) (d.flipSyllable b) = d.flipPair (pairClass A B a b) := by
  change (-a.1, -b.1, doubleCoset (d.base a.2) (toSubgroup A B (-a.1))
    (toSubgroup A B (-(-b.1)))) =
    (-a.1, -b.1, d.base '' doubleCoset a.2 (toSubgroup A B a.1) (toSubgroup A B (-b.1)))
  congr 2
  ext g
  constructor
  · intro hg
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_doubleCoset.mp hg
    change x ∈ toSubgroup A B (-a.1) at hx
    change y ∈ toSubgroup A B (-(-b.1)) at hy
    have hxl : d.base.symm x ∈ toSubgroup A B a.1 :=
      (d.swap_signed _ _).mp (by simpa only [MulEquiv.apply_symm_apply] using hx)
    have hyr : d.base.symm y ∈ toSubgroup A B (-b.1) :=
      (d.swap_signed _ _).mp (by simpa only [MulEquiv.apply_symm_apply] using hy)
    exact ⟨d.base.symm x * a.2 * d.base.symm y,
      mem_doubleCoset.mpr ⟨_, hxl, _, hyr, rfl⟩, by simp⟩
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_doubleCoset.mp hg
    exact mem_doubleCoset.mpr ⟨d.base x, (d.swap_signed _ _).mpr hx,
      d.base y, (d.swap_signed _ _).mpr hy, by simp⟩

private theorem pairClasses_flipSyllable (l : List (Syllable G)) :
    pairClasses A B (l.map d.flipSyllable) = (pairClasses A B l).map d.flipPair := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l =>
      simpa only [List.map_cons, pairClasses, pairClass_flipSyllable, List.cons.injEq, true_and]
        using ih

private theorem flipPair_trivial (p : PairClass G) : (d.flipPair p).IsTrivial ↔ p.IsTrivial := by
  have h : (1 : G) ∈ d.base '' p.2.2 ↔ (1 : G) ∈ p.2.2 := by
    constructor
    · rintro ⟨x, hx, he⟩
      exact (d.base.injective (he.trans (map_one d.base).symm)) ▸ hx
    · intro hx
      exact ⟨1, hx, map_one d.base⟩
  simp [PairClass.IsTrivial, flipPair, h]

private theorem flipPair_trivialIndicator (p : PairClass G) :
    (d.flipPair p).trivialIndicator = p.trivialIndicator := by
  classical
  simp [PairClass.trivialIndicator, flipPair_trivial]

private theorem flipPair_turnIndicator (p : PairClass G) :
    (d.flipPair p).turnIndicator = p.turnIndicator := by
  simp [PairClass.turnIndicator, flipPair]

private theorem flipPair_pairWeight (p : PairClass G) :
    (d.flipPair p).pairWeight = -p.pairWeight := by
  rw [PairClass.pairWeight, flipPair_trivialIndicator, PairClass.pairWeight]
  simp [flipPair]

private theorem flipPair_windowWeight (p q : PairClass G) :
    (d.flipPair p).windowWeight (d.flipPair q) = p.windowWeight q := by
  simp [PairClass.windowWeight, flipPair_trivialIndicator, flipPair_turnIndicator]

private theorem pairTotal_map_flipPair (l : List (PairClass G)) :
    pairTotal (l.map d.flipPair) = -pairTotal l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change (d.flipPair a).pairWeight + pairTotal (l.map d.flipPair) =
      -(a.pairWeight + pairTotal l)
    rw [flipPair_pairWeight, ih, neg_add]

private theorem windowTotal_map_flipPair (l : List (PairClass G)) :
    windowTotal (l.map d.flipPair) = windowTotal l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l =>
      change (d.flipPair a).windowWeight (d.flipPair b) + windowTotal ((b :: l).map d.flipPair) =
        a.windowWeight b + windowTotal (b :: l)
      rw [flipPair_windowWeight, ih]

/-- The pair count is negated by the symmetry. -/
theorem pairCount_extensionHom (g : HNNExtension G A B φ) :
    pairCount φ (d.extensionHom g) = -pairCount φ g := by
  let w := reducedRepresentative φ g
  have hp : w.prod φ = g := prod_reducedRepresentative φ g
  rw [← hp, ← prod_flipWord, pairCount_prod, pairCount_prod]
  change pairTotal (pairClasses A B (w.toList.map d.flipSyllable)) = _
  rw [pairClasses_flipSyllable, pairTotal_map_flipPair]

/-- The window count is invariant under the symmetry. -/
theorem windowCount_extensionHom (g : HNNExtension G A B φ) :
    windowCount φ (d.extensionHom g) = windowCount φ g := by
  let w := reducedRepresentative φ g
  have hp : w.prod φ = g := prod_reducedRepresentative φ g
  rw [← hp, ← prod_flipWord, windowCount_prod, windowCount_prod]
  change windowTotal (pairClasses A B (w.toList.map d.flipSyllable)) = _
  rw [pairClasses_flipSyllable, windowTotal_map_flipPair]

/-- The homogeneous pair count changes sign under the symmetry. -/
theorem homogeneousPair_extensionHom (g : HNNExtension G A B φ) :
    homogeneousPairQuasimorphism φ (d.extensionHom g) = -homogeneousPairQuasimorphism φ g := by
  let f := pairQuasimorphism φ
  have ht := f.tendsto_homogenize (pairQuasimorphism_antisymmetric φ)
  refine tendsto_nhds_unique (ht (d.extensionHom g)) ((ht g).neg.congr fun n => ?_)
  change -((pairCount φ (g ^ n) : ℝ) / (n : ℝ)) = (pairCount φ (d.extensionHom g ^ n) : ℝ) / (n : ℝ)
  rw [← map_pow, pairCount_extensionHom, Int.cast_neg, neg_div]

/-- The homogeneous window count is invariant under the symmetry. -/
theorem homogeneousWindow_extensionHom (g : HNNExtension G A B φ) :
    homogeneousWindowQuasimorphism φ (d.extensionHom g) = homogeneousWindowQuasimorphism φ g := by
  let f := windowQuasimorphism φ
  have ht := f.tendsto_homogenize (windowQuasimorphism_antisymmetric φ)
  refine tendsto_nhds_unique (ht (d.extensionHom g)) ((ht g).congr fun n => ?_)
  change (windowCount φ (g ^ n) : ℝ) / (n : ℝ) =
    (windowCount φ (d.extensionHom g ^ n) : ℝ) / (n : ℝ)
  rw [← map_pow, windowCount_extensionHom]

end ReversingData

end Undec.HNN
