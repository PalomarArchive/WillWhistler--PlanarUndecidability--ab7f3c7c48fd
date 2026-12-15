module

public import Undec.Group.Quasimorphism
public import Undec.Network.Pictures
public import Mathlib.GroupTheory.Transfer

/-! Transfer on groups with a finite-index abelian subgroup. -/

@[expose] public section

namespace Undec

open scoped BigOperators IsMulCommutative

namespace Quasimorphism

variable {G : Type*} [Group G]

/-- A homogeneous quasimorphism is additive on commuting elements. -/
theorem map_mul_of_commute (f : Quasimorphism G) (homogeneous : Homogeneous f)
    {x y : G} (commute : Commute x y) : f (x * y) = f x + f y := by
  have bound (k : ℕ) : (k : ℝ) * |f (x * y) - f x - f y| ≤ f.defectBound := by
    have estimate := f.defect_le (x ^ k) (y ^ k)
    rw [← commute.mul_pow, homogeneous.map_pow, homogeneous.map_pow, homogeneous.map_pow,
      ← mul_sub, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg k)] at estimate
    exact estimate
  by_contra different
  have positive : 0 < |f (x * y) - f x - f y| := abs_pos.mpr (by
    intro zero
    exact different (by linarith))
  obtain ⟨k, hk⟩ := exists_nat_gt (f.defectBound / |f (x * y) - f x - f y|)
  exact (not_lt_of_ge (bound k)) ((div_lt_iff₀ positive).mp hk)

end Quasimorphism

namespace Transfer

open MulAction Subgroup

variable {G : Type*} [Group G]

/-- The coset cycles of the action of a fixed element. -/
abbrev Cycle (A : Subgroup G) (g : G) := orbitRel.Quotient (zpowers g) (G ⧸ A)

/-- The factor associated with one cycle of the coset action. -/
noncomputable def cycleFactor (A : Subgroup G) (g : G) (i : Cycle A g) : A :=
  ⟨i.out.out⁻¹ * g ^ Function.minimalPeriod (g • ·) i.out * i.out.out,
    QuotientGroup.out_conj_pow_minimalPeriod_mem A g i.out⟩

/-- The transfer homomorphism to an abelian subgroup of finite index. -/
noncomputable def ver (A : Subgroup G) [A.FiniteIndex] [IsMulCommutative A] : G →* A :=
  MonoidHom.transfer (MonoidHom.id A)

/-- The transfer is the product of the conjugated powers from the coset cycles. -/
theorem ver_eq_prod_cycles (A : Subgroup G) [A.FiniteIndex] [IsMulCommutative A]
    (g : G) [Fintype (Cycle A g)] : ver A g = ∏ i : Cycle A g, cycleFactor A g i :=
  MonoidHom.transfer_eq_prod_quotient_orbitRel_zpowers_quot (MonoidHom.id A) g

/-- Transfer the restriction of an invariant homogeneous quasimorphism to
an abelian subgroup, then divide by the index to extend it to the ambient group. -/
theorem exists_hom_extension (A H : Subgroup G) [A.FiniteIndex] [IsMulCommutative A] [H.Normal]
    (included : A ≤ H) (f : Quasimorphism H) (homogeneous : Quasimorphism.Homogeneous f)
    (invariant : ∀ (t : G) (x : H),
      f ⟨t * x.val * t⁻¹, Subgroup.Normal.conj_mem inferInstance _ x.property t⟩ = f x) :
    ∃ χ : G →* Multiplicative ℝ, ∀ x : H, (χ x.val).toAdd = f x := by
  classical
  let restriction : A →* Multiplicative ℝ := {
    toFun := fun a => Multiplicative.ofAdd (f (A.inclusion included a))
    map_one' := by rw [map_one]; exact congrArg Multiplicative.ofAdd homogeneous.map_one
    map_mul' := fun a b => by
      have commute : Commute (A.inclusion included a) (A.inclusion included b) :=
        (Commute.all a b).map (A.inclusion included)
      rw [map_mul]
      exact congrArg Multiplicative.ofAdd (f.map_mul_of_commute homogeneous commute) }
  let transferred := MonoidHom.transfer restriction
  let χ : G →* Multiplicative ℝ := {
    toFun := fun g => Multiplicative.ofAdd ((transferred g).toAdd / (A.index : ℝ))
    map_one' := by rw [map_one]; exact congrArg Multiplicative.ofAdd (zero_div _)
    map_mul' := fun x y => by
      rw [map_mul]
      exact congrArg Multiplicative.ofAdd (add_div _ _ _) }
  refine ⟨χ, fun x => ?_⟩
  let : Fintype (Cycle A x.val) := Fintype.ofFinite _
  have cycle (i : Cycle A x.val) :
      restriction (cycleFactor A x.val i) = Multiplicative.ofAdd
        ((Function.minimalPeriod (x.val • ·) i.out : ℝ) * f x) := by
    let j := Function.minimalPeriod (x.val • ·) i.out
    have conjugate : A.inclusion included (cycleFactor A x.val i) =
        ⟨i.out.out⁻¹ * (x ^ j).val * (i.out.out⁻¹)⁻¹,
          Subgroup.Normal.conj_mem inferInstance _ (x ^ j).property i.out.out⁻¹⟩ := by
      apply Subtype.ext
      simp only [cycleFactor, coe_inclusion, coe_pow, inv_inv, j]
    change Multiplicative.ofAdd (f (A.inclusion included (cycleFactor A x.val i))) = _
    rw [conjugate, invariant, homogeneous.map_pow]
  have response : (transferred x.val).toAdd = (A.index : ℝ) * f x := by
    dsimp only [transferred]
    rw [MonoidHom.transfer_eq_prod_quotient_orbitRel_zpowers_quot]
    change (∏ i : Cycle A x.val, restriction (cycleFactor A x.val i)).toAdd = _
    simp only [cycle, ← ofAdd_sum, ← Finset.sum_mul, ← Nat.cast_sum, ← A.index_eq_sum_minimalPeriod]
    rfl
  have index_ne : (A.index : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr FiniteIndex.index_ne_zero
  change (transferred x.val).toAdd / (A.index : ℝ) = f x
  rw [response, mul_comm, mul_div_cancel_right₀ _ index_ne]

/-- Lemma 9.14(3). Restriction to the intersection with a finite-index abelian
subgroup supplies an extension even when that subgroup is not contained in `H`. -/
theorem exists_hom_extension_of_virtuallyAbelian {G : Type} [Group G] (virtually : VirtuallyAbelian G)
    (H : Subgroup G) [H.Normal] [H.FiniteIndex]
    (f : Quasimorphism H) (homogeneous : Quasimorphism.Homogeneous f)
    (invariant : ∀ (t : G) (x : H),
      f ⟨t * x.val * t⁻¹, Subgroup.Normal.conj_mem inferInstance _ x.property t⟩ = f x) :
    ∃ χ : G →* Multiplicative ℝ, ∀ x : H, (χ x.val).toAdd = f x := by
  obtain ⟨A, finiteIndex, commutative⟩ := virtually
  let : A.FiniteIndex := finiteIndex
  let : IsMulCommutative (A ⊓ H : Subgroup G) := ⟨⟨fun a b => Subtype.ext
    (commutative a.val a.property.1 b.val b.property.1)⟩⟩
  exact exists_hom_extension (A ⊓ H) H inf_le_right f homogeneous invariant

/-- A homogeneous quasimorphism on a virtually abelian group is a homomorphism. -/
theorem exists_hom_of_virtuallyAbelian {G : Type} [Group G] (virtually : VirtuallyAbelian G)
    (f : Quasimorphism G) (homogeneous : Quasimorphism.Homogeneous f) :
    ∃ χ : G →* Multiplicative ℝ, ∀ x, (χ x).toAdd = f x := by
  let top := (⊤ : Subgroup G)
  let fTop : Quasimorphism top := ⟨fun x => f x.val, f.defectBound,
    f.defectBound_nonneg, fun x y => f.defect_le x.val y.val⟩
  have homogeneousTop : Quasimorphism.Homogeneous fTop := fun x k => homogeneous x.val k
  obtain ⟨χ, agrees⟩ := exists_hom_extension_of_virtuallyAbelian virtually top fTop homogeneousTop
    (fun t x => f.map_conj homogeneous x.val t)
  exact ⟨χ, fun x => agrees ⟨x, mem_top x⟩⟩

private theorem abelianization_conj (v x : G) (h : IsConj x v) :
    Abelianization.of x = Abelianization.of v := by
  obtain ⟨g, hg⟩ := isConj_iff.mp h
  rw [← hg, map_mul, map_mul, map_inv, mul_comm (Abelianization.of g), mul_assoc, mul_inv_cancel, mul_one]

/-- Any nonempty product of conjugates equal to one gives torsion in the
abelianization. -/
theorem isOfFinOrder_abelianization_of_conjugateProduct {v : G} {k : ℕ} (positive : 0 < k)
    (product : Network.ConjugateProduct (List.replicate k v) 1) : IsOfFinOrder (Abelianization.of v) := by
  obtain ⟨word, classes, value⟩ := product
  have constant : (word.map Abelianization.of) = List.replicate k (Abelianization.of v) := by
    apply List.eq_replicate_iff.mpr
    refine ⟨by simpa using classes.length_eq, ?_⟩
    intro z hz
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
    have reads := classes.mem_iff.mp (List.mem_map_of_mem hx)
    rw [List.map_replicate] at reads
    exact abelianization_conj v x (ConjClasses.mk_eq_mk_iff_isConj.mp (List.eq_of_mem_replicate reads))
  apply isOfFinOrder_iff_pow_eq_one.mpr
  refine ⟨k, positive, ?_⟩
  rw [← List.prod_replicate, ← constant, ← map_list_prod, value, map_one]

/-- If the image of `v` has order `m` in the abelianization, the transfer
produces exactly `A.index * m` conjugates of `v` with product one. -/
theorem conjugateProduct_of_isOfFinOrder_abelianization (A : Subgroup G)
    [A.FiniteIndex] [IsMulCommutative A] {v : G} (finiteOrder : IsOfFinOrder (Abelianization.of v)) :
    let k := A.index * orderOf (Abelianization.of v)
    0 < k ∧ Network.ConjugateProduct (List.replicate k v) 1 := by
  classical
  let m := orderOf (Abelianization.of v)
  let : Fintype (Cycle A v) := Fintype.ofFinite _
  let cycles := (Finset.univ : Finset (Cycle A v)).toList
  let period (i : Cycle A v) := Function.minimalPeriod (v • ·) i.out
  let conjugate (i : Cycle A v) := i.out.out⁻¹ * v * i.out.out
  let word := cycles.flatMap (fun i => List.replicate (period i * m) (conjugate i))
  have length_eq : word.length = A.index * m := by
    simp only [word, List.length_flatMap, List.length_replicate, cycles, Finset.sum_map_toList,
      ← Finset.sum_mul, period, ← A.index_eq_sum_minimalPeriod]
  have classes : (word.map ConjClasses.mk) = List.replicate (A.index * m) (ConjClasses.mk v) := by
    apply List.eq_replicate_iff.mpr
    refine ⟨by rw [List.length_map, length_eq], ?_⟩
    intro z hz
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hx
    rw [List.eq_of_mem_replicate hi, ConjClasses.mk_eq_mk_iff_isConj]
    exact (isConj_iff.mpr ⟨i.out.out⁻¹, by simp [conjugate]⟩).symm
  have raised : (ver A v) ^ m = 1 := by
    rw [← map_pow, ← Abelianization.lift_apply_of (ver A), map_pow, pow_orderOf_eq_one, map_one]
  have blockProd (i : Cycle A v) : conjugate i ^ (period i * m) = (cycleFactor A v i ^ m).val := by
    rw [pow_mul, coe_pow]
    congr 1
    change (i.out.out⁻¹ * v * i.out.out) ^ period i = i.out.out⁻¹ * v ^ period i * i.out.out
    simpa only [inv_inv] using (conj_pow (a := i.out.out⁻¹) (b := v) (i := period i))
  have result : word.prod = 1 := by
    calc
      _ = (cycles.map fun i => (List.replicate (period i * m) (conjugate i)).prod).prod := by
        change ((cycles.map fun i => List.replicate (period i * m) (conjugate i)).flatten).prod = _
        rw [List.prod_flatten, List.map_map]
        rfl
      _ = (cycles.map fun i => A.subtype (cycleFactor A v i ^ m)).prod := by
        simp only [List.prod_replicate, blockProd]
        rfl
      _ = 1 := by
        change (cycles.map (A.subtype ∘ fun i => cycleFactor A v i ^ m)).prod = 1
        rw [← List.map_map, ← map_list_prod]
        simp only [cycles, Finset.prod_map_toList, Finset.prod_pow, ← ver_eq_prod_cycles, raised, map_one]
  refine ⟨Nat.mul_pos (Nat.pos_of_ne_zero FiniteIndex.index_ne_zero) finiteOrder.orderOf_pos,
    ⟨word, ?_, result⟩⟩
  rw [List.map_replicate, classes]

/-- Lemma 9.17. Positive products of conjugates in a virtually abelian group
detect exactly the elements whose images have finite order in the abelianization. -/
theorem conjugateProduct_iff_isOfFinOrder_abelianization (A : Subgroup G)
    [A.FiniteIndex] [IsMulCommutative A] (v : G) :
    (∃ k, 0 < k ∧ Network.ConjugateProduct (List.replicate k v) 1) ↔
      IsOfFinOrder (Abelianization.of v) := by
  exact ⟨fun ⟨_, positive, h⟩ => isOfFinOrder_abelianization_of_conjugateProduct positive h,
    fun finiteOrder => ⟨_, conjugateProduct_of_isOfFinOrder_abelianization A finiteOrder⟩⟩

end Transfer

end Undec
