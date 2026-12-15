module

public import Undec.Group.HNN.CoordinateLift

/-! Solvability of the three-involution quotient with periods four, four and two. -/

@[expose] public section

namespace Undec.CoordinateLift

open Subgroup

variable {G : Type*} [Group G]

private theorem inv_of_square {u : G} (hu : u ^ 2 = 1) : u⁻¹ = u :=
  inv_eq_of_mul_eq_one_right (by simpa [pow_two] using hu)

private theorem conj_mul_eq (g u v : G) :
    g * (u * v) * g⁻¹ = (g * u * g⁻¹) * (g * v * g⁻¹) := by group

/-- Two commuting involutions and a third involution with both adjacent
products of order dividing four generate a solvable group. -/
theorem solvable_of_four (x y z : G) (hgen : closure {x, y, z} = ⊤)
    (hx : x ^ 2 = 1) (hy : y ^ 2 = 1) (hz : z ^ 2 = 1)
    (hyz : Commute y z) (hxy : (x * y) ^ 4 = 1) (hxz : (x * z) ^ 4 = 1) :
    Group.IsSolvable G := by
  let Y := x * y * x⁻¹
  let Z := x * z * x⁻¹
  have hY : Y ^ 2 = 1 := by dsimp [Y]; rw [conj_pow, hy]; simp
  have hZ : Z ^ 2 = 1 := by dsimp [Z]; rw [conj_pow, hz]; simp
  have hcomm (v : G) (hv : v ^ 2 = 1) (h : (x * v) ^ 4 = 1) :
      Commute v (x * v * x⁻¹) := by
    apply (commute_of_sq_mul_eq_one (y := v) (by rw [conj_pow, hv]; simp) hv ?_).symm
    rw [inv_of_square hx, show x * v * x * v = (x * v) ^ 2 by rw [pow_two]; group, ← pow_mul]
    exact h
  have hyY : Commute y Y := hcomm y hy hxy
  have hzZ : Commute z Z := hcomm z hz hxz
  have hYZ : Commute Y Z := hyz.conj x
  let a := y * Z
  let b := z * Y
  have hab : Commute a b :=
    (hyz.mul_right hyY).mul_left (hzZ.symm.mul_right hYZ.symm)
  let N := closure ({a, b} : Set G)
  have ha : a ∈ N := subset_closure (by simp)
  have hb : b ∈ N := subset_closure (by simp)
  have hxn (v : G) : x * (x * v * x⁻¹) * x⁻¹ = v := by
    calc
      _ = (x * x) * v * (x * x)⁻¹ := by group
      _ = v := by rw [← pow_two, hx]; simp
  have hnormalize (g : G) (hg : g ^ 2 = 1)
      (hga : g * a * g⁻¹ ∈ N) (hgb : g * b * g⁻¹ ∈ N) :
      g ∈ normalizer (N : Set G) := by
    have hle : N ≤ N.comap (MulAut.conj g).toMonoidHom := by
      change closure {a, b} ≤ N.comap (MulAut.conj g).toMonoidHom
      rw [closure_le]
      intro u hu
      rcases Set.mem_insert_iff.mp hu with rfl | hu
      · exact hga
      · obtain rfl := Set.mem_singleton_iff.mp hu
        exact hgb
    apply mem_normalizer_iff.mpr
    intro u
    refine ⟨fun h => hle h, fun h => ?_⟩
    have hh := hle h
    change g * (g * u * g⁻¹) * g⁻¹ ∈ N at hh
    rw [show g * (g * u * g⁻¹) * g⁻¹ = (g * g) * u * (g * g)⁻¹ by group,
      ← pow_two, hg] at hh
    simpa using hh
  have hxa : x * a * x⁻¹ = b⁻¹ := by
    change x * (y * Z) * x⁻¹ = (z * Y)⁻¹
    rw [conj_mul_eq, show x * Z * x⁻¹ = z from hxn z,
      mul_inv_rev, inv_of_square hY, inv_of_square hz]
  have hxb : x * b * x⁻¹ = a⁻¹ := by
    change x * (z * Y) * x⁻¹ = (y * Z)⁻¹
    rw [conj_mul_eq, show x * Y * x⁻¹ = y from hxn y,
      mul_inv_rev, inv_of_square hZ, inv_of_square hy]
  have hya : y * a * y⁻¹ = a⁻¹ := by
    change y * (y * Z) * y⁻¹ = (y * Z)⁻¹
    rw [← mul_assoc y y Z, ← pow_two, hy, one_mul, mul_inv_rev, inv_of_square hZ]
  have hzb : z * b * z⁻¹ = b⁻¹ := by
    change z * (z * Y) * z⁻¹ = (z * Y)⁻¹
    rw [← mul_assoc z z Y, ← pow_two, hz, one_mul, mul_inv_rev, inv_of_square hY]
  have hyb : y * b * y⁻¹ = b := by
    rw [(hyz.mul_right hyY).eq, mul_assoc, mul_inv_cancel, mul_one]
  have hza : z * a * z⁻¹ = a := by
    rw [(hyz.symm.mul_right hzZ).eq, mul_assoc, mul_inv_cancel, mul_one]
  have hnormal : normalizer (N : Set G) = ⊤ := by
    apply top_unique
    rw [← hgen, closure_le]
    intro u hu
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
    rcases hu with rfl | rfl | rfl
    · apply hnormalize _ hx
      · rw [hxa]; exact N.inv_mem hb
      · rw [hxb]; exact N.inv_mem ha
    · apply hnormalize _ hy
      · rw [hya]; exact N.inv_mem ha
      · rw [hyb]; exact hb
    · apply hnormalize _ hz
      · rw [hza]; exact ha
      · rw [hzb]; exact N.inv_mem hb
  let : N.Normal := normalizer_eq_top_iff.mp hnormal
  have hpair : ({a, b} : Set G).Pairwise Commute := by
    intro p hp q hq _
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    · exact Commute.refl _
    · exact hab
    · exact hab.symm
    · exact Commute.refl _
  let : IsMulCommutative N := isMulCommutative_closure hpair
  let π := QuotientGroup.mk' N
  have hzb' : π z * π Y = 1 := by
    rw [← map_mul]
    exact (QuotientGroup.eq_one_iff b).mpr hb
  have hz' : π z = π Y := (eq_inv_of_mul_eq_one_left hzb').trans
    (by rw [← map_inv, inv_of_square hY])
  have hgen' : closure {π x, π y, (1 : G ⧸ N)} = ⊤ := by
    have h := generated_image π (QuotientGroup.mk'_surjective N) x y z hgen
    apply top_unique
    rw [← h, closure_le]
    intro u hu
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
    rcases hu with rfl | rfl | rfl
    · exact subset_closure (by simp)
    · exact subset_closure (by simp)
    · let S := closure ({π x, π y, (1 : G ⧸ N)} : Set (G ⧸ N))
      have hpx : π x ∈ S := subset_closure (by simp)
      have hpy : π y ∈ S := subset_closure (by simp)
      rw [hz']
      change π (x * y * x⁻¹) ∈ S
      rw [map_mul, map_mul, map_inv]
      exact S.mul_mem (S.mul_mem hpx hpy) (S.inv_mem hpx)
  let : Group.IsSolvable (G ⧸ N) := solvable_of_three (π x) (π y) 1 hgen'
    (by rw [← map_pow, hx, map_one]) (by rw [← map_pow, hy, map_one])
    (Commute.one_left _) (Commute.one_left _)
  exact Group.isSolvable_of_subgroup_quotient N

/-- Three involutions with one commuting pair generate a solvable group in each
of the cases of Lemma 7.13. -/
theorem solvable_of_three_involutions (x y z : G) (hgen : closure {x, y, z} = ⊤)
    (hx : x ^ 2 = 1) (hy : y ^ 2 = 1) (hz : z ^ 2 = 1) (hyz : Commute y z)
    (condition : (x = 1 ∨ y = 1 ∨ z = 1) ∨ (Commute x y ∨ Commute x z) ∨
      ((x * y) ^ 4 = 1 ∧ (x * z) ^ 4 = 1)) : Group.IsSolvable G := by
  have rotate : closure {y, z, x} = ⊤ := by
    rw [show ({y, z, x} : Set G) = {x, y, z} by ext; simp [or_comm, or_left_comm], hgen]
  have swap : closure {x, z, y} = ⊤ := by
    rw [show ({x, z, y} : Set G) = {x, y, z} by ext; simp [or_comm], hgen]
  rcases condition with (eq | eq | eq) | (comm | comm) | ⟨xy, xz⟩
  · subst x
    exact solvable_of_three y z 1 rotate hy hz (Commute.one_left _) (Commute.one_left _)
  · subst y
    exact solvable_of_three x z 1 swap hx hz (Commute.one_left _) (Commute.one_left _)
  · subst z
    exact solvable_of_three x y 1 hgen hx hy (Commute.one_left _) (Commute.one_left _)
  · exact solvable_of_three x z y swap hx hz comm.symm hyz
  · exact solvable_of_three x y z hgen hx hy comm.symm hyz.symm
  · exact solvable_of_four x y z hgen hx hy hz hyz xy xz

/-- A new fourth-power relation kills perfect subgroups in the indicated quotient. -/
theorem perfect_le_of_four (P N : Subgroup G) [Group.IsPerfect P] [N.Normal]
    (x y z : G) (hgen : closure {x, y, z} = ⊤)
    (hx : x ^ 2 = 1) (hy : y ^ 2 = 1) (hz : z ^ 2 = 1)
    (hyz : Commute y z) (hxz : (x * z) ^ 4 = 1) (hxy : (x * y) ^ 4 ∈ N) :
    P ≤ N := by
  let π := QuotientGroup.mk' N
  have hxy' : (π x * π y) ^ 4 = 1 := by
    rw [← map_mul, ← map_pow]
    exact (QuotientGroup.eq_one_iff ((x * y) ^ 4)).mpr hxy
  let : Group.IsSolvable (G ⧸ N) := solvable_of_four (π x) (π y) (π z)
    (generated_image π (QuotientGroup.mk'_surjective N) x y z hgen)
    (by rw [← map_pow, hx, map_one]) (by rw [← map_pow, hy, map_one])
    (by rw [← map_pow, hz, map_one]) (hyz.map π) hxy'
    (by rw [← map_mul, ← map_pow, hxz, map_one])
  exact perfect_le_of_solvable_quotient P N

end Undec.CoordinateLift
