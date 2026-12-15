module

public import Undec.SingleConstraint.PlatonicLayout

/-! The five plane witnesses and the crossing witness of Observation 1.1. -/

@[expose] public section

namespace Undec.SingleConstraint

open scoped BigOperators

namespace PlatonicExamples

private def constraintRows (m k : ℕ) : List (List (Fin ((2 * m) * k))) :=
  (List.finRange k).map fun v => (List.finRange (2 * m)).map fun i =>
    ⟨2 * m * v.val + i.val, calc
      _ < 2 * m * v.val + 2 * m := Nat.add_lt_add_left i.isLt _
      _ = 2 * m * (v.val + 1) := (Nat.mul_succ _ _).symm
      _ ≤ 2 * m * k := Nat.mul_le_mul_left _ v.isLt⟩


private abbrev parallelPaths : PlatonicLayout 12 :=
  ⟨constraintRows 1 6,
    [[0, 2, 4, 6, 8, 10]],
    [[11, 9, 7, 5, 3, 1]]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem parallelPaths_inc : parallelPaths.HasIncidences 1 6 6 := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem parallelPaths_plane (ω : Qbar) : parallelPaths.code.IsPlane :=
  parallelPaths.plane_of_certificate (ω := ω) parallelPaths_inc (by decide)
    #[2, 5, 0, 23, 6, 9, 4, 3, 10, 13, 8, 7, 14, 17, 12, 11, 18, 21, 16, 15, 22, 1, 20, 19]
    #[0, 0, 0, 2, 5, 1, 4, 6, 9, 5, 8, 10, 13, 9, 12, 19, 17, 13, 19, 23, 22, 17, 23, 3] 6
    (by decide) (by decide) (by decide)
    (by dsimp only; decide) (by decide) (by decide)

private abbrev triangle : PlatonicLayout 12 :=
  ⟨constraintRows 2 3,
    [[0, 4], [2, 8], [6, 10]],
    [[1, 7, 9], [3, 11, 5]]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem triangle_inc : triangle.HasIncidences 2 2 3 := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem triangle_plane (ω : Qbar) : triangle.code.IsPlane :=
  triangle.plane_of_certificate (ω := ω) triangle_inc (by decide)
    #[2, 9, 4, 15, 6, 17, 0, 23, 10, 1, 12, 7, 14, 21, 8, 19, 18, 5, 20, 3, 22, 13, 16, 11]
    #[0, 0, 0, 2, 2, 4, 4, 6, 9, 1, 8, 10, 10, 12, 15, 3, 17, 5, 19, 15, 18, 13, 23, 7] 7
    (by decide) (by decide) (by decide)
    (by dsimp only; decide) (by decide) (by decide)

private abbrev tetrahedron : PlatonicLayout 24 :=
  ⟨constraintRows 3 4,
    [[0, 6], [2, 18], [4, 12], [8, 16], [10, 20], [14, 22]],
    [[1, 11, 19], [3, 23, 13], [5, 17, 7], [9, 15, 21]]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem tetrahedron_inc : tetrahedron.HasIncidences 3 2 3 := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem tetrahedron_plane (ω : Qbar) : tetrahedron.code.IsPlane :=
  tetrahedron.plane_of_certificate (ω := ω) tetrahedron_inc (by decide)
    #[2, 13, 4, 23, 6, 37, 8, 47, 10, 25, 0, 35, 14, 1, 16, 11, 18, 33, 20, 31, 22, 41, 12, 39, 26, 9, 28, 7,
    30, 45, 32, 43, 34, 17, 24, 15, 38, 5, 40, 3, 42, 21, 44, 19, 46, 29, 36, 27]
    #[0, 0, 0, 2, 2, 4, 4, 6, 6, 8, 8, 15, 13, 1, 12, 14, 14, 16, 16, 18, 18, 20, 23, 3, 25, 9, 27, 47, 26,
    28, 31, 19, 33, 17, 35, 11, 37, 5, 39, 23, 38, 40, 40, 42, 42, 44, 47, 7] 9
    (by decide) (by decide) (by decide)
    (by dsimp only; decide) (by decide) (by decide)

private abbrev octahedron : PlatonicLayout 48 :=
  ⟨constraintRows 4 6,
    [[0, 8], [2, 32], [4, 24], [6, 16], [10, 22], [12, 40], [14, 34], [18, 30], [20, 42], [26, 38], [28, 44],
     [36, 46]],
    [[1, 15, 33], [3, 39, 25], [5, 31, 17], [7, 23, 9], [11, 21, 41], [13, 47, 35], [19, 29, 43], [27, 37,
     45]]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem octahedron_inc : octahedron.HasIncidences 4 2 3 := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem octahedron_plane (ω : Qbar) : octahedron.code.IsPlane :=
  octahedron.plane_of_certificate (ω := ω) octahedron_inc (by decide)
    #[2, 17, 4, 31, 6, 65, 8, 79, 10, 49, 12, 63, 14, 33, 0, 47, 18, 1, 20, 15, 22, 45, 24, 43, 26, 81, 28,
    95, 30, 69, 16, 67, 34, 13, 36, 11, 38, 61, 40, 59, 42, 85, 44, 83, 46, 21, 32, 19, 50, 9, 52, 7, 54, 77,
    56, 75, 58, 89, 60, 87, 62, 37, 48, 35, 66, 5, 68, 3, 70, 29, 72, 27, 74, 93, 76, 91, 78, 53, 64, 51, 82,
    25, 84, 23, 86, 41, 88, 39, 90, 57, 92, 55, 94, 73, 80, 71]
    #[0, 0, 0, 2, 2, 4, 4, 6, 6, 8, 8, 10, 10, 12, 15, 19, 17, 1, 16, 18, 18, 20, 20, 22, 22, 24, 24, 26, 26,
    69, 31, 3, 46, 13, 35, 63, 34, 36, 36, 38, 38, 85, 43, 23, 45, 21, 47, 15, 49, 9, 51, 79, 50, 52, 52, 54,
    54, 56, 56, 58, 58, 37, 63, 11, 65, 5, 67, 31, 66, 68, 68, 70, 70, 72, 72, 74, 74, 53, 79, 7, 81, 25, 83,
    43, 82, 84, 84, 86, 86, 57, 91, 75, 93, 73, 95, 27] 13
    (by decide) (by decide) (by decide)
    (by dsimp only; decide) (by decide) (by decide)

private abbrev icosahedron : PlatonicLayout 120 :=
  ⟨constraintRows 5 12,
    [[0, 10], [2, 50], [4, 40], [6, 30], [8, 20], [12, 28], [14, 60], [16, 100], [18, 52], [22, 38], [24,
     70], [26, 62], [32, 48], [34, 80], [36, 72], [42, 58], [44, 90], [46, 82], [54, 108], [56, 92], [64, 78],
     [66, 110], [68, 102], [74, 88], [76, 112], [84, 98], [86, 114], [94, 106], [96, 116], [104, 118]],
    [[1, 19, 51], [3, 59, 41], [5, 49, 31], [7, 39, 21], [9, 29, 11], [13, 27, 61], [15, 69, 101], [17, 109,
     53], [23, 37, 71], [25, 79, 63], [33, 47, 81], [35, 89, 73], [43, 57, 91], [45, 99, 83], [55, 107, 93],
     [65, 77, 111], [67, 119, 103], [75, 87, 113], [85, 97, 115], [95, 105, 117]]⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem icosahedron_inc : icosahedron.HasIncidences 5 2 3 := by decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem icosahedron_plane (ω : Qbar) : icosahedron.code.IsPlane :=
  icosahedron.plane_of_certificate (ω := ω) icosahedron_inc (by decide)
    #[2, 21, 4, 39, 6, 101, 8, 119, 10, 81, 12, 99, 14, 61, 16, 79, 18, 41, 0, 59, 22, 1, 24, 19, 26, 57, 28,
    55, 30, 121, 32, 139, 34, 201, 36, 219, 38, 105, 20, 103, 42, 17, 44, 15, 46, 77, 48, 75, 50, 141, 52,
    159, 54, 125, 56, 123, 58, 25, 40, 23, 62, 13, 64, 11, 66, 97, 68, 95, 70, 161, 72, 179, 74, 145, 76,
    143, 78, 45, 60, 43, 82, 9, 84, 7, 86, 117, 88, 115, 90, 181, 92, 199, 94, 165, 96, 163, 98, 65, 80, 63,
    102, 5, 104, 3, 106, 37, 108, 35, 110, 217, 112, 215, 114, 185, 116, 183, 118, 85, 100, 83, 122, 29, 124,
    27, 126, 53, 128, 51, 130, 157, 132, 155, 134, 221, 136, 239, 138, 205, 120, 203, 142, 49, 144, 47, 146,
    73, 148, 71, 150, 177, 152, 175, 154, 225, 156, 223, 158, 129, 140, 127, 162, 69, 164, 67, 166, 93, 168,
    91, 170, 197, 172, 195, 174, 229, 176, 227, 178, 149, 160, 147, 182, 89, 184, 87, 186, 113, 188, 111,
    190, 213, 192, 211, 194, 233, 196, 231, 198, 169, 180, 167, 202, 33, 204, 31, 206, 137, 208, 135, 210,
    237, 212, 235, 214, 189, 216, 187, 218, 109, 200, 107, 222, 133, 224, 131, 226, 153, 228, 151, 230, 173,
    232, 171, 234, 193, 236, 191, 238, 209, 220, 207]
    #[0, 0, 0, 2, 2, 4, 4, 6, 6, 8, 8, 10, 10, 12, 12, 14, 14, 16, 19, 23, 21, 1, 20, 22, 22, 24, 24, 26, 26,
    28, 28, 30, 30, 32, 32, 107, 37, 105, 39, 3, 58, 40, 40, 79, 42, 44, 44, 46, 46, 48, 48, 127, 53, 125,
    55, 27, 57, 25, 59, 19, 61, 13, 63, 99, 62, 64, 64, 66, 66, 68, 68, 70, 70, 72, 75, 47, 77, 45, 79, 15,
    81, 9, 83, 119, 82, 84, 84, 86, 86, 88, 88, 90, 90, 92, 92, 67, 97, 65, 99, 11, 101, 5, 103, 39, 102,
    104, 104, 106, 106, 108, 108, 110, 110, 112, 112, 87, 117, 85, 119, 7, 121, 29, 123, 55, 122, 124, 124,
    126, 126, 128, 128, 130, 130, 132, 132, 207, 137, 205, 139, 31, 141, 49, 143, 75, 142, 73, 147, 179, 146,
    148, 148, 150, 150, 225, 155, 131, 157, 129, 159, 51, 161, 69, 163, 95, 165, 93, 167, 199, 166, 168, 168,
    170, 170, 172, 172, 174, 174, 149, 179, 71, 181, 89, 183, 115, 185, 113, 187, 215, 186, 188, 188, 190,
    190, 192, 192, 194, 194, 169, 199, 91, 201, 33, 203, 139, 202, 204, 204, 206, 206, 208, 208, 210, 210,
    189, 215, 111, 217, 109, 219, 35, 221, 133, 223, 155, 222, 224, 224, 226, 226, 173, 231, 195, 233, 193,
    235, 211, 237, 209, 239, 135] 21
    (by decide) (by decide) (by decide)
    (by dsimp only; decide) (by decide) (by decide)

private abbrev crossing : PlatonicLayout 12 :=
  ⟨constraintRows 6 1, [[0, 2, 4, 6, 8, 10]], [[1, 3, 5, 7, 9, 11]]⟩

private theorem crossing_inc : crossing.HasIncidences 6 6 6 := by decide

/-- The number of constraint vertices in the exhibited example at each size. -/
def copies : ℕ → ℕ
  | 1 => 6
  | 2 => 3
  | 3 => 4
  | 4 => 6
  | 5 => 12
  | _ => 0

/-- The values of the parallel, triangular, tetrahedral, octahedral and
icosahedral examples, in increasing order of tile parameter. -/
noncomputable def values : ℕ → Qbar
  | 1 => 6
  | 2 => 2 ^ 3 * 3 ^ 2
  | 3 => 2 ^ 6 * 3 ^ 4
  | 4 => 2 ^ 12 * 3 ^ 8
  | 5 => 2 ^ 30 * 3 ^ 20
  | _ => 0

private theorem simple_value {e m u s : ℕ} {ω : Qbar} (hω : IsPrimitiveRoot ω 3)
    (L : PlatonicLayout e) (inc : L.HasIncidences m u s) (up : 0 < u) (usp : Even u)
    (sp : 0 < s) (ssp : 3 ∣ s) :
    holant (cspPalette (alternatingTile ω m)) L.code =
      2 ^ L.evenVariables.length * 3 ^ L.oddVariables.length := by
  rw [L.value inc, mixedMoment_u ω up, mixedMoment_s hω sp, ite_eq_left usp, ite_eq_left ssp]

private theorem layout_example {e m u s : ℕ} {ω : Qbar} (hω : IsPrimitiveRoot ω 3)
    (L : PlatonicLayout e) (inc : L.HasIncidences m u s) (plane : L.code.IsPlane)
    (up : 0 < u) (usp : Even u) (sp : 0 < s) (ssp : 3 ∣ s)
    (size : L.code.left.length = copies m)
    (weight : 2 ^ L.evenVariables.length * 3 ^ L.oddVariables.length = values m) :
    ∃ c, c.IsNetwork (cspPalette (alternatingTile ω m)) ∧
      c.left.length = copies m ∧ holant (cspPalette (alternatingTile ω m)) c = values m :=
  ⟨L.code, ⟨rfl, L.wellFormed ω inc, plane⟩, size, (simple_value hω L inc up usp sp ssp).trans weight⟩

/-- The five advertised plane networks with their exact values and copy counts. -/
theorem exists_planar_example {ω : Qbar} (hω : IsPrimitiveRoot ω 3) {m : ℕ} (lower : 1 ≤ m)
    (upper : m ≤ 5) : ∃ c, c.IsNetwork (cspPalette (alternatingTile ω m)) ∧
      c.left.length = copies m ∧ holant (cspPalette (alternatingTile ω m)) c = values m := by
  interval_cases m
  · exact layout_example hω parallelPaths parallelPaths_inc (parallelPaths_plane ω)
      (by decide) (by decide) (by decide) (by decide) rfl (by norm_num [values])
  · exact layout_example hω triangle triangle_inc (triangle_plane ω)
      (by decide) (by decide) (by decide) (by decide) rfl rfl
  · exact layout_example hω tetrahedron tetrahedron_inc (tetrahedron_plane ω)
      (by decide) (by decide) (by decide) (by decide) rfl rfl
  · exact layout_example hω octahedron octahedron_inc (octahedron_plane ω)
      (by decide) (by decide) (by decide) (by decide) rfl rfl
  · exact layout_example hω icosahedron icosahedron_inc (icosahedron_plane ω)
      (by decide) (by decide) (by decide) (by decide) rfl rfl

theorem hasNetwork_of_small {ω : Qbar} (hω : IsPrimitiveRoot ω 3) {m : ℕ}
    (lower : 1 ≤ m) (upper : m ≤ 5) : HasNetwork (alternatingTile ω m) (copies m) := by
  obtain ⟨c, network, size, value⟩ := exists_planar_example hω lower upper
  have positive : 1 ≤ copies m := by interval_cases m <;> decide
  have nonzero : values m ≠ 0 := by interval_cases m <;> norm_num [values]
  exact ⟨c, network, size.symm ▸ positive, size.le, value.symm ▸ nonzero⟩

/-- A nonzero closed network of the first tile has a multiple of six copies. -/
theorem six_dvd_copy_count {ω : Qbar} (hω : IsPrimitiveRoot ω 3) {c : Code}
    (h : TileIncidences ω 1 c) (nonzero : holant (cspPalette (alternatingTile ω 1)) c ≠ 0) :
    6 ∣ c.left.length := by
  have product : (∏ r : Fin c.right.length, mixedMoment ω (h.uCount r) (h.sCount r)) ≠ 0 :=
    h.value_eq_mixedMoments ▸ nonzero
  have degrees (r : Fin c.right.length) : 2 ∣ h.uCount r ∧ 3 ∣ h.sCount r := by
    have moment := Finset.prod_ne_zero_iff.mp product r (Finset.mem_univ r)
    rcases h.variableKind hω nonzero r with ⟨hu, hs⟩ | ⟨hu, hs⟩
    · refine ⟨even_iff_two_dvd.mp (by_contra fun odd => moment ?_), hs.symm ▸ dvd_zero 3⟩
      rw [hs, mixedMoment_u ω (by omega), ite_eq_right odd]
    · refine ⟨hu.symm ▸ dvd_zero 2, by_contra fun indivisible => moment ?_⟩
      rw [hu, mixedMoment_s hω (by omega), ite_eq_right indivisible]
  have even : 2 ∣ c.left.length := by
    simpa only [h.sum_uCount, one_mul] using
      Finset.dvd_sum (s := Finset.univ) (fun r _ => (degrees r).1)
  have three : 3 ∣ c.left.length := by
    simpa only [h.sum_sCount, one_mul] using
      Finset.dvd_sum (s := Finset.univ) (fun r _ => (degrees r).2)
  exact Nat.lcm_dvd even three

/-- The six-copy example is optimal for the first tile. -/
theorem first_tile_bound_iff {ω : Qbar} (hω : IsPrimitiveRoot ω 3) {b : ℕ} :
    HasNetwork (alternatingTile ω 1) b ↔ 6 ≤ b := by
  constructor
  · rintro ⟨c, ⟨closed, well, _⟩, positive, count, nonzero⟩
    exact (Nat.le_of_dvd positive (six_dvd_copy_count hω ⟨closed, well⟩ nonzero)).trans count
  · intro enough
    obtain ⟨c, network, positive, count, nonzero⟩ :=
      hasNetwork_of_small hω (m := 1) (by decide) (by decide)
    exact ⟨c, network, positive, count.trans enough, nonzero⟩

/-- A single copy of the sixth tile has a nonzero closed crossing network. -/
theorem tileSix_crossing {ω : Qbar} (hω : IsPrimitiveRoot ω 3) :
    ∃ c : Code, c.legs = [] ∧ c.WellFormed (cspPalette (tileSix ω)) ∧ c.left.length = 1 ∧
      ¬ c.IsPlane ∧ holant (cspPalette (tileSix ω)) c = 6 := by
  have valid := crossing.wellFormed ω crossing_inc
  have value : holant (cspPalette (alternatingTile ω 6)) crossing.code = 6 := by
    rw [simple_value hω crossing crossing_inc (by decide) (by decide) (by decide) (by decide)]
    norm_num [crossing]
  have nonplane : ¬ crossing.code.IsPlane := by
    intro plane
    exact (by norm_num : (6 : Qbar) ≠ 0) (value.symm.trans
      (alternatingTile_vanishes hω (m := 6) le_rfl ⟨rfl, valid, plane⟩ (by decide)))
  exact ⟨crossing.code, rfl, valid, rfl, nonplane, value⟩

end PlatonicExamples

end Undec.SingleConstraint
