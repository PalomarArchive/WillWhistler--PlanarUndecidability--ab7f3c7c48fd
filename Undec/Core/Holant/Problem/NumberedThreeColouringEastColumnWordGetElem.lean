module

public import Undec.Core.Holant.Problem.NumberedThreeColouringPhysicalEastReturnWord

/-!
# Indexed positions in a complete east/west column word

For a nonempty column, the first half of `fullColumn` lists east
targets in increasing row order, and the second half lists west
targets in decreasing row order. These exact indices support a
comparison with the physical south-packet return permutation.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.NumberedThreeColouringEastActiveWord

theorem fullColumn_length
    (n row column : ℕ) :
    (fullColumn n row column).length = 2 * (n - row) := by
  simp [fullColumn, eastRun, westRun]
  omega

theorem fullColumn_getElem_east
    (n row column index : ℕ)
    (hindex : index < n - row) :
    (fullColumn n row column)[index]'(by
      rw [fullColumn_length]
      omega) = Target.east (row + index) column := by
  have hleft : index < (eastRun n row column).length := by
    simpa [eastRun] using hindex
  have hconcat : index < (eastRun n row column ++ westRun n row column).length := by
    simp [eastRun, westRun]
    omega
  change (eastRun n row column ++ westRun n row column)[index]'hconcat =
    Target.east (row + index) column
  rw [List.getElem_append_left hleft]
  simp [eastRun, List.getElem_range']

theorem fullColumn_getElem_west
    (n row column index : ℕ)
    (hindex : index < n - row) :
    (fullColumn n row column)[(n - row) + index]'(by
      rw [fullColumn_length]
      omega) = Target.west (n - 1 - index) column := by
  have hright : (eastRun n row column).length ≤ (n - row) + index := by
    simp [eastRun]
  have hconcat : (n - row) + index <
      (eastRun n row column ++ westRun n row column).length := by
    simp [eastRun, westRun]
    omega
  change (eastRun n row column ++ westRun n row column)[(n - row) + index]'hconcat =
    Target.west (n - 1 - index) column
  rw [List.getElem_append_right hright]
  simp [westRun, eastRun, List.getElem_reverse,
    List.getElem_range']
  omega

theorem fullColumn_formPerm_eastSucc
    (n start column row : ℕ)
    (hstart : start ≤ row)
    (hnext : row + 1 < n) :
    List.formPerm (fullColumn n start column)
      (Target.east row column) =
        Target.east (row + 1) column := by
  let index := row - start
  have hi : index < n - start := by omega
  have hisucc : index + 1 < n - start := by omega
  have hlt : index + 1 < (fullColumn n start column).length := by
    rw [fullColumn_length]
    omega
  have happly := List.formPerm_apply_lt_getElem
    (fullColumn n start column) (fullColumn_nodup ..)
    index hlt
  rw [fullColumn_getElem_east n start column index hi,
    fullColumn_getElem_east n start column (index + 1) hisucc] at happly
  have hrow : start + index = row := by omega
  have hnextrow : start + (index + 1) = row + 1 := by omega
  simpa only [hrow, hnextrow] using happly

theorem fullColumn_formPerm_eastBottom
    (n start column : ℕ)
    (hstart : start < n) :
    List.formPerm (fullColumn n start column)
      (Target.east (n - 1) column) =
        Target.west (n - 1) column := by
  let size := n - start
  let index := size - 1
  have hi : index < n - start := by omega
  have hlt : index + 1 < (fullColumn n start column).length := by
    rw [fullColumn_length]
    omega
  have happly := List.formPerm_apply_lt_getElem
    (fullColumn n start column) (fullColumn_nodup ..)
    index hlt
  rw [fullColumn_getElem_east n start column index hi] at happly
  have hvalue : (fullColumn n start column)[index + 1]'hlt =
      Target.west (n - 1) column := by
    have hsucc : index + 1 = n - start + 0 := by omega
    simpa only [hsucc, Nat.add_zero, Nat.sub_zero] using
      (fullColumn_getElem_west n start column 0 (by omega))
  rw [hvalue] at happly
  have hrow : start + index = n - 1 := by omega
  simpa only [hrow, Nat.sub_zero] using happly

theorem fullColumn_formPerm_westPred
    (n start column row : ℕ)
    (hstart : start < row)
    (hrow : row < n) :
    List.formPerm (fullColumn n start column)
      (Target.west row column) =
        Target.west (row - 1) column := by
  let index := n - 1 - row
  let size := n - start
  have hi : index < size := by omega
  have hisucc : index + 1 < size := by omega
  have hlt : size + index + 1 < (fullColumn n start column).length := by
    rw [fullColumn_length]
    omega
  have happly := List.formPerm_apply_lt_getElem
    (fullColumn n start column) (fullColumn_nodup ..)
    (size + index) hlt
  rw [fullColumn_getElem_west n start column index
    (by simpa [size] using hi)] at happly
  have hvalue : (fullColumn n start column)[size + index + 1]'hlt =
      Target.west (n - 1 - (index + 1)) column := by
    simpa only [show size + index + 1 =
      (n - start) + (index + 1) by omega] using
      (fullColumn_getElem_west n start column (index + 1)
        (by simpa [size] using hisucc))
  rw [hvalue] at happly
  have hbefore : n - 1 - index = row := by omega
  have hafter : n - 1 - (index + 1) = row - 1 := by omega
  simpa only [hbefore, hafter] using happly

theorem fullColumn_formPerm_westTop
    (n start column : ℕ)
    (hstart : start < n) :
    List.formPerm (fullColumn n start column)
      (Target.west start column) =
        Target.east start column := by
  let size := n - start
  let index := size - 1
  have hi : index < size := by omega
  have hlast : size + index < (fullColumn n start column).length := by
    rw [fullColumn_length]
    omega
  have hmod : (size + index + 1) % (fullColumn n start column).length = 0 := by
    have htotal : size + index + 1 =
        (fullColumn n start column).length := by
      rw [fullColumn_length]
      dsimp [size, index]
      omega
    rw [htotal]
    exact Nat.mod_self _
  have happly := List.formPerm_apply_getElem
    (fullColumn n start column) (fullColumn_nodup ..)
    (size + index) hlast
  rw [fullColumn_getElem_west n start column index
    (by simpa [size] using hi)] at happly
  have hvalue : (fullColumn n start column)[(size + index + 1) %
      (fullColumn n start column).length] =
        Target.east start column := by
    simpa only [hmod, Nat.add_zero] using
      (fullColumn_getElem_east n start column 0 (by omega))
  rw [hvalue] at happly
  have htop : n - 1 - index = start := by omega
  simpa only [htop, Nat.add_zero] using happly

theorem fullColumn_mem_rows
    (n start column : ℕ)
    (target : Target)
    (hmem : target ∈ fullColumn n start column) :
    ∃ row, start ≤ row ∧ row < n ∧
      (target = Target.east row column ∨
        target = Target.west row column) := by
  rcases List.mem_append.mp hmem with heast | hwest
  · obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp heast
    obtain ⟨offset, hoffset, heq⟩ := List.mem_range'.mp hrow
    exact ⟨row, by omega, by omega, Or.inl rfl⟩
  · have hforward : target ∈
        (List.range' start (n - start)).map (Target.west · column) := by
      simpa [westRun] using hwest
    obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hforward
    obtain ⟨offset, hoffset, heq⟩ := List.mem_range'.mp hrow
    exact ⟨row, by omega, by omega, Or.inr rfl⟩

end Undec.Core.Holant.Problem.NumberedThreeColouringEastActiveWord
