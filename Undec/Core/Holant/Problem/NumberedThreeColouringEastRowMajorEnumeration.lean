module

public import Undec.Core.Holant.Problem.NumberedThreeColouringEastFreshColumnTransport

/-!
# Explicit row-major enumeration of physical east requests

The source-paid east packet has one segment for each grid row. Row
`r` contains exactly the consecutive gaps `0, …, r-2`. This
enumeration will identify the active-word state at each packet index.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.NumberedThreeColouringHalfMatrixGlueSchedule

open NumberedThreeColouringHalfMatrixSchedule

theorem range_filter_lt (n bound : ℕ) :
    (List.range n).filter (fun index => decide (index < bound)) =
      List.range (min n bound) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.range_succ, List.filter_append, ih]
      by_cases h : n < bound
      · have hmin : min (n + 1) bound = n + 1 := by omega
        have hminPrev : min n bound = n := by omega
        simp [h, hminPrev, List.range_succ]
      · have hmin : min (n + 1) bound = bound := by omega
        have hminPrev : min n bound = bound := by omega
        simp [h, hmin, hminPrev]

theorem eastJoins_rowMajorEnumeration (n : ℕ) :
    eastJoins n =
      (List.range n).flatMap fun row =>
        (List.range (row - 1)).map fun column =>
          ((row, column), (row, column + 1)) := by
  unfold eastJoins halfMatrixCells
  simp only [List.filter_filter, List.filter_flatMap,
    List.filter_map, List.map_flatMap, List.map_map]
  apply List.flatMap_congr
  intro row hrow
  have hrowLt : row < n := List.mem_range.mp hrow
  have hpred : ∀ column : ℕ,
      (decide (column + 1 < row) && decide (column < row)) =
        decide (column + 1 < row) := by
    intro column
    by_cases h : column + 1 < row
    · have hcol : column < row := by omega
      simp [h, hcol]
    · simp [h]
  simp only [Function.comp_def, east]
  simp only [hpred]
  have hfilter : (List.range n).filter
      (fun column => decide (column + 1 < row)) =
        List.range (row - 1) := by
    have heq : (fun column : ℕ => decide (column + 1 < row)) =
        (fun column : ℕ => decide (column < row - 1)) := by
      funext column
      by_cases h : column + 1 < row
      · have h' : column < row - 1 := by omega
        simp [h, h']
      · have h' : ¬column < row - 1 := by omega
        simp [h, h']
    rw [heq, range_filter_lt]
    congr 1
    omega
  rw [hfilter]

def eastRow (row : ℕ) : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (List.range (row - 1)).map fun column =>
    ((row, column), (row, column + 1))

def eastPrefixRows (row : ℕ) : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (List.range row).flatMap eastRow

theorem range_split_at (n row : ℕ) (hrow : row < n) :
    List.range n = List.range row ++ [row] ++
      List.range' (row + 1) (n - row - 1) := by
  have hsum : n = (row + 1) + (n - row - 1) := by omega
  calc
    List.range n = List.range ((row + 1) + (n - row - 1)) := by
      rw [← hsum]
    _ = List.range (row + 1) ++
        (List.range (n - row - 1)).map (fun x => row + 1 + x) :=
      List.range_add
    _ = List.range row ++ [row] ++
        List.range' (row + 1) (n - row - 1) := by
      rw [List.range_succ, List.range'_eq_map_range]

theorem eastJoins_split_at_row
    (n row : ℕ) (hrow : row < n) :
    eastJoins n = eastPrefixRows row ++ eastRow row ++
      (List.range' (row + 1) (n - row - 1)).flatMap eastRow := by
  rw [eastJoins_rowMajorEnumeration, range_split_at n row hrow]
  simp only [List.flatMap_append, List.flatMap_singleton,
    eastPrefixRows, eastRow, List.append_assoc]
  rfl

theorem eastRow_length (row : ℕ) :
    (eastRow row).length = row - 1 := by
  simp [eastRow]

theorem eastRow_getElem
    (row column : ℕ) (hcolumn : column < row - 1) :
    (eastRow row)[column]'(by rw [eastRow_length]; exact hcolumn) =
      ((row, column), (row, column + 1)) := by
  simp [eastRow, List.getElem_map, List.getElem_range]

theorem eastJoins_nodup (n : ℕ) :
    (eastJoins n).Nodup := by
  unfold eastJoins
  apply List.Nodup.map
  · intro first second heq
    exact congrArg Prod.fst heq
  · exact (halfMatrixCells_nodup n).filter _

theorem eastJoins_getElem_at_row
    (n row column : ℕ)
    (hrow : row < n) (hcolumn : column < row - 1) :
    let index := (eastPrefixRows row).length + column
    (eastJoins n)[index]'(by
      rw [eastJoins_split_at_row n row hrow]
      simp only [List.length_append, eastRow_length]
      omega) = ((row, column), (row, column + 1)) := by
  let priorRows := eastPrefixRows row
  let rowSegment := eastRow row
  let laterRows := (List.range' (row + 1) (n - row - 1)).flatMap eastRow
  have hfirst : (eastPrefixRows row).length ≤
      (eastPrefixRows row).length + column := by omega
  have hbound : (eastPrefixRows row).length + column <
      (priorRows ++ rowSegment ++ laterRows).length := by
    simp only [priorRows, rowSegment, List.length_append, eastRow_length]
    omega
  have htarget : (priorRows ++ rowSegment ++ laterRows)[(eastPrefixRows row).length + column]'hbound =
        ((row, column), (row, column + 1)) := by
    simp only [List.append_assoc] at hbound ⊢
    rw [List.getElem_append_right hfirst]
    rw [List.getElem_append_left (by
      simp only [Nat.add_sub_cancel_left, rowSegment, eastRow_length]
      exact hcolumn)]
    simpa only [Nat.add_sub_cancel_left] using
      eastRow_getElem row column hcolumn
  simpa only [priorRows, rowSegment, laterRows,
    eastJoins_split_at_row n row hrow] using htarget

theorem eastJoins_index_at_row
    (n row column : ℕ)
    (hrow : row < n) (hcolumn : column < row - 1)
    (i : Fin (eastJoins n).length)
    (hpair : (eastJoins n)[i.val] =
      ((row, column), (row, column + 1))) :
    i.val = (eastPrefixRows row).length + column := by
  have hbound : (eastPrefixRows row).length + column <
      (eastJoins n).length := by
    rw [eastJoins_split_at_row n row hrow]
    simp only [List.length_append, eastRow_length]
    omega
  have htarget := eastJoins_getElem_at_row n row column hrow hcolumn
  exact (List.Nodup.getElem_inj_iff
    (hi := i.isLt) (hj := hbound) (eastJoins_nodup n)).mp
      (hpair.trans htarget.symm)

theorem eastJoins_next_sameRow
    (n row column : ℕ)
    (hrow : row < n) (hgap : column + 2 < row)
    (i : Fin (eastJoins n).length)
    (hpair : (eastJoins n)[i.val] =
      ((row, column), (row, column + 1)))
    (hnext : i.val + 1 < (eastJoins n).length) :
    (eastJoins n)[i.val + 1] =
      ((row, column + 1), (row, column + 2)) := by
  have hcurrent := eastJoins_index_at_row n row column
    hrow (by omega) i hpair
  have hnextCol : column + 1 < row - 1 := by omega
  have htarget := eastJoins_getElem_at_row n row
    (column + 1) hrow hnextCol
  have hindex : i.val + 1 =
      (eastPrefixRows row).length + (column + 1) := by omega
  simpa only [hindex] using htarget

theorem eastPrefixRows_succ_length (row : ℕ) :
    (eastPrefixRows (row + 1)).length =
      (eastPrefixRows row).length + (row - 1) := by
  simp only [eastPrefixRows, List.range_succ,
    List.flatMap_append, List.flatMap_singleton,
    List.length_append, eastRow_length]

theorem eastJoins_next_row
    (n row column : ℕ)
    (hrow : row + 1 < n) (hlast : column + 2 = row)
    (i : Fin (eastJoins n).length)
    (hpair : (eastJoins n)[i.val] =
      ((row, column), (row, column + 1)))
    (hnext : i.val + 1 < (eastJoins n).length) :
    (eastJoins n)[i.val + 1] =
      ((row + 1, 0), (row + 1, 1)) := by
  have hcurrent := eastJoins_index_at_row n row column
    (by omega) (by omega) i hpair
  have hnextCol : 0 < (row + 1) - 1 := by omega
  have htarget := eastJoins_getElem_at_row n (row + 1)
    0 hrow hnextCol
  have hlength := eastPrefixRows_succ_length row
  have hindex : i.val + 1 =
      (eastPrefixRows (row + 1)).length + 0 := by omega
  simpa only [hindex, Nat.add_zero] using htarget

theorem eastPrefixRows_two : eastPrefixRows 2 = [] := by
  simp [eastPrefixRows, eastRow, List.range_succ]

theorem eastJoins_first
    (n : ℕ) (hsize : 3 ≤ n) :
    (eastJoins n)[0]'(by
      rw [eastJoins_split_at_row n 2 (by omega)]
      simp [eastRow_length]) =
        ((2, 0), (2, 1)) := by
  simpa only [eastPrefixRows_two, List.length_nil,
    Nat.zero_add] using
      eastJoins_getElem_at_row n 2 0 (by omega) (by decide)

theorem eastJoins_next_row_available
    (n row column : ℕ)
    (hrow : row < n) (hlast : column + 2 = row)
    (i : Fin (eastJoins n).length)
    (hpair : (eastJoins n)[i.val] =
      ((row, column), (row, column + 1)))
    (hnext : i.val + 1 < (eastJoins n).length) :
    row + 1 < n := by
  by_contra hbad
  have hlastRow : row + 1 = n := by omega
  have hcurrent := eastJoins_index_at_row n row column
    hrow (by omega) i hpair
  have hlength : (eastJoins n).length =
      (eastPrefixRows row).length + (row - 1) := by
    rw [eastJoins_split_at_row n row hrow]
    have hsuffix : n - row - 1 = 0 := by omega
    simp [hsuffix, eastRow_length]
  omega

end Undec.Core.Holant.Problem.NumberedThreeColouringHalfMatrixGlueSchedule
