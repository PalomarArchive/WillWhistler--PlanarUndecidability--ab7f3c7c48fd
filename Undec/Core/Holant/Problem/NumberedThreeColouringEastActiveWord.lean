module

public import Mathlib.Tactic

/-!
# Active east-target words for the lower-triangular grid

After the south joins, each column has an exterior cyclic order of
unconsumed east and west signal targets. The row-major east packet
updates these words by removing one east and one west target. The
formula below exposes the adjacent target pair at every repeated
column gap. It is a purely finite-list statement; the separate
boundary embedding proves how such words act on the actual map.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.NumberedThreeColouringEastActiveWord

inductive Target where
  | east (row column : ℕ)
  | west (row column : ℕ)
deriving DecidableEq, Repr

def eastRun (n row column : ℕ) : List Target :=
  (List.range' row (n - row)).map (Target.east · column)

def westRun (n row column : ℕ) : List Target :=
  ((List.range' row (n - row)).map (Target.west · column)).reverse

def fullColumn (n row column : ℕ) : List Target :=
  eastRun n row column ++ westRun n row column

/-- At a request in column zero, there is no west target in that
column. In positive columns the current row's west target has already
been consumed by the preceding east request of the row. -/
def partialColumn (n row column : ℕ) : List Target :=
  if column = 0 then eastRun n row 0
  else eastRun n row column ++ westRun n (row + 1) column

/-- Complete column words from `low + count - 1` down to `low`. -/
def descendingColumns (n row low : ℕ) : ℕ → List Target
  | 0 => []
  | count + 1 =>
      fullColumn n row (low + count) ++
        descendingColumns n row low count

def lowerTail (n row column : ℕ) : List Target :=
  if column = 0 then []
  else descendingColumns n (row + 1) 1 (column - 1) ++
    eastRun n (row + 1) 0

def higherTail (n row column : ℕ) : List Target :=
  descendingColumns n row (column + 1) (row - column - 2)

/-- The active exterior word just before the east request `(row,
column) → (row,column+1)`, rotated to start at its east target. -/
def activeWord (n row column : ℕ) : List Target :=
  partialColumn n row column ++ lowerTail n row column ++
    higherTail n row column

theorem eastRun_cons
    (n row column : ℕ) (hrow : row < n) :
    eastRun n row column =
      Target.east row column :: eastRun n (row + 1) column := by
  have hcount : n - row = (n - (row + 1)) + 1 := by omega
  simp [eastRun, hcount, List.range'_succ]

theorem westRun_snoc
    (n row column : ℕ) (hrow : row < n) :
    westRun n row column =
      westRun n (row + 1) column ++ [Target.west row column] := by
  have hcount : n - row = (n - (row + 1)) + 1 := by omega
  simp [westRun, hcount, List.range'_succ]

theorem fullColumn_snoc
    (n row column : ℕ) (hrow : row < n) :
    fullColumn n row column =
      (eastRun n row column ++ westRun n (row + 1) column) ++
        [Target.west row column] := by
  rw [fullColumn, westRun_snoc n row column hrow]
  simp only [List.append_assoc]

theorem partialColumn_cons_positive
    (n row column : ℕ) (hrow : row < n) (hcolumn : 0 < column) :
    partialColumn n row column =
      Target.east row column :: fullColumn n (row + 1) column := by
  simp [partialColumn, Nat.ne_of_gt hcolumn, fullColumn,
    eastRun_cons n row column hrow]

theorem partialColumn_cons_zero
    (n row : ℕ) (hrow : row < n) :
    partialColumn n row 0 =
      Target.east row 0 :: eastRun n (row + 1) 0 := by
  simp [partialColumn, eastRun_cons n row 0 hrow]

def sourceRemainder (n row column : ℕ) : List Target :=
  if column = 0 then eastRun n (row + 1) 0
  else fullColumn n (row + 1) column

theorem partialColumn_cons
    (n row column : ℕ) (hrow : row < n) :
    partialColumn n row column =
      Target.east row column :: sourceRemainder n row column := by
  by_cases hcolumn : column = 0
  · subst column
    exact partialColumn_cons_zero n row hrow
  · have hpositive : 0 < column := Nat.pos_of_ne_zero hcolumn
    simpa [sourceRemainder, hcolumn] using
      partialColumn_cons_positive n row column hrow hpositive

theorem descendingColumns_snoc
    (n row low count : ℕ) :
    descendingColumns n row low (count + 1) =
      descendingColumns n row (low + 1) count ++
        fullColumn n row low := by
  induction count with
  | zero => simp [descendingColumns]
  | succ count ih =>
      change fullColumn n row (low + (count + 1)) ++
          descendingColumns n row low (count + 1) =
        (fullColumn n row ((low + 1) + count) ++
          descendingColumns n row (low + 1) count) ++
            fullColumn n row low
      rw [ih]
      have hindex : low + (count + 1) = (low + 1) + count := by omega
      rw [hindex]
      simp only [List.append_assoc]

theorem higherTail_snoc
    (n row column : ℕ)
    (hgap : column + 2 < row) :
    higherTail n row column =
      higherTail n row (column + 1) ++
        fullColumn n row (column + 1) := by
  have hcount : row - column - 2 =
      (row - (column + 1) - 2) + 1 := by omega
  simp only [higherTail, hcount, descendingColumns_snoc]

theorem lowerTail_succ
    (n row column : ℕ) :
    lowerTail n row (column + 1) =
      sourceRemainder n row column ++ lowerTail n row column := by
  cases column with
  | zero =>
      simp [lowerTail, sourceRemainder, descendingColumns]
  | succ column =>
      simp [lowerTail, sourceRemainder, descendingColumns,
        List.append_assoc, Nat.add_comm]

/-- The active word before a repeated-gap east request is cyclically
of the form `E :: middle ++ partialNext ++ [W]`. Thus `W` immediately
precedes `E` among the active targets. After deleting these two
targets, rotating to the next source gives the next active word. -/
theorem activeWord_sameGap_splice
    (n row column : ℕ)
    (hrow : row < n) (hgap : column + 2 < row) :
    let middle := sourceRemainder n row column ++
      lowerTail n row column ++ higherTail n row (column + 1)
    activeWord n row column =
      [Target.east row column] ++ middle ++
        partialColumn n row (column + 1) ++
          [Target.west row (column + 1)] ∧
    activeWord n row (column + 1) =
      partialColumn n row (column + 1) ++ middle := by
  have hpartial := partialColumn_cons n row column hrow
  have hhigher := higherTail_snoc n row column hgap
  have hfull := fullColumn_snoc n row (column + 1) hrow
  have hpositive : column + 1 ≠ 0 := by omega
  have hnext : fullColumn n row (column + 1) =
      partialColumn n row (column + 1) ++
        [Target.west row (column + 1)] := by
    simpa [partialColumn, hpositive] using hfull
  have hlower := lowerTail_succ n row column
  constructor
  · simp only [activeWord, hpartial, hhigher, hnext,
      List.cons_append, List.append_assoc]
    simp
  · simp only [activeWord, hlower, List.append_assoc]

/-- At the last gap of a row the target lies on the new column, whose
active word has no east target from the current row. -/
def newColumnWord (n row : ℕ) : List Target :=
  eastRun n (row + 1) (row - 1) ++ westRun n row (row - 1)

theorem newColumnWord_snoc
    (n row : ℕ) (hrow : row < n) :
    newColumnWord n row =
      fullColumn n (row + 1) (row - 1) ++
        [Target.west row (row - 1)] := by
  simp [newColumnWord, fullColumn, westRun_snoc n row (row - 1) hrow,
    List.append_assoc]

theorem sourceRemainder_lowerTail
    (n row column : ℕ) :
    sourceRemainder n row column ++ lowerTail n row column =
      descendingColumns n (row + 1) 1 column ++
        eastRun n (row + 1) 0 := by
  cases column with
  | zero => simp [sourceRemainder, lowerTail, descendingColumns]
  | succ column =>
      simp [sourceRemainder, lowerTail, descendingColumns,
        List.append_assoc, Nat.add_comm]

/-- The final east join of a row sees two cyclic words. The first is
the existing active face, rotated to its east target. The second is
the fresh column, rotated so its west target is last. Removing those
two targets and merging yields the next row's word, up to rotation. -/
theorem activeWord_lastGap_merge
    (n row column : ℕ)
    (hrow : row < n) (hlast : column + 2 = row) :
    activeWord n row column =
      [Target.east row column] ++
        descendingColumns n (row + 1) 1 column ++
          eastRun n (row + 1) 0 ∧
    newColumnWord n row =
      fullColumn n (row + 1) (column + 1) ++
        [Target.west row (column + 1)] ∧
    activeWord n (row + 1) 0 =
      eastRun n (row + 1) 0 ++
        fullColumn n (row + 1) (column + 1) ++
          descendingColumns n (row + 1) 1 column := by
  have hhigher : higherTail n row column = [] := by
    simp [higherTail, show row - column - 2 = 0 by omega,
      descendingColumns]
  have hsource := sourceRemainder_lowerTail n row column
  have hcolumn : row - 1 = column + 1 := by omega
  constructor
  · simp [activeWord, partialColumn_cons n row column hrow,
      hhigher, hsource]
  constructor
  · simpa [hcolumn] using newColumnWord_snoc n row hrow
  · simp only [activeWord, partialColumn, lowerTail, higherTail]
    rw [show row + 1 - 0 - 2 = column + 1 by omega]
    simp [descendingColumns, List.append_assoc,
      Nat.add_comm]

end Undec.Core.Holant.Problem.NumberedThreeColouringEastActiveWord
