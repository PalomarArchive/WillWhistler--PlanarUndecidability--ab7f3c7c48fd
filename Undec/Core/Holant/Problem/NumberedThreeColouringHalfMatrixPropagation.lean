module

public import Undec.Core.Holant.Problem.NumberedThreeColouringHalfMatrixGlueSchedule

/-!
# Signal propagation through the triangular grid requests

The source-paid east requests connect consecutive boxes of one row;
south requests connect consecutive boxes of one column. Equality
across those requests forces one signal per complete row and column.
The diagonal turns and physical crossing boxes are separate.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.NumberedThreeColouringHalfMatrixPropagation

open NumberedThreeColouringHalfMatrixGlueSchedule

/-- Every horizontal box signal in row `i` equals the signal at its
first valid cell `(i,0)`. -/
theorem east_signal_constant
    {α : Type} (n : ℕ) (signal : ℕ × ℕ → α)
    (hjoin : ∀ i j,
      ((i, j), (i, j + 1)) ∈ eastJoins n →
        signal (i, j) = signal (i, j + 1))
    (i j : ℕ) (hji : j < i) (hin : i < n) :
    signal (i, j) = signal (i, 0) := by
  induction j with
  | zero => rfl
  | succ k ih =>
      have hki : k < i := by omega
      have hstep := hjoin i k
        ((eastJoins_mem_iff n i k).mpr ⟨hji, hin⟩)
      calc
        signal (i, k + 1) = signal (i, k) := hstep.symm
        _ = signal (i, 0) := ih hki

/-- Every vertical box signal in column `j` equals the signal at its
first valid cell `(j+1,j)`. -/
theorem south_signal_constant
    {α : Type} (n : ℕ) (signal : ℕ × ℕ → α)
    (hjoin : ∀ i j,
      ((i, j), (i + 1, j)) ∈ southJoins n →
        signal (i, j) = signal (i + 1, j))
    (j i : ℕ) (hji : j < i) (hin : i < n) :
    signal (i, j) = signal (j + 1, j) := by
  induction i with
  | zero => omega
  | succ k ih =>
      by_cases hbase : k = j
      · subst k
        rfl
      · have hjk : j < k := by omega
        have hkn : k < n := by omega
        have hstep := hjoin k j
          ((southJoins_mem_iff n k j).mpr ⟨hjk, hin⟩)
        calc
          signal (k + 1, j) = signal (k, j) := hstep.symm
          _ = signal (j + 1, j) := ih hjk hkn

/-- A canonical full-colour signal for each source vertex. Vertex
zero appears only as a column, while every positive vertex appears
as a row. -/
def sourceSignal {α : Type} (horizontal vertical : ℕ × ℕ → α)
    (vertex : ℕ) : α :=
  if vertex = 0 then vertical (1, 0) else horizontal (vertex, 0)

/-- Horizontal continuity identifies every row signal with its
source-vertex signal. -/
theorem horizontal_eq_sourceSignal
    {α : Type} (n : ℕ)
    (horizontal vertical : ℕ × ℕ → α)
    (hjoin : ∀ i j,
      ((i, j), (i, j + 1)) ∈ eastJoins n →
        horizontal (i, j) = horizontal (i, j + 1))
    (i j : ℕ) (hji : j < i) (hin : i < n) :
    horizontal (i, j) = sourceSignal horizontal vertical i := by
  rw [east_signal_constant n horizontal hjoin i j hji hin]
  have hi : i ≠ 0 := by omega
  simp [sourceSignal, hi]

/-- The diagonal turn identifies the column signal for an interior
vertex with that vertex's horizontal row signal. Together with south
and east continuity, each cell carries exactly the two source-vertex
signals indexed by its coordinates. -/
theorem vertical_eq_sourceSignal
    {α : Type} (n : ℕ)
    (horizontal vertical : ℕ × ℕ → α)
    (heast : ∀ i j,
      ((i, j), (i, j + 1)) ∈ eastJoins n →
        horizontal (i, j) = horizontal (i, j + 1))
    (hsouth : ∀ i j,
      ((i, j), (i + 1, j)) ∈ southJoins n →
        vertical (i, j) = vertical (i + 1, j))
    (hturn : ∀ i j,
      ((i + 1, i), (i, j)) ∈ diagonalTurns n →
        vertical (i + 1, i) = horizontal (i, j))
    (i j : ℕ) (hji : j < i) (hin : i < n) :
    vertical (i, j) = sourceSignal horizontal vertical j := by
  have hcolumn := south_signal_constant n vertical hsouth j i hji hin
  by_cases hzero : j = 0
  · subst j
    simpa [sourceSignal] using hcolumn
  · have hjpos : 0 < j := by omega
    have hpred : j - 1 + 1 = j := by omega
    have hturnMem : ((j + 1, j), (j, j - 1)) ∈
        diagonalTurns n :=
      (diagonalTurns_mem_iff n j (j - 1)).mpr
        ⟨hpred, by omega⟩
    have hrow : horizontal (j, j - 1) =
        horizontal (j, 0) :=
      east_signal_constant n horizontal heast j (j - 1)
        (by omega) (by omega)
    calc
      vertical (i, j) = vertical (j + 1, j) := hcolumn
      _ = horizontal (j, j - 1) := hturn j (j - 1) hturnMem
      _ = horizontal (j, 0) := hrow
      _ = sourceSignal horizontal vertical j := by
        simp [sourceSignal, hzero]

/-- The two signals of every valid crossing box are exactly the
source-vertex signals selected by its row and column. -/
theorem cell_signals_eq_sourceSignals
    {α : Type} (n : ℕ)
    (horizontal vertical : ℕ × ℕ → α)
    (heast : ∀ i j,
      ((i, j), (i, j + 1)) ∈ eastJoins n →
        horizontal (i, j) = horizontal (i, j + 1))
    (hsouth : ∀ i j,
      ((i, j), (i + 1, j)) ∈ southJoins n →
        vertical (i, j) = vertical (i + 1, j))
    (hturn : ∀ i j,
      ((i + 1, i), (i, j)) ∈ diagonalTurns n →
        vertical (i + 1, i) = horizontal (i, j))
    (i j : ℕ) (hji : j < i) (hin : i < n) :
    (horizontal (i, j), vertical (i, j)) =
      (sourceSignal horizontal vertical i,
        sourceSignal horizontal vertical j) := by
  exact Prod.ext
    (horizontal_eq_sourceSignal n horizontal vertical heast i j hji hin)
    (vertical_eq_sourceSignal n horizontal vertical heast hsouth hturn
      i j hji hin)

/-- Every source assignment supplies a coherent pair of horizontal
and vertical signals on all cells. -/
def horizontalFromSource {α : Type} (source : ℕ → α)
    (cell : ℕ × ℕ) : α := source cell.1

def verticalFromSource {α : Type} (source : ℕ → α)
    (cell : ℕ × ℕ) : α := source cell.2

theorem horizontalFromSource_east
    {α : Type} (source : ℕ → α)
    (i j : ℕ) :
    horizontalFromSource source (i, j) =
      horizontalFromSource source (i, j + 1) := rfl

theorem verticalFromSource_south
    {α : Type} (source : ℕ → α)
    (i j : ℕ) :
    verticalFromSource source (i, j) =
      verticalFromSource source (i + 1, j) := rfl

theorem fromSource_diagonalTurn
    {α : Type} (source : ℕ → α)
    (i j : ℕ) :
    verticalFromSource source (i + 1, i) =
      horizontalFromSource source (i, j) := rfl

@[simp] theorem sourceSignal_fromSource
    {α : Type} (source : ℕ → α) (vertex : ℕ) :
    sourceSignal (horizontalFromSource source)
      (verticalFromSource source) vertex = source vertex := by
  by_cases hzero : vertex = 0 <;>
    simp [sourceSignal, horizontalFromSource,
      verticalFromSource, hzero]

end Undec.Core.Holant.Problem.NumberedThreeColouringHalfMatrixPropagation
