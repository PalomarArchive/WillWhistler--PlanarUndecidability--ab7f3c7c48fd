module

public import Undec.Core.Holant.Core.SuperEvenFlow

/-!
# Prefix parity around an even cyclic row

On a row whose total selected-edge parity is zero, advancing one port
changes the prefix parity by the bit of the port just crossed. This is
the local coboundary calculation used when a face walk turns at a
vertex. It does not require planarity.
-/

@[expose] public section

namespace Undec.Core.Holant.Core

open Undec.Core.Holant.Statement

/-- The next cyclic port index of a nonempty row. -/
def rowNextIndex {e : ℕ} (row : Row e)
    (i : Fin row.ports.length) : Fin row.ports.length :=
  ⟨(i.val + 1) % row.ports.length,
    Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

@[simp] theorem rowNextIndex_edge {e : ℕ}
    (row : Row e) (i : Fin row.ports.length) :
    row.ports.get (rowNextIndex row i) = row.nextPort i :=
  rfl

/-- Sum of selected-edge bits before one port in the row's marked
linear order. -/
def rowPrefixParity {e : ℕ} (row : Row e)
    (bits : Fin e → ZMod 2)
    (i : Fin row.ports.length) : ZMod 2 :=
  ((row.ports.map bits).take i.val).sum

/-- The finite row equation and the linear port-list sum coincide. -/
theorem rowParitySum_eq_listSum {e : ℕ}
    (row : Row e) (bits : Fin e → ZMod 2) :
    rowParitySum row bits = (row.ports.map bits).sum := by
  unfold rowParitySum
  rw [← Fin.sum_ofFn]
  simp

/-- The local vertex-turn coboundary law. The wrap-around case uses
the zero total parity of the row. -/
theorem rowPrefixParity_next
    {e : ℕ} (row : Row e)
    (bits : Fin e → ZMod 2)
    (i : Fin row.ports.length)
    (heven : (row.ports.map bits).sum = 0) :
    rowPrefixParity row bits (rowNextIndex row i) =
      rowPrefixParity row bits i + bits (row.ports.get i) := by
  let values := row.ports.map bits
  have hlength : values.length = row.ports.length := by
    simp [values]
  let vi : Fin values.length :=
    ⟨i.val, by rw [hlength]; exact i.isLt⟩
  have hget : values.get vi = bits (row.ports.get i) := by
    simp [values, vi]
  rw [← hget]
  by_cases hnext : i.val + 1 < row.ports.length
  · have hmod : (i.val + 1) % row.ports.length = i.val + 1 :=
      Nat.mod_eq_of_lt hnext
    change (values.take ((i.val + 1) % row.ports.length)).sum =
      (values.take i.val).sum + values.get vi
    rw [hmod]
    exact List.sum_take_succ values i.val (by simp [hlength, i.isLt])
  · have hlast : i.val + 1 = row.ports.length := by
      omega
    have hmod : (i.val + 1) % row.ports.length = 0 := by
      rw [hlast, Nat.mod_self]
    change (values.take ((i.val + 1) % row.ports.length)).sum =
      (values.take i.val).sum + values.get vi
    rw [hmod]
    simp only [List.take_zero, List.sum_nil]
    have hsum := List.sum_take_succ values i.val
      (by simp [hlength, i.isLt])
    rw [hlast] at hsum
    have htake : values.take row.ports.length = values := by
      rw [← hlength]
      exact List.take_length
    rw [htake] at hsum
    exact heven.symm.trans hsum

/-- Use the even-flow row equation as the hypothesis for the cyclic
prefix law. -/
theorem rowPrefixParity_next_of_evenRow
    {e : ℕ} (row : Row e)
    (bits : Fin e → ZMod 2)
    (i : Fin row.ports.length)
    (heven : rowParitySum row bits = 0) :
    rowPrefixParity row bits (rowNextIndex row i) =
      rowPrefixParity row bits i + bits (row.ports.get i) :=
  rowPrefixParity_next row bits i
    ((rowParitySum_eq_listSum row bits).symm.trans heven)

end Undec.Core.Holant.Core
