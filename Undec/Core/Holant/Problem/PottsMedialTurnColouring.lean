module

public import Undec.Core.Holant.Problem.PottsMedialRawCode
public import Undec.Core.Holant.Core.UnitIncidenceColouring

/-!
# Colouring the right equality-turn rows

A row family printed from a port-to-edge equivalence has one occurrence
of every edge and one colour per row. This module identifies the
physical edge colour at a printed port with that row colour. The
medial value proof uses it to eliminate binary equality turns.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.PottsMedial

open Undec.Core.Holant
open Undec.Core.Holant.Statement

variable {m k n : ℕ}

/-- The row list printed from a fixed-arity port equivalence has its
declared row count. -/
@[simp] theorem rowsFromEquiv_length
    (label : ℕ) (ports : Fin m × Fin k ≃ Fin n) :
    (rowsFromEquiv label ports).length = m := by
  simp [rowsFromEquiv]

/-- The index of one printed row in the actual row list. -/
def rowsFromEquivIndex
    (label : ℕ) (ports : Fin m × Fin k ≃ Fin n)
    (row : Fin m) :
    Fin (rowsFromEquiv label ports).length :=
  ⟨row.val, by simp [rowsFromEquiv]⟩

@[simp] theorem rowsFromEquiv_get
    (label : ℕ) (ports : Fin m × Fin k ≃ Fin n)
    (row : Fin m) :
    (rowsFromEquiv label ports).get
      (rowsFromEquivIndex label ports row) =
      { label := label
        ports := (List.finRange k).map
          (fun port => ports (row, port)) } := by
  simp [rowsFromEquivIndex, rowsFromEquiv]

/-- Every printed row has the declared nonempty arity when `k>0`. -/
theorem rowsFromEquiv_nonempty
    (label : ℕ) (ports : Fin m × Fin k ≃ Fin n)
    (hk : 0 < k) :
    ∀ row : Fin (rowsFromEquiv label ports).length,
      0 < ((rowsFromEquiv label ports).get row).ports.length := by
  intro row
  have hmem := List.get_mem (rowsFromEquiv label ports) row
  rw [rowsFromEquiv_ports_length label ports _ hmem]
  exact hk

/-- A colour on printed rows gives the same colour to every numeric
edge in each row, at the exact row and port indices used to print it. -/
theorem edgeColourOfRowsFromEquiv_at_port
    {α : Type*}
    (label : ℕ) (ports : Fin m × Fin k ≃ Fin n)
    (colours : Fin (rowsFromEquiv label ports).length → α)
    (row : Fin m) (port : Fin k) :
    edgeColourOfVertices (rowsFromEquiv label ports)
        (rowsFromEquiv_count_one label ports) colours
        (ports (row, port)) =
      colours (rowsFromEquivIndex label ports row) := by
  let index := rowsFromEquivIndex label ports row
  have hlen :
      ((rowsFromEquiv label ports).get index).ports.length = k := by
    rw [rowsFromEquiv_get]
    simp
  let position :
      Fin ((rowsFromEquiv label ports).get index).ports.length :=
    ⟨port.val, by rw [hlen]; exact port.isLt⟩
  have hport :
      ((rowsFromEquiv label ports).get index).ports.get position =
        ports (row, port) := by
    simp [index, position, rowsFromEquivIndex,
      rowsFromEquiv]
  rw [← hport]
  exact edgeColourOfVertices_at_port
    (rowsFromEquiv label ports)
    (rowsFromEquiv_count_one label ports)
    colours index position

end Undec.Core.Holant.Problem.PottsMedial
