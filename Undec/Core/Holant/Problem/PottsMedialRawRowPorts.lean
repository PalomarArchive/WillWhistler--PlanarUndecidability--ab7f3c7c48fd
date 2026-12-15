module

public import Undec.Core.Holant.Problem.PottsMedialCableBipartiteEuler
public import Undec.Core.Holant.Problem.PottsMedialTurnColouring
public import Undec.Core.Holant.Bridge.ChallengeVertex
public import Mathlib.Tactic

/-!
# Numeric row-port transport for the medial code

Rows printed from a port-to-edge equivalence have the same cyclic
rotation as the source `Fin k` port order. This module connects the
physical site and turn systems to the official raw-code row order.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.PottsMedial

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Bridge
open Undec.Core.Holant.Source

variable {m k n : ℕ}

/-- Printed row and port indices are exactly `Fin m × Fin k`. -/
noncomputable def printedRowPortEquiv
    (label : ℕ) (ports : Fin m × Fin k ≃ Fin n) :
    Fin m × Fin k ≃ RowPort (rowsFromEquiv label ports) where
  toFun slot :=
    let row : Fin (rowsFromEquiv label ports).length :=
      Fin.cast (rowsFromEquiv_length label ports).symm slot.1
    ⟨row,
      Fin.cast (rowsFromEquiv_ports_length label ports _
        (List.get_mem _ row)).symm slot.2⟩
  invFun slot :=
    ⟨Fin.cast (rowsFromEquiv_length label ports) slot.1,
      Fin.cast (rowsFromEquiv_ports_length label ports _
        (List.get_mem _ slot.1)) slot.2⟩
  left_inv := by
    rintro ⟨row, port⟩
    apply Prod.ext
    · apply Fin.ext
      rfl
    · apply Fin.ext
      rfl
  right_inv := by
    rintro ⟨row, port⟩
    rfl

/-- A printed port has exactly the numeric edge specified by its
port-to-edge equivalence. -/
theorem printedRowPortEquiv_edgeAt
    (label : ℕ) (ports : Fin m × Fin k ≃ Fin n)
    (slot : Fin m × Fin k) :
    edgeAt (rowsFromEquiv label ports)
      (printedRowPortEquiv label ports slot) =
        ports slot := by
  rcases slot with ⟨row, port⟩
  simp [printedRowPortEquiv, edgeAt, rowsFromEquiv]
  constructor <;> apply Fin.ext <;> rfl

/-- The official row-port rotation advances the local `Fin k`
coordinate and fixes the row index. -/
theorem printedRowPortEquiv_rotation
    (label : ℕ) (ports : Fin m × Fin k ≃ Fin n)
    (slot : Fin m × Fin k) :
    rotateRowPorts (rowsFromEquiv label ports)
      (printedRowPortEquiv label ports slot) =
    printedRowPortEquiv label ports
      (slot.1, finRotate k slot.2) := by
  rcases slot with ⟨row, port⟩
  dsimp [printedRowPortEquiv, rotateRowPorts,
    Equiv.sigmaCongrRight]
  simp only [Equiv.sigmaCongrRight_apply]
  apply Sigma.ext
  · rfl
  ·
    apply heq_of_eq
    apply Fin.ext
    simp [finRotate_apply, Fin.cast, Fin.val_add]
    simp [rowsFromEquiv]

end Undec.Core.Holant.Problem.PottsMedial
