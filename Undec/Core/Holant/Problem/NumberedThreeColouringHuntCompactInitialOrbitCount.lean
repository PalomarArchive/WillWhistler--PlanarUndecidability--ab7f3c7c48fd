module

public import Undec.Core.Holant.Problem.NumberedThreeColouringHuntCompactFaceBound

/-!
# Initial Hunt port cycles

Before intercell joins, the compact valid-port permutation has one
W/N/E/S cycle per printed half-matrix cell. This is the baseline
cycle count for the physical Euler face calculation.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open scoped Classical
open Undec.Core.Holant.Source.Permutation
open NumberedThreeColouringHalfMatrixSchedule
open NumberedThreeColouringHuntPortPacket
open Equiv Equiv.Perm

private abbrev ValidCell (graph : NumberedThreeColouringGraph) :=
  {cell : ℕ × ℕ // cell ∈ halfMatrixCells graph.vertexCount}

private noncomputable instance (graph : NumberedThreeColouringGraph) :
    Fintype (ValidCell graph) :=
  (List.finite_toSet (halfMatrixCells graph.vertexCount)).fintype

private theorem validCell_card
    (graph : NumberedThreeColouringGraph) :
    Fintype.card (ValidCell graph) =
      (halfMatrixCells graph.vertexCount).length := by
  let cells := halfMatrixCells graph.vertexCount
  let set : Set (ℕ × ℕ) := {cell | cell ∈ cells}
  have hfinite : set.Finite := by
    simpa only [set] using List.finite_toSet cells
  letI : Fintype set := hfinite.fintype
  have hset : set.toFinset = cells.toFinset := by
    ext cell
    simp [set, cells]
  calc
    Fintype.card (ValidCell graph) = set.toFinset.card := by
      exact (Set.toFinset_card set).symm
    _ = cells.toFinset.card := by rw [hset]
    _ = cells.length := List.toFinset_card_of_nodup
      (halfMatrixCells_nodup graph.vertexCount)

private theorem fin4_addRight_sameCycle
    (first second : Fin 4) :
    (Equiv.addRight (1 : Fin 4)).SameCycle first second := by
  fin_cases first <;> fin_cases second <;> decide

private theorem initialPort_pow_cell
    (graph : NumberedThreeColouringGraph)
    (count : ℕ) (port : HuntValidPort graph) :
    (((graphHuntValidInitialReturn graph) ^ count) port).val.1 =
      port.val.1 := by
  induction count with
  | zero => rfl
  | succ count ih =>
      rw [pow_succ', mul_apply,
        graphHuntValidInitialReturn_apply]
      exact ih

private theorem initialPort_pow_side
    (graph : NumberedThreeColouringGraph)
    (count : ℕ) (port : HuntValidPort graph) :
    (((graphHuntValidInitialReturn graph) ^ count) port).val.2 =
      ((Equiv.addRight (1 : Fin 4)) ^ count) port.val.2 := by
  induction count with
  | zero => rfl
  | succ count ih =>
      rw [pow_succ', mul_apply,
        graphHuntValidInitialReturn_apply,
        pow_succ', mul_apply]
      exact congrArg (fun side : Fin 4 => side + 1) ih

private theorem initialPort_sameCycle_iff_cell_eq
    (graph : NumberedThreeColouringGraph)
    (first second : HuntValidPort graph) :
    (graphHuntValidInitialReturn graph).SameCycle first second ↔
      first.val.1 = second.val.1 := by
  constructor
  · intro hcycle
    obtain ⟨count, hcount⟩ := hcycle.exists_nat_pow_eq
    calc
      first.val.1 =
          (((graphHuntValidInitialReturn graph) ^ count) first).val.1 :=
        (initialPort_pow_cell graph count first).symm
      _ = second.val.1 := congrArg (fun port : HuntValidPort graph =>
        port.val.1) hcount
  · intro hcell
    obtain ⟨count, hside⟩ :=
      (fin4_addRight_sameCycle first.val.2 second.val.2).exists_nat_pow_eq
    have hpow :
        ((graphHuntValidInitialReturn graph) ^ count) first = second := by
      apply Subtype.ext
      apply Prod.ext
      · exact (initialPort_pow_cell graph count first).trans hcell
      · exact (initialPort_pow_side graph count first).trans hside
    exact ⟨(count : ℤ), by
      simpa only [zpow_natCast] using hpow⟩

private noncomputable def initialPortOrbitEquivCells
    (graph : NumberedThreeColouringGraph) :
    OrbitQuotient (graphHuntValidInitialReturn graph) ≃
      ValidCell graph where
  toFun := Quotient.lift
    (fun port : HuntValidPort graph =>
      ⟨port.val.1, port.property⟩)
    (by
      intro first second hcycle
      apply Subtype.ext
      exact (initialPort_sameCycle_iff_cell_eq graph first second).mp hcycle)
  invFun cell :=
    ⟦(⟨(cell.val, (0 : Fin 4)), cell.property⟩ :
      HuntValidPort graph)⟧
  left_inv := by
    intro orbit
    refine Quotient.inductionOn orbit ?_
    intro port
    apply Quotient.sound
    exact (initialPort_sameCycle_iff_cell_eq graph _ _).mpr rfl
  right_inv := by
    intro cell
    apply Subtype.ext
    rfl

/-- Before joining cells, each valid cell contributes exactly one
compact four-port face cycle. -/
theorem graphHuntValidInitialReturn_orbitCount
    (graph : NumberedThreeColouringGraph) :
    orbitCount (graphHuntValidInitialReturn graph) =
      (halfMatrixCells graph.vertexCount).length := by
  rw [← card_orbitQuotient]
  rw [Nat.card_congr (initialPortOrbitEquivCells graph)]
  simpa only [Nat.card_eq_fintype_card] using validCell_card graph

end Undec.Core.Holant.Problem
