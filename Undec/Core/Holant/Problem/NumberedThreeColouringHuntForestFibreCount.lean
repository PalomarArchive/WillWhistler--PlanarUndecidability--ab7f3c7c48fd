module

public import Undec.Core.Holant.Problem.NumberedThreeColouringHuntFullColourLaw
public import Undec.Core.Holant.Problem.PlanarThreeColouringHuntCellLocalFibre

/-!
# Fixed-boundary fibres of the independent Hunt forest

The forest split makes the per-cell factor two literal. This module
counts its fibres over an arbitrary ordered assignment of four colours
to each physical cell. The global joins can then be imposed solely as
predicates on these boundary assignments.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open NumberedThreeColouringHuntCellTablesProgram
open scoped Classical

/-- One W/N/E/S boundary for every cell in the ordered physical forest. -/
def HuntCellBoundaryAssignment
    (requests : List ((ℕ × ℕ) × Bool)) :=
  (index : Fin requests.length) → Fin 4 → Fin 3

noncomputable instance huntCellBoundaryAssignmentFintype
    (requests : List ((ℕ × ℕ) × Bool)) :
    Fintype (HuntCellBoundaryAssignment requests) := by
  classical
  unfold HuntCellBoundaryAssignment
  infer_instance

/-- The physical forest's observable boundary assignment. -/
def ProperCellTables.huntBoundaries
    (requests : List ((ℕ × ℕ) × Bool))
    (family : ProperCellTables (huntCellBlockCodes requests)) :
    HuntCellBoundaryAssignment requests :=
  fun index => family.huntBoundary requests index

/-- A fibre of all independently proper cell colourings over a fixed
list of literal W/N/E/S port tables. -/
def HuntForestBoundaryFibre
    (requests : List ((ℕ × ℕ) × Bool))
    (boundary : HuntCellBoundaryAssignment requests) :=
  {family : ProperCellTables (huntCellBlockCodes requests) //
    family.huntBoundaries requests = boundary}

/-- The local crossing relation, including the optional marked edge,
holds at every numbered cell. -/
def HuntAllCellsAccepted
    (requests : List ((ℕ × ℕ) × Bool))
    (boundary : HuntCellBoundaryAssignment requests) : Prop :=
  ∀ index, crossingBoundaryAccepted requests[index.val].2
    (boundary index)

/-- The 64/66-dart local 2/0 theorem, expressed on the exact code and
port used in the nested physical forest product. -/
theorem huntCellColouringBoundary_card
    (marked : Bool) (boundary : Fin 4 → Fin 3) :
    Nat.card {colour : CellColouring (huntCellCode marked) //
      ∀ side, colour.1
        ⟨(huntCellLocalPort marked side).val,
          by simpa [huntCellCode_dartCount] using
            (huntCellLocalPort marked side).isLt⟩ = boundary side} =
      if crossingBoundaryAccepted marked boundary then 2 else 0 := by
  let e :
      {colour : CellColouring (huntCellCode marked) //
        ∀ side, colour.1
          ⟨(huntCellLocalPort marked side).val,
            by simpa [huntCellCode_dartCount] using
              (huntCellLocalPort marked side).isLt⟩ = boundary side} ≃
      {colour : Fin (huntOptionalMarkedCellInput marked).val.dartCount → Fin 3 //
        ProperThreeColouring (huntOptionalMarkedCellInput marked).val colour ∧
          ∀ side, colour
            (huntOptionalMarkedCellPort marked side) = boundary side} := by
    cases marked with
    | false =>
      have hport (side : Fin 4) :
          (⟨(huntCellLocalPort false side).val,
            by simpa [huntCellCode_dartCount] using
              (huntCellLocalPort false side).isLt⟩ :
            Fin (huntCellCode false).dartCount) =
            huntWeakCrossoverPort side := Fin.ext rfl
      exact {
        toFun := fun colour => ⟨colour.1.1, colour.1.2,
          by simpa only [huntOptionalMarkedCellPort, hport] using colour.2⟩
        invFun := fun colour => ⟨⟨colour.1, colour.2.1⟩,
          by simpa only [huntOptionalMarkedCellPort, hport] using colour.2.2⟩
        left_inv := by intro colour; apply Subtype.ext; apply Subtype.ext; rfl
        right_inv := by intro colour; apply Subtype.ext; rfl
      }
    | true =>
      have hport (side : Fin 4) :
          (⟨(huntCellLocalPort true side).val,
            by simpa [huntCellCode_dartCount] using
              (huntCellLocalPort true side).isLt⟩ :
            Fin (huntCellCode true).dartCount) =
            huntMarkedCellPort side := Fin.ext rfl
      exact {
        toFun := fun colour => ⟨colour.1.1, colour.1.2,
          by simpa only [huntOptionalMarkedCellPort, hport] using colour.2⟩
        invFun := fun colour => ⟨⟨colour.1, colour.2.1⟩,
          by simpa only [huntOptionalMarkedCellPort, hport] using colour.2.2⟩
        left_inv := by intro colour; apply Subtype.ext; apply Subtype.ext; rfl
        right_inv := by intro colour; apply Subtype.ext; rfl
      }
  exact (Nat.card_congr e).trans
    (huntOptionalMarkedCell_localFibre_card marked boundary)

private theorem huntBoundaries_cons_zero
    (request : (ℕ × ℕ) × Bool)
    (rest : List ((ℕ × ℕ) × Bool))
    (family : ProperCellTables
      (huntCellBlockCodes (request :: rest))) :
    family.huntBoundaries (request :: rest) 0 =
      fun side => family.1.1
        ⟨(huntCellLocalPort request.2 side).val,
          by simpa [huntCellCode_dartCount] using
            (huntCellLocalPort request.2 side).isLt⟩ := by
  funext side
  rfl

private theorem huntBoundaries_cons_succ
    (request : (ℕ × ℕ) × Bool)
    (rest : List ((ℕ × ℕ) × Bool))
    (family : ProperCellTables
      (huntCellBlockCodes (request :: rest)))
    (index : Fin rest.length) :
    family.huntBoundaries (request :: rest) index.succ =
      family.2.huntBoundaries rest index := by
  funext side
  rfl

/-- Splitting one boundary fibre separates the first physical cell
from the rest of the disjoint forest. -/
def huntForestBoundaryFibre_consEquiv
    (request : (ℕ × ℕ) × Bool)
    (rest : List ((ℕ × ℕ) × Bool))
    (boundary : HuntCellBoundaryAssignment (request :: rest)) :
    HuntForestBoundaryFibre (request :: rest) boundary ≃
      {colour : CellColouring (huntCellCode request.2) //
        ∀ side, colour.1
          ⟨(huntCellLocalPort request.2 side).val,
            by simpa [huntCellCode_dartCount] using
              (huntCellLocalPort request.2 side).isLt⟩ =
            boundary 0 side} ×
      HuntForestBoundaryFibre rest (fun index => boundary index.succ) where
  toFun family :=
    (⟨family.1.1, by
      intro side
      have h := congrArg (fun b => b 0 side) family.2
      simpa only [huntBoundaries_cons_zero] using h⟩,
     ⟨family.1.2, by
      funext index side
      have h := congrArg (fun b => b index.succ side) family.2
      simpa only [huntBoundaries_cons_succ] using h⟩)
  invFun parts :=
    ⟨(parts.1.1, parts.2.1), by
      funext index side
      cases index using Fin.cases with
      | zero =>
          change parts.1.1.1
            ⟨(huntCellLocalPort request.2 side).val,
              by simpa [huntCellCode_dartCount] using
                (huntCellLocalPort request.2 side).isLt⟩ = _
          exact parts.1.2 side
      | succ tailIndex =>
          have h := congrArg (fun b => b tailIndex side) parts.2.2
          change parts.2.1.huntBoundaries rest tailIndex side = _
          exact h⟩
  left_inv family := by
    apply Subtype.ext
    rfl
  right_inv parts := by
    apply Prod.ext
    · apply Subtype.ext
      rfl
    · apply Subtype.ext
      rfl

theorem huntForestBoundaryFibre_card_cons
    (request : (ℕ × ℕ) × Bool)
    (rest : List ((ℕ × ℕ) × Bool))
    (boundary : HuntCellBoundaryAssignment (request :: rest)) :
    Nat.card (HuntForestBoundaryFibre
      (request :: rest) boundary) =
      (if crossingBoundaryAccepted request.2 (boundary 0)
        then 2 else 0) *
      Nat.card (HuntForestBoundaryFibre rest
        (fun index => boundary index.succ)) := by
  rw [Nat.card_congr
      (huntForestBoundaryFibre_consEquiv request rest boundary),
    Nat.card_prod, huntCellColouringBoundary_card]

private theorem huntForestBoundaryFibre_card_nil
    (boundary : HuntCellBoundaryAssignment []) :
    Nat.card (HuntForestBoundaryFibre [] boundary) = 1 := by
  have hboundary : ∀ family : ProperCellTables (huntCellBlockCodes []),
      family.huntBoundaries [] = boundary := by
    intro family
    funext index
    exact Fin.elim0 index
  let hequiv : HuntForestBoundaryFibre [] boundary ≃ PUnit.{1} := {
    toFun _ := PUnit.unit
    invFun _ := ⟨PUnit.unit, hboundary PUnit.unit⟩
    left_inv family := by
      apply Subtype.ext
      cases family.1
      rfl
    right_inv unit := by cases unit; rfl
  }
  simpa using Nat.card_congr hequiv

private theorem huntAllCellsAccepted_cons_iff
    (request : (ℕ × ℕ) × Bool)
    (rest : List ((ℕ × ℕ) × Bool))
    (boundary : HuntCellBoundaryAssignment (request :: rest)) :
    HuntAllCellsAccepted (request :: rest) boundary ↔
      crossingBoundaryAccepted request.2 (boundary 0) ∧
      HuntAllCellsAccepted rest (fun index => boundary index.succ) := by
  constructor
  · intro h
    refine ⟨h 0, ?_⟩
    intro index
    simpa [HuntAllCellsAccepted] using h index.succ
  · rintro ⟨hhead, htail⟩ index
    cases index using Fin.cases with
    | zero => exact hhead
    | succ tailIndex => exact htail tailIndex

/-- Exactly two independent internal colourings per accepted
physical cell, and no colouring when any cell boundary is rejected. -/
theorem huntForestBoundaryFibre_card
    (requests : List ((ℕ × ℕ) × Bool))
    (boundary : HuntCellBoundaryAssignment requests) :
    Nat.card (HuntForestBoundaryFibre requests boundary) =
      if HuntAllCellsAccepted requests boundary
        then 2 ^ requests.length else 0 := by
  induction requests with
  | nil =>
      rw [huntForestBoundaryFibre_card_nil]
      have haccepted : HuntAllCellsAccepted [] boundary := by
        intro index
        exact Fin.elim0 index
      simp [haccepted]
  | cons request rest ih =>
      rw [huntForestBoundaryFibre_card_cons,
        ih (fun index => boundary index.succ),
        huntAllCellsAccepted_cons_iff]
      by_cases hhead : crossingBoundaryAccepted request.2 (boundary 0)
      · by_cases htail : HuntAllCellsAccepted rest
            (fun index => boundary index.succ)
        · simp [hhead, htail, pow_succ, mul_comm]
        · simp [hhead, htail]
      · simp [hhead]

private noncomputable def properCellTablesFintype
    (codes : List MapCode) : Fintype (ProperCellTables codes) := by
  classical
  induction codes with
  | nil =>
      change Fintype PUnit.{1}
      infer_instance
  | cons code rest ih =>
      letI : Fintype (ProperCellTables rest) := ih
      letI : Fintype (CellColouring code) := by
        unfold CellColouring
        infer_instance
      change Fintype (CellColouring code × ProperCellTables rest)
      infer_instance

/-- Sum out the internal colourings of the fixed forest while retaining
an arbitrary predicate on its physical boundary assignment. -/
theorem huntForest_filtered_card
    (requests : List ((ℕ × ℕ) × Bool))
    (predicate : HuntCellBoundaryAssignment requests → Prop) :
    Nat.card {family : ProperCellTables (huntCellBlockCodes requests) //
      predicate (family.huntBoundaries requests)} =
      ∑ boundary : HuntCellBoundaryAssignment requests,
        if predicate boundary ∧ HuntAllCellsAccepted requests boundary
          then 2 ^ requests.length else 0 := by
  classical
  letI : Fintype (ProperCellTables (huntCellBlockCodes requests)) :=
    properCellTablesFintype _
  let fibre (boundary : HuntCellBoundaryAssignment requests) :=
    {family : HuntForestBoundaryFibre requests boundary //
      predicate boundary}
  letI (boundary : HuntCellBoundaryAssignment requests) :
      Finite (fibre boundary) := by
    dsimp [fibre, HuntForestBoundaryFibre]
    infer_instance
  let e :
      {family : ProperCellTables (huntCellBlockCodes requests) //
        predicate (family.huntBoundaries requests)} ≃
        Σ boundary, fibre boundary := {
    toFun := fun family =>
      ⟨family.1.huntBoundaries requests,
        ⟨⟨family.1, rfl⟩, family.2⟩⟩
    invFun := fun ⟨boundary, family⟩ =>
      ⟨family.1.1, by rw [family.1.2]; exact family.2⟩
    left_inv := by
      intro family
      apply Subtype.ext
      rfl
    right_inv := by
      intro ⟨boundary, ⟨⟨family, hboundary⟩, hp⟩⟩
      cases hboundary
      rfl
  }
  rw [Nat.card_congr e, Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro boundary _
  by_cases hp : predicate boundary
  · have hfibre : Nat.card (fibre boundary) =
        Nat.card (HuntForestBoundaryFibre requests boundary) := by
      change Nat.card {family : HuntForestBoundaryFibre requests boundary //
        predicate boundary} = _
      simp only [hp, Nat.card_subtype_true]
    rw [hfibre, huntForestBoundaryFibre_card]
    simp [hp]
  · have hfibre : IsEmpty (fibre boundary) := by
      constructor
      intro family
      exact hp family.2
    simp [fibre, hp]

end Undec.Core.Holant.Problem
