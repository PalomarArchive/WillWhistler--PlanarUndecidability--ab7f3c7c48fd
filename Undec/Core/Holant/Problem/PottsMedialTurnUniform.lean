module

public import Undec.Core.Holant.Problem.PottsMedialTurnProduct

/-!
# Equality turns enforce one colour per cable row

The binary right-shore tables impose equality across each turn. The
numeric turn-port equivalence then identifies assignments satisfying
those tests with one colour per source-dart/strand turn.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.PottsMedial

open Undec.Core.Holant.Statement
open scoped Classical BigOperators

/-- Every physical equality turn has one colour on its two edges. -/
def TurnUniform {d : ℕ} (input : PlanarPottsInput) (u : ℕ)
    (assignment :
      Fin ((input.val.dartCount * 2) * u) → Fin d) : Prop :=
  ∀ row : Fin (input.val.dartCount * u),
    assignment
      (turnRowEdgeEquiv input.val input.property.1 u
        (row, 0)) =
    assignment
      (turnRowEdgeEquiv input.val input.property.1 u
        (row, 1))

/-- The complete right-shore product is the indicator of one colour
per equality turn. -/
theorem rawCode_rightProduct_eq_turnIndicator
    {d : ℕ} (P : Presentation d) (u : ℕ)
    (R : DirectPaletteResources P u)
    (input : PlanarPottsInput)
    (assignment : Fin (rawCode P u R input).edgeCount → Fin d) :
    ((rawCode P u R input).right.map
      (rowValue P.palette.right assignment)).prod =
    if TurnUniform input u assignment then (1 : P.K) else 0 := by
  classical
  rw [rawCode_rightProduct_eq_turnTests]
  by_cases huniform : TurnUniform input u assignment
  · rw [ite_eq_left huniform]
    apply Finset.prod_eq_one
    intro row _
    simp [TurnUniform] at huniform
    simp [huniform (turnRowNumber P u R input row)]
  · rw [ite_eq_right huniform]
    have hbad : ∃ row : Fin (input.val.dartCount * u),
        ¬assignment
          (turnRowEdgeEquiv input.val input.property.1 u
            (row, 0)) =
         assignment
          (turnRowEdgeEquiv input.val input.property.1 u
            (row, 1)) := by
      exact not_forall.mp huniform
    obtain ⟨row, hrow⟩ := hbad
    let index := rowsFromEquivIndex R.turnLabel.val
      (turnRowEdgeEquiv input.val input.property.1 u) row
    have hindex : turnRowNumber P u R input index = row := by
      apply Fin.ext
      rfl
    exact Finset.prod_eq_zero (Finset.mem_univ index)
      (by simp [hindex, hrow])

/-- Assign each numeric edge the colour of its unique turn row. -/
noncomputable def edgeColourOfTurns
    {d : ℕ} (input : PlanarPottsInput) (u : ℕ)
    (colours : Fin (input.val.dartCount * u) → Fin d) :
    Fin ((input.val.dartCount * 2) * u) → Fin d :=
  fun edge =>
    colours
      ((turnRowEdgeEquiv input.val input.property.1 u).symm edge).1

theorem edgeColourOfTurns_uniform
    {d : ℕ} (input : PlanarPottsInput) (u : ℕ)
    (colours : Fin (input.val.dartCount * u) → Fin d) :
    TurnUniform input u (edgeColourOfTurns input u colours) := by
  intro row
  simp [edgeColourOfTurns]

/-- Read the colour of a turn at its first physical edge. -/
noncomputable def turnColourOfEdges
    {d : ℕ} (input : PlanarPottsInput) (u : ℕ)
    (assignment :
      Fin ((input.val.dartCount * 2) * u) → Fin d) :
    Fin (input.val.dartCount * u) → Fin d :=
  fun row =>
    assignment
      (turnRowEdgeEquiv input.val input.property.1 u
        (row, 0))

@[simp] theorem turnColourOfEdges_edgeColourOfTurns
    {d : ℕ} (input : PlanarPottsInput) (u : ℕ)
    (colours : Fin (input.val.dartCount * u) → Fin d) :
    turnColourOfEdges input u
      (edgeColourOfTurns input u colours) = colours := by
  funext row
  simp [turnColourOfEdges, edgeColourOfTurns]

theorem edgeColourOfTurns_turnColourOfEdges
    {d : ℕ} (input : PlanarPottsInput) (u : ℕ)
    (assignment :
      Fin ((input.val.dartCount * 2) * u) → Fin d)
    (huniform : TurnUniform input u assignment) :
    edgeColourOfTurns input u
      (turnColourOfEdges input u assignment) = assignment := by
  funext edge
  obtain ⟨⟨row, port⟩, rfl⟩ :=
    (turnRowEdgeEquiv input.val input.property.1 u).surjective edge
  fin_cases port
  · simp [edgeColourOfTurns, turnColourOfEdges]
  · simpa [edgeColourOfTurns, turnColourOfEdges]
      using huniform row

/-- Equality-turn colourings and uniform physical edge assignments
are exactly equivalent. -/
noncomputable def turnColouringEquiv
    {d : ℕ} (input : PlanarPottsInput) (u : ℕ) :
    (Fin (input.val.dartCount * u) → Fin d) ≃
      {assignment :
        Fin ((input.val.dartCount * 2) * u) → Fin d //
          TurnUniform input u assignment} where
  toFun colours :=
    ⟨edgeColourOfTurns input u colours,
      edgeColourOfTurns_uniform input u colours⟩
  invFun assignment := turnColourOfEdges input u assignment.val
  left_inv := turnColourOfEdges_edgeColourOfTurns input u
  right_inv assignment := by
    apply Subtype.ext
    exact edgeColourOfTurns_turnColourOfEdges
      input u assignment.val assignment.property

theorem sum_turnUniform_eq_sum_turnColours
    {K : Type*} [AddCommMonoid K]
    {d : ℕ} (input : PlanarPottsInput) (u : ℕ)
    (value :
      (Fin ((input.val.dartCount * 2) * u) → Fin d) → K) :
    (∑ assignment :
      Fin ((input.val.dartCount * 2) * u) → Fin d,
        if TurnUniform input u assignment
          then value assignment else 0) =
    ∑ colours : Fin (input.val.dartCount * u) → Fin d,
      value (edgeColourOfTurns input u colours) := by
  classical
  calc
    _ = ∑ assignment ∈
        (Finset.univ :
          Finset (Fin ((input.val.dartCount * 2) * u) → Fin d)).filter
            (TurnUniform input u),
          value assignment := by
      rw [Finset.sum_filter]
    _ = ∑ assignment :
        {a : Fin ((input.val.dartCount * 2) * u) → Fin d //
          TurnUniform input u a},
          value assignment.1 := by
      rw [← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
    _ = _ := by
      exact (Equiv.sum_comp
        (turnColouringEquiv input u)
        (fun assignment => value assignment.1)).symm

end Undec.Core.Holant.Problem.PottsMedial
