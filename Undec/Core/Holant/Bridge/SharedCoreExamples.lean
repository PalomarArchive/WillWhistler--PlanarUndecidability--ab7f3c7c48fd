module

public import Undec.Core.Holant.Bridge.ChallengeVertex

/-!
# Small auditable instances of the canonical statement

The empty code and a single edge between two unary vertices exercise the
statement's incidence convention, planar rotation and exact Holant value.
The one-edge formula is a finite inner product, including when the domain
is empty. These proofs use the same `Statement.Defs` types as the full bridge.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement

/-- The code with no edges or vertices. -/
def emptyCode : RawCode :=
  { edgeCount := 0, left := [], right := [] }

theorem emptyCode_wellFormed
    {K : Type} {d : ℕ} (palette : Palette K d) :
    emptyCode.WellFormed palette := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro row hrow
    exact False.elim (List.not_mem_nil hrow)
  · intro row hrow
    exact False.elim (List.not_mem_nil hrow)
  · intro edge
    exact Fin.elim0 edge
  · intro edge
    exact Fin.elim0 edge

theorem emptyCode_isPlane : emptyCode.IsPlane :=
  zeroEdge_isPlane [] []

/-- The empty product and unique empty assignment give value one, even
over an empty edge domain. -/
theorem holant_emptyCode
    {K : Type} [CommSemiring K] {d : ℕ}
    (palette : Palette K d) :
    holant palette emptyCode = 1 := by
  simp [holant, emptyCode]
  change (Fintype.card (Fin 0 → Fin d) : K) = 1
  rw [Fintype.card_unique]
  simp

/-- The sole row on either side of a one-edge bipartite code. -/
def oneEdgeRow : Row 1 :=
  { label := 0, ports := [0] }

/-- One edge, with one unary vertex on each side. -/
def oneEdgeCode : RawCode :=
  { edgeCount := 1
    left := [oneEdgeRow]
    right := [oneEdgeRow] }

/-- A palette containing the two unary tensors used by the one-edge code. -/
def oneEdgePalette {K : Type} {d : ℕ}
    (left right : (Fin 1 → Fin d) → K) : Palette K d :=
  { left := [{ arity := 1, table := left }]
    right := [{ arity := 1, table := right }] }

theorem oneEdgeCode_wellFormed
    {K : Type} {d : ℕ}
    (left right : (Fin 1 → Fin d) → K) :
    oneEdgeCode.WellFormed (oneEdgePalette left right) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro row hrow
    have h : row = oneEdgeRow := by
      change row ∈ [oneEdgeRow] at hrow
      exact List.mem_singleton.mp hrow
    subst row
    refine ⟨?_, ?_⟩
    · change 0 < 1
      decide
    · rfl
  · intro row hrow
    have h : row = oneEdgeRow := by
      change row ∈ [oneEdgeRow] at hrow
      exact List.mem_singleton.mp hrow
    subst row
    refine ⟨?_, ?_⟩
    · change 0 < 1
      decide
    · rfl
  · intro edge
    change Fin 1 at edge
    have he : edge = (0 : Fin 1) := Subsingleton.elim _ _
    subst edge
    decide
  · intro edge
    change Fin 1 at edge
    have he : edge = (0 : Fin 1) := Subsingleton.elim _ _
    subst edge
    decide

private theorem oneEdgeRotationMatches :
    RotationMatches oneEdgeCode (Equiv.refl _) := by
  constructor <;> intro row hrow i
  all_goals
    have h : row = oneEdgeRow := by
      change row ∈ [oneEdgeRow] at hrow
      exact List.mem_singleton.mp hrow
    subst row
    change Fin 1 at i
    have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
    subst i
    decide

/-- The identity rotation on the two darts satisfies the all-component
Euler equation, so the ordered one-edge code is plane. -/
theorem oneEdgeCode_isPlane : oneEdgeCode.IsPlane := by
  apply (isPlane_iff_transportedEuler oneEdgeCode).2
  refine ⟨Equiv.refl _, oneEdgeRotationMatches, ?_⟩
  decide

/-- Evaluation is the inner product of the two unary tables. This formula
also covers domain size zero, when both sides are empty sums. -/
theorem holant_oneEdgeCode
    {K : Type} [CommSemiring K] {d : ℕ}
    (left right : (Fin 1 → Fin d) → K) :
    holant (oneEdgePalette left right) oneEdgeCode =
      ∑ assignment : Fin 1 → Fin d,
        left assignment * right assignment := by
  simp only [holant, oneEdgeCode, oneEdgePalette, oneEdgeRow,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one]
  apply Finset.sum_congr rfl
  intro assignment _
  have htuple : (fun i : Fin 1 => assignment 0) = assignment := by
    funext i
    have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
    subst i
    rfl
  simp [rowValue, htuple]

end Undec.Core.Holant.Bridge
