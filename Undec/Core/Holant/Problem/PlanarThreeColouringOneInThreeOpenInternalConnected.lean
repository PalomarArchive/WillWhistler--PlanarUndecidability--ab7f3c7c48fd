module

public import Undec.Core.Holant.Problem.PlanarThreeColouringOneInThreeOpenShape

/-!
# Internal connectivity of the open one-in-three cell

The closed 40-dart map has an artificial outer boundary vertex. Its
connectedness alone does not show that the actual 11 internal vertices
stay connected when this outer vertex is removed. Here the actual
internal edges give a rank-decreasing spanning tree. Each of the three
free boundary ends is paired to a vertex in that same tree.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Diagram

/-- An actual internal edge of the open cell, oriented from one
internal vertex to another. Boundary flags cannot witness this. -/
def OneInThreeOpenInternalStep (source target : Fin 11) : Prop :=
  ∃ dart : Fin 40,
    oneInThreeClauseOpenAttach dart = Sum.inl source ∧
    oneInThreeClauseOpenAttach
      (oneInThreeClauseOpenPairing dart) = Sum.inl target

instance (source target : Fin 11) :
    Decidable (OneInThreeOpenInternalStep source target) :=
  inferInstanceAs (Decidable (∃ dart : Fin 40,
    oneInThreeClauseOpenAttach dart = Sum.inl source ∧
    oneInThreeClauseOpenAttach
      (oneInThreeClauseOpenPairing dart) = Sum.inl target))

private def openInternalParent : Fin 11 → Fin 11 :=
  ![0, 0, 0, 6, 8, 7, 0, 1, 5, 7, 2]

private def openInternalRank : Fin 11 → ℕ :=
  ![0, 1, 1, 2, 5, 3, 1, 2, 4, 3, 2]

private theorem openInternalParent_step :
    ∀ vertex : Fin 11, vertex = 0 ∨
      OneInThreeOpenInternalStep (openInternalParent vertex) vertex := by
  decide

private theorem openInternalParent_rank :
    ∀ vertex : Fin 11, vertex = 0 ∨
      openInternalRank (openInternalParent vertex) <
        openInternalRank vertex := by
  decide

/-- Every internal vertex of the open cell is reached from its first
vertex using actual internal edges, without the artificial boundary
vertex or any boundary-to-boundary step. -/
theorem oneInThreeOpenInternal_reachable (vertex : Fin 11) :
    Relation.EqvGen OneInThreeOpenInternalStep (0 : Fin 11) vertex := by
  suffices h : ∀ level : ℕ, ∀ point : Fin 11,
      openInternalRank point = level →
        Relation.EqvGen OneInThreeOpenInternalStep
          (0 : Fin 11) point from
    h (openInternalRank vertex) vertex rfl
  intro level
  induction level using Nat.strong_induction_on with
  | h level ih =>
    intro point hlevel
    by_cases hpoint : point = 0
    · subst point
      exact Relation.EqvGen.refl
        (r := OneInThreeOpenInternalStep) (0 : Fin 11)
    · have hlt : openInternalRank (openInternalParent point) < level := by
        rw [← hlevel]
        exact (openInternalParent_rank point).resolve_left hpoint
      exact Relation.EqvGen.trans (0 : Fin 11)
        (openInternalParent point) point
        (ih (openInternalRank (openInternalParent point)) hlt
          (openInternalParent point) rfl)
        (Relation.EqvGen.rel (openInternalParent point) point
          ((openInternalParent_step point).resolve_left hpoint))

/-- The three boundary ends meet actual internal vertices 3, 4, and
5 respectively. These vertices lie in the same connected internal
component by `oneInThreeOpenInternal_reachable`. -/
theorem oneInThreeOpen_boundary_far_attach (port : Fin 3) :
    oneInThreeClauseOpenShape.attach
        (oneInThreeClauseOpenShape.pairing
          (oneInThreeClauseOpenShape.boundaryFlag port)) =
      (Sum.inl ((![3, 4, 5] : Fin 3 → Fin 11) port) :
        Fin 11 ⊕ Fin 3) := by
  change oneInThreeClauseOpenAttach
      (oneInThreeClauseOpenPairing
        ((![35, 37, 39] : Fin 3 → Fin 40) port)) =
    (Sum.inl ((![3, 4, 5] : Fin 3 → Fin 11) port) :
      Fin 11 ⊕ Fin 3)
  fin_cases port <;> decide

/-- Any two internal vertices, including the three signal roots,
communicate through actual internal edges. -/
theorem oneInThreeOpenInternal_connected
    (first second : Fin 11) :
    Relation.EqvGen OneInThreeOpenInternalStep first second :=
  Relation.EqvGen.trans first (0 : Fin 11) second
    (oneInThreeOpenInternal_reachable first).symm
    (oneInThreeOpenInternal_reachable second)

end Undec.Core.Holant.Problem
