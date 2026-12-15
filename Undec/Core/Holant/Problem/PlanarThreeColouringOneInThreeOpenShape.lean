module

public import Undec.Core.Holant.Problem.PlanarThreeColouringOneInThreeClause
public import Undec.Core.Holant.Source.ShapeOrientedInterfaceSubadditivity

/-!
# An open planar shape for the one-in-three clause cell

Three pendant edges are placed at the outer-face corners of the
34-dart clause cell. Their free ends, numbered 35, 37, and 39, become
an ordered three-port boundary. Closing that boundary as one outer
vertex gives a concrete 40-dart plane map. The reference and false
vertices remain internal to this open shape, so using it in a global
reduction still requires an explicit way to synchronize those frame
colours between clauses.
-/

@[expose] public section

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open Undec.Core.Holant.Diagram

/-- The 11 internal vertex cycles in predecessor order. The new root
darts 34, 36, and 38 extend the three signal vertices. -/
def oneInThreeClauseOpenRows : Fin 11 → List (Fin 40) := ![
  [0, 2, 4], [1, 8, 6], [3, 7, 10],
  [12, 14, 34], [16, 36, 18], [20, 38, 22],
  [5, 24, 13], [9, 21, 26, 28],
  [17, 30, 23], [19, 32, 27, 31],
  [11, 29, 33, 15, 25]]

def oneInThreeClauseOpenAttach : Fin 40 → Fin 11 ⊕ Fin 3 := ![
  Sum.inl 0, Sum.inl 1, Sum.inl 0, Sum.inl 2,
  Sum.inl 0, Sum.inl 6, Sum.inl 1, Sum.inl 2,
  Sum.inl 1, Sum.inl 7, Sum.inl 2, Sum.inl 10,
  Sum.inl 3, Sum.inl 6, Sum.inl 3, Sum.inl 10,
  Sum.inl 4, Sum.inl 8, Sum.inl 4, Sum.inl 9,
  Sum.inl 5, Sum.inl 7, Sum.inl 5, Sum.inl 8,
  Sum.inl 6, Sum.inl 10, Sum.inl 7, Sum.inl 9,
  Sum.inl 7, Sum.inl 10, Sum.inl 8, Sum.inl 9,
  Sum.inl 9, Sum.inl 10, Sum.inl 3, Sum.inr 0,
  Sum.inl 4, Sum.inr 1, Sum.inl 5, Sum.inr 2]

def oneInThreeClauseOpenPairing : Fin 40 → Fin 40 := ![
  1, 0, 3, 2, 5, 4, 7, 6, 9, 8,
  11, 10, 13, 12, 15, 14, 17, 16, 19, 18,
  21, 20, 23, 22, 25, 24, 27, 26, 29, 28,
  31, 30, 33, 32, 35, 34, 37, 36, 39, 38]

/-- The three open boundary flags are the free pendant ends in the
same cyclic order as the clause's three original signal vertices. -/
def oneInThreeClauseOpenShape : ShapeCode where
  flagCount := 40
  vertexCount := 11
  boundaryCount := 3
  attach := oneInThreeClauseOpenAttach
  pairing := oneInThreeClauseOpenPairing
  arity := fun vertex => (oneInThreeClauseOpenRows vertex).length
  portFlag := fun vertex port =>
    (oneInThreeClauseOpenRows vertex).get port
  boundaryFlag := ![35, 37, 39]
  circles := 0

theorem oneInThreeClauseOpenShape_wellFormed :
    oneInThreeClauseOpenShape.WellFormed := by
  decide

/-- Explicit rotation of the closed open shape. The outer boundary
vertex sends 35→39→37→35. -/
def oneInThreeClauseOpenClosure : MapCode where
  dartCount := 40
  rotation := ![
    4, 6, 0, 10, 2, 13, 8, 3, 1, 28,
    7, 25, 34, 24, 12, 33, 18, 23, 36, 31,
    22, 9, 38, 30, 5, 15, 21, 32, 26, 11,
    17, 27, 19, 29, 14, 39, 16, 35, 20, 37]
  pairing := oneInThreeClauseOpenPairing

/-- The numbered rotation is the ordered embedded rotation of the
three-port shape, including its cyclic outer boundary. -/
def oneInThreeClauseOpenEmbedding : EmbeddedShapeCode where
  shape := oneInThreeClauseOpenShape
  rotation := oneInThreeClauseOpenClosure.rotation

theorem oneInThreeClauseOpenEmbedding_wellFormed :
    oneInThreeClauseOpenEmbedding.WellFormed := by
  decide

theorem oneInThreeClauseOpenEmbedding_toMapCode :
    oneInThreeClauseOpenEmbedding.toMapCode =
      oneInThreeClauseOpenClosure := by
  rfl

/-- The closure has 12 vertices (including the one outer vertex), 20
edges, and 10 faces. The pendant sites 12, 18, and 22 are essential:
placing them at the opposite corners creates a positive-genus closure. -/
theorem oneInThreeClauseOpenClosure_counts :
    oneInThreeClauseOpenClosure.vertexCount = 12 ∧
    oneInThreeClauseOpenClosure.edgeCount = 20 ∧
    oneInThreeClauseOpenClosure.faceCount = 10 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

private def openClauseParent : Fin 40 → Fin 40 := ![
  0, 0, 4, 2, 0, 4, 1, 6, 6, 8,
  3, 10, 13, 5, 34, 25, 36, 16, 19, 32,
  21, 26, 20, 22, 13, 24, 28, 26, 9, 28,
  31, 19, 33, 15, 12, 34, 37, 39, 39, 35]

private def openClauseRank : Fin 40 → ℕ := ![
  0, 1, 2, 3, 1, 2, 2, 3, 3, 4,
  4, 5, 4, 3, 6, 6, 10, 11, 10, 9,
  8, 7, 9, 10, 4, 5, 6, 7, 5, 6,
  11, 10, 8, 7, 5, 6, 9, 8, 8, 7]

private def openClauseRotation : Fin 40 → Fin 40 :=
  oneInThreeClauseOpenClosure.rotation

private def openClausePairing : Fin 40 → Fin 40 :=
  oneInThreeClauseOpenClosure.pairing

private theorem openClauseParent_step :
    ∀ dart : Fin 40, dart = 0 ∨
      openClauseRotation (openClauseParent dart) = dart ∨
      openClausePairing (openClauseParent dart) = dart := by
  decide

private theorem openClauseParent_rank :
    ∀ dart : Fin 40, dart = 0 ∨
      openClauseRank (openClauseParent dart) < openClauseRank dart := by
  decide

private theorem openClauseRoot_to_all (dart : Fin 40) :
    Relation.EqvGen oneInThreeClauseOpenClosure.ComponentStep
      (0 : Fin 40) dart := by
  suffices h : ∀ rank : ℕ, ∀ dart : Fin 40,
      openClauseRank dart = rank →
        Relation.EqvGen oneInThreeClauseOpenClosure.ComponentStep
          (0 : Fin 40) dart from h (openClauseRank dart) dart rfl
  intro rank
  induction rank using Nat.strong_induction_on with
  | h rank ih =>
    intro dart hrank
    by_cases hroot : dart = 0
    · subst dart
      exact Relation.EqvGen.refl
        (r := oneInThreeClauseOpenClosure.ComponentStep) (0 : Fin 40)
    · have hlt : openClauseRank (openClauseParent dart) < rank := by
        rw [← hrank]
        exact (openClauseParent_rank dart).resolve_left hroot
      have hstep : oneInThreeClauseOpenClosure.ComponentStep
          (openClauseParent dart) dart := by
        rcases openClauseParent_step dart with hzero | hrotation | hpairing
        · exact (hroot hzero).elim
        · exact Or.inl hrotation
        · exact Or.inr hpairing
      exact Relation.EqvGen.trans (0 : Fin 40)
        (openClauseParent dart) dart
        (ih (openClauseRank (openClauseParent dart)) hlt
          (openClauseParent dart) rfl)
        (Relation.EqvGen.rel (openClauseParent dart) dart hstep)

theorem oneInThreeClauseOpenClosure_connected :
    oneInThreeClauseOpenClosure.Connected := by
  intro start target
  apply (oneInThreeClauseOpenClosure.mem_reachableFrom_iff_eqvGen
    (by simpa [oneInThreeClauseOpenEmbedding_toMapCode] using
      (EmbeddedShapeCode.toMapCode_wellFormed
        oneInThreeClauseOpenEmbedding_wellFormed))
    start target).2
  exact Relation.EqvGen.trans start (0 : Fin 40) target
    (openClauseRoot_to_all start).symm
    (openClauseRoot_to_all target)

theorem oneInThreeClauseOpenClosure_isPlane :
    oneInThreeClauseOpenClosure.IsPlane := by
  obtain ⟨hvertices, hedges, hfaces⟩ :=
    oneInThreeClauseOpenClosure_counts
  refine ⟨(by simpa [oneInThreeClauseOpenEmbedding_toMapCode] using
      (EmbeddedShapeCode.toMapCode_wellFormed
        oneInThreeClauseOpenEmbedding_wellFormed)),
    by decide, oneInThreeClauseOpenClosure_connected, ?_⟩
  change (oneInThreeClauseOpenClosure.vertexCount : ℤ) +
    oneInThreeClauseOpenClosure.faceCount -
    oneInThreeClauseOpenClosure.edgeCount = 2
  rw [hvertices, hedges, hfaces]
  norm_num

theorem oneInThreeClauseOpenClosure_isPlanar :
    oneInThreeClauseOpenClosure.IsPlanar := by
  exact (oneInThreeClauseOpenClosure.isPlanar_iff_isPlane_of_connected
    oneInThreeClauseOpenClosure_connected (by decide)).2
      oneInThreeClauseOpenClosure_isPlane

/-- The three-port clause shape satisfies the exact planar resource
needed by reversed-boundary substitution. -/
theorem oneInThreeClauseOpenShape_canonical_isPlanar :
    (canonicalMap oneInThreeClauseOpenShape
      oneInThreeClauseOpenShape_wellFormed).IsPlanar := by
  have hcanon : oneInThreeClauseOpenClosure =
      canonicalMap oneInThreeClauseOpenShape
        oneInThreeClauseOpenShape_wellFormed := by
    have h := toMapCode_eq_canonicalMap
      oneInThreeClauseOpenEmbedding
      oneInThreeClauseOpenEmbedding_wellFormed
    change oneInThreeClauseOpenClosure =
      canonicalMap oneInThreeClauseOpenShape
        oneInThreeClauseOpenShape_wellFormed at h
    exact h
  rw [← hcanon]
  exact oneInThreeClauseOpenClosure_isPlanar

end Undec.Core.Holant.Problem
