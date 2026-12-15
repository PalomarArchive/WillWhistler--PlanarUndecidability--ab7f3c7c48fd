module

public import Undec.Core.Holant.Problem.PlanarThreeColouringBooleanNot
public import Undec.Core.Holant.Problem.CountingOneInThreeCNF
public import Undec.Core.Holant.Source.MapComponentReachability

/-!
# A factor-one planar three-colouring clause cell

The three signal vertices lie on one face in occurrence order. Given a
triangle coloured `(false, reference, true)` and externally Boolean
signal colours, this finite map has exactly one colouring of its five
internal vertices precisely when one signal is true. The external
Boolean guards and propagation of the colour frame belong to a later
global construction; this is a checked local cell.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source

/-- Seventeen graph edges are represented by adjacent pairs of darts.
The rotation is an embedding with signal vertices `3,4,5` on one face. -/
def oneInThreeClauseCode : MapCode where
  dartCount := 34
  rotation := ![
    4, 6, 0, 10, 2, 13, 8, 3, 1, 28, 7, 25,
    14, 24, 12, 33, 18, 23, 16, 31, 22, 9,
    20, 30, 5, 15, 21, 32, 26, 11, 17, 27,
    19, 29]
  pairing := ![
    1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10,
    13, 12, 15, 14, 17, 16, 19, 18, 21, 20,
    23, 22, 25, 24, 27, 26, 29, 28, 31, 30,
    33, 32]

theorem oneInThreeClauseCode_wellFormed :
    oneInThreeClauseCode.WellFormed := by
  decide

set_option maxRecDepth 4096 in
theorem oneInThreeClauseCode_counts :
    oneInThreeClauseCode.vertexCount = 11 ∧
    oneInThreeClauseCode.edgeCount = 17 ∧
    oneInThreeClauseCode.faceCount = 8 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- An explicit spanning tree avoids an expensive all-pairs finite
connectedness decision procedure. -/
private def clauseParent : Fin 34 → Fin 34 := ![
  0, 0, 4, 2, 0, 4, 1, 6, 6, 8, 3, 10,
  13, 5, 12, 25, 18, 30, 19, 32, 21, 26,
  20, 22, 13, 24, 28, 26, 9, 28, 31, 19,
  33, 15]

private def clauseRank : Fin 34 → ℕ := ![
  0, 1, 2, 3, 1, 2, 2, 3, 3, 4, 4, 5,
  4, 3, 5, 6, 11, 12, 10, 9, 8, 7,
  9, 10, 4, 5, 6, 7, 5, 6, 11, 10,
  8, 7]

private def clauseRotation : Fin 34 → Fin 34 :=
  oneInThreeClauseCode.rotation

private def clausePairing : Fin 34 → Fin 34 :=
  oneInThreeClauseCode.pairing

private theorem clauseParent_step_raw :
    ∀ dart : Fin 34, dart = 0 ∨
      clauseRotation (clauseParent dart) = dart ∨
      clausePairing (clauseParent dart) = dart := by
  decide

private theorem clauseParent_rank_raw :
    ∀ dart : Fin 34, dart = 0 ∨
      clauseRank (clauseParent dart) < clauseRank dart := by
  decide

private theorem clauseRoot_to_all (dart : Fin 34) :
    Relation.EqvGen oneInThreeClauseCode.ComponentStep
      (0 : Fin 34) dart := by
  suffices h : ∀ rank : ℕ, ∀ dart : Fin 34,
      clauseRank dart = rank →
        Relation.EqvGen oneInThreeClauseCode.ComponentStep
          (0 : Fin 34) dart from h (clauseRank dart) dart rfl
  intro rank
  induction rank using Nat.strong_induction_on with
  | h rank ih =>
    intro dart hrank
    by_cases hroot : dart = 0
    · subst dart
      exact Relation.EqvGen.refl
        (r := oneInThreeClauseCode.ComponentStep) (0 : Fin 34)
    · have hlt : clauseRank (clauseParent dart) < rank := by
        rw [← hrank]
        exact (clauseParent_rank_raw dart).resolve_left hroot
      have hstep : oneInThreeClauseCode.ComponentStep
          (clauseParent dart) dart := by
        rcases clauseParent_step_raw dart with hzero | hrotation | hpairing
        · exact (hroot hzero).elim
        · exact Or.inl hrotation
        · exact Or.inr hpairing
      exact Relation.EqvGen.trans (0 : Fin 34)
        (clauseParent dart) dart
        (ih (clauseRank (clauseParent dart)) hlt
          (clauseParent dart) rfl)
        (Relation.EqvGen.rel (clauseParent dart) dart hstep)

theorem oneInThreeClauseCode_connected :
    oneInThreeClauseCode.Connected := by
  intro start target
  apply (oneInThreeClauseCode.mem_reachableFrom_iff_eqvGen
    oneInThreeClauseCode_wellFormed start target).2
  exact Relation.EqvGen.trans start (0 : Fin 34) target
    (clauseRoot_to_all start).symm
    (clauseRoot_to_all target)

/-- The clause incidence map is an actual connected planar input. -/
theorem oneInThreeClauseCode_isPlane :
    oneInThreeClauseCode.IsPlane := by
  obtain ⟨hvertices, hedges, hfaces⟩ :=
    oneInThreeClauseCode_counts
  refine ⟨oneInThreeClauseCode_wellFormed,
    by decide, oneInThreeClauseCode_connected, ?_⟩
  change (oneInThreeClauseCode.vertexCount : ℤ) +
    oneInThreeClauseCode.faceCount -
    oneInThreeClauseCode.edgeCount = 2
  rw [hvertices, hedges, hfaces]
  norm_num

def oneInThreeClauseInput : PlanarPottsInput :=
  ⟨oneInThreeClauseCode, oneInThreeClauseCode_isPlane⟩

/-- The dart's graph vertex. This table is constant around every
rotation cycle and gives the endpoints of the seventeen paired edges. -/
def oneInThreeClauseVertex : Fin 34 → Fin 11 := ![
  0, 1, 0, 2, 0, 6, 1, 2, 1, 7, 2, 10,
  3, 6, 3, 10, 4, 8, 4, 9, 5, 7,
  5, 8, 6, 10, 7, 9, 7, 10, 8, 9,
  9, 10]

def oneInThreeClauseFace : Fin 34 → Fin 34 :=
  oneInThreeClauseCode.faceRotation

/-- On the displayed outer-face cycle, the ports appear as
`3 → 4 → 5`, at darts `14 → 16 → 20`. -/
theorem oneInThreeClause_outerPortOrder :
    (oneInThreeClauseFace^[3]) 14 = 16 ∧
    (oneInThreeClauseFace^[2]) 16 = 20 ∧
    (oneInThreeClauseFace^[5]) 20 = 14 := by
  decide

/-- Anchor colours, three Boolean signals, and five private colours. -/
def oneInThreeClauseColour
    (bits : Fin 3 → Bool) (privateColour : Fin 5 → Fin 3) :
    Fin 11 → Fin 3 := ![
  0, 1, 2,
  boolSignalColour (bits 0),
  boolSignalColour (bits 1),
  boolSignalColour (bits 2),
  privateColour 0, privateColour 1, privateColour 2,
  privateColour 3, privateColour 4]

/-- The unique private-colour word for each satisfying input. Its value
on an unsatisfying input is immaterial. -/
def oneInThreeClausePrivate (bits : Fin 3 → Bool) :
    Fin 5 → Fin 3 :=
  if bits 0 then ![1, 2, 2, 1, 0]
  else if bits 1 then ![2, 2, 1, 0, 1]
  else ![2, 0, 1, 2, 1]

/-- The vertex table is constant around each rotation orbit. -/
theorem oneInThreeClauseVertex_rotation (dart : Fin 34) :
    oneInThreeClauseVertex (oneInThreeClauseCode.rotation dart) =
      oneInThreeClauseVertex dart := by
  fin_cases dart <;> decide

/-- Endpoints of the seventeen numbered graph edges. -/
def oneInThreeClauseEdge : Fin 17 → Fin 11 × Fin 11 := ![
  (0, 1), (0, 2), (0, 6), (1, 2), (1, 7), (2, 10),
  (3, 6), (3, 10), (4, 8), (4, 9), (5, 7), (5, 8),
  (6, 10), (7, 9), (7, 10), (8, 9), (9, 10)]

def oneInThreeClauseEdgesProper (colour : Fin 11 → Fin 3) : Prop :=
  ∀ edge : Fin 17,
    colour (oneInThreeClauseEdge edge).1 ≠
      colour (oneInThreeClauseEdge edge).2

instance (colour : Fin 11 → Fin 3) :
    Decidable (oneInThreeClauseEdgesProper colour) := by
  unfold oneInThreeClauseEdgesProper
  infer_instance

theorem oneInThreeClause_proper_iff_edges
    (colour : Fin 11 → Fin 3) :
    ProperThreeColouring oneInThreeClauseCode
      (fun dart => colour (oneInThreeClauseVertex dart)) ↔
      oneInThreeClauseEdgesProper colour := by
  constructor
  · intro h edge
    have hpair := h.2 (⟨2 * edge.val, by omega⟩ : Fin 34)
    fin_cases edge <;>
      simpa [oneInThreeClauseCode, oneInThreeClauseVertex,
        oneInThreeClauseEdge, ne_comm] using hpair
  · intro hedge
    constructor
    · intro dart
      exact congrArg colour (oneInThreeClauseVertex_rotation dart)
    · intro dart
      have hsize : dart.val < 34 := by
        simpa [oneInThreeClauseCode] using dart.isLt
      have h := hedge (⟨dart.val / 2, by omega⟩ : Fin 17)
      fin_cases dart <;>
        simpa [oneInThreeClauseCode, oneInThreeClauseVertex,
          oneInThreeClauseEdge, ne_comm] using h

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The seventeen elementary edge constraints have a unique private
solution precisely for the three satisfying input patterns. -/
theorem oneInThreeClause_edges_iff_oneInThree :
    ∀ (bits : Fin 3 → Bool) (privateColour : Fin 5 → Fin 3),
      oneInThreeClauseEdgesProper
          (oneInThreeClauseColour bits privateColour) ↔
        OneInThree (bits 0) (bits 1) (bits 2) ∧
          privateColour = oneInThreeClausePrivate bits := by
  decide

/-- Exact factor-one local clause relation on the numbered plane map. -/
theorem oneInThreeClause_proper_iff
    (bits : Fin 3 → Bool) (privateColour : Fin 5 → Fin 3) :
    ProperThreeColouring oneInThreeClauseCode
      (fun dart => oneInThreeClauseColour bits privateColour
        (oneInThreeClauseVertex dart)) ↔
      OneInThree (bits 0) (bits 1) (bits 2) ∧
        privateColour = oneInThreeClausePrivate bits := by
  rw [oneInThreeClause_proper_iff_edges]
  exact oneInThreeClause_edges_iff_oneInThree bits privateColour

/-- For each externally guarded Boolean port triple, the local
colouring extension factor is exactly zero or one. -/
theorem oneInThreeClause_private_count (bits : Fin 3 → Bool) :
    Fintype.card
        {privateColour : Fin 5 → Fin 3 //
          ProperThreeColouring oneInThreeClauseCode
            (fun dart => oneInThreeClauseColour bits privateColour
              (oneInThreeClauseVertex dart))} =
      if OneInThree (bits 0) (bits 1) (bits 2) then 1 else 0 := by
  classical
  rw [Fintype.card_subtype]
  by_cases h : OneInThree (bits 0) (bits 1) (bits 2)
  · simp only [oneInThreeClause_proper_iff, h, true_and, ite_eq_left]
    apply Finset.card_eq_one.mpr
    refine ⟨oneInThreeClausePrivate bits, ?_⟩
    ext privateColour
    simp
  · simp only [oneInThreeClause_proper_iff, h, false_and]
    simp

end Undec.Core.Holant.Problem
