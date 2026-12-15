module

public import Undec.Core.Holant.Problem.NumberedThreeColouringPhysicalSignalJoinFoldProgram
public import Undec.Core.Holant.Problem.PlanarPottsVertexCornerJoin

/-!
# Exact colour law for a physical signal-join fold

The numeric writer fixes one dart carrier throughout its sequence of
vertex-corner joins. Provided the two selected vertices are distinct at
each step, the final proper colourings are exactly the initial proper
colourings satisfying the listed equalities. This is a count statement
about the actual printed rotation tables, with no multiplicity factor.
The separate planarity obligation for the later joins is stated in the
source-paid fold module.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.NumberedThreeColouringPhysicalSignalJoinFoldColour

set_option maxHeartbeats 2000000

open Undec.Core.Holant.Source
open Undec.Core.Holant.Problem
open NumberedThreeColouringPhysicalSignalJoinFoldProgram
open NumberedThreeColouringPhysicalDisjointTablesProgram
open NumberedThreeColouringHalfMatrixSchedule
open scoped Classical

/-- Express one fixed-carrier colour table on the current map's dart type. -/
def stateColour {n : ℕ} (state : FixedDartMap n)
    (colour : Fin n → Fin 3) :
    Fin state.val.dartCount → Fin 3 :=
  fun dart => colour (Fin.cast state.property dart)

/-- The precise orbit resource for a list of physical corner joins.
It records distinct current vertices, independently of the face
certificate used to establish planarity. -/
def SignalJoinOrbitSeparated {n : ℕ}
    (state : FixedDartMap n) :
    List (Fin n × Fin n) → Prop
  | [] => True
  | site :: rest =>
      ∃ hwell : state.val.WellFormed,
        ¬ (state.val.rotationPermutation hwell).SameCycle
            (Fin.cast state.property.symm site.1)
            (Fin.cast state.property.symm site.2) ∧
          SignalJoinOrbitSeparated (state.join site) rest

private theorem stateColour_site {n : ℕ}
    (state : FixedDartMap n) (site : Fin n × Fin n)
    (colour : Fin n → Fin 3) :
    stateColour state colour
        (Fin.cast state.property.symm site.1) = colour site.1 ∧
      stateColour state colour
        (Fin.cast state.property.symm site.2) = colour site.2 := by
  constructor <;> simp [stateColour]

/-- A physical corner join contributes precisely one equality on the
original fixed dart numbering. -/
theorem proper_join_iff {n : ℕ}
    (state : FixedDartMap n) (site : Fin n × Fin n)
    (colour : Fin n → Fin 3)
    (hwell : state.val.WellFormed)
    (hseparate :
      ¬ (state.val.rotationPermutation hwell).SameCycle
          (Fin.cast state.property.symm site.1)
          (Fin.cast state.property.symm site.2)) :
    ProperThreeColouring (state.join site).val
        (stateColour (state.join site) colour) ↔
      ProperThreeColouring state.val (stateColour state colour) ∧
        colour site.1 = colour site.2 := by
  have hstep := properThreeColouring_joinVertexCorners_iff
    state.val hwell
    (Fin.cast state.property.symm site.1)
    (Fin.cast state.property.symm site.2)
    hseparate (stateColour state colour)
  have hsite := stateColour_site state site colour
  have hcolour :
      stateColour (state.join site) colour =
        stateColour state colour := by
    funext dart
    rfl
  rw [hcolour]
  simpa only [FixedDartMap.join, hsite.1, hsite.2] using hstep

/-- A certified join sequence filters initial colourings by exactly
the original dart-pair equalities. Each surviving colouring has one
final extension because the dart carrier never changes. -/
theorem proper_joinFold_iff {n : ℕ}
    (state : FixedDartMap n) (sites : List (Fin n × Fin n))
    (hseparate : SignalJoinOrbitSeparated state sites)
    (colour : Fin n → Fin 3) :
    ProperThreeColouring (state.joinFold sites).val
        (stateColour (state.joinFold sites) colour) ↔
      ProperThreeColouring state.val (stateColour state colour) ∧
        ∀ site ∈ sites, colour site.1 = colour site.2 := by
  induction sites generalizing state with
  | nil => simp [FixedDartMap.joinFold]
  | cons site rest ih =>
      obtain ⟨hwell, hstep, hrest⟩ := hseparate
      change ProperThreeColouring
          ((state.join site).joinFold rest).val
          (stateColour ((state.join site).joinFold rest) colour) ↔ _
      rw [ih (state.join site) hrest]
      rw [proper_join_iff state site colour hwell hstep]
      simp only [List.mem_cons, forall_eq_or_imp]
      tauto

/-- The remaining semantic certificate for the source-paid signal
packet: each checked corner still belongs to a distinct vertex when
its turn in the full physical fold arrives. -/
def GraphSignalJoinOrbitGeometry
    (graph : NumberedThreeColouringGraph) : Prop :=
  SignalJoinOrbitSeparated (graphSignalInitialMap graph)
    (graphSignalTypedSites graph)

/-- Exact full-fold colour law for the tables printed by the graph
writer, conditional only on successive vertex-orbit separation. -/
theorem graphSignalJoinedMap_colour_iff
    (graph : NumberedThreeColouringGraph)
    (hseparate : GraphSignalJoinOrbitGeometry graph)
    (colour : Fin
      (literalCellForestCode
        (graphHalfMatrixScheduleProgram.run graph)).dartCount → Fin 3) :
    ProperThreeColouring (graphSignalJoinedMap graph).val
        (stateColour (graphSignalJoinedMap graph) colour) ↔
      ProperThreeColouring (graphSignalInitialMap graph).val colour ∧
        ∀ site ∈ graphSignalTypedSites graph,
          colour site.1 = colour site.2 := by
  have hfold := proper_joinFold_iff
    (graphSignalInitialMap graph)
    (graphSignalTypedSites graph) hseparate colour
  have hinit :
      stateColour (graphSignalInitialMap graph) colour = colour := by
    funext dart
    rfl
  rw [hinit] at hfold
  simpa only [graphSignalJoinedMap] using hfold

/-- Fixed-carrier exact count for the source-paid physical signal
fold. In particular, every accepted initial colouring contributes one. -/
theorem graphSignalJoinedMap_fixedCount
    (graph : NumberedThreeColouringGraph)
    (hseparate : GraphSignalJoinOrbitGeometry graph) :
    (∑ colour : Fin
        (literalCellForestCode
          (graphHalfMatrixScheduleProgram.run graph)).dartCount → Fin 3,
      if ProperThreeColouring (graphSignalJoinedMap graph).val
          (stateColour (graphSignalJoinedMap graph) colour)
      then (1 : ℕ) else 0) =
    ∑ colour : Fin
        (literalCellForestCode
          (graphHalfMatrixScheduleProgram.run graph)).dartCount → Fin 3,
      if ProperThreeColouring (graphSignalInitialMap graph).val colour ∧
          (∀ site ∈ graphSignalTypedSites graph,
            colour site.1 = colour site.2)
      then (1 : ℕ) else 0 := by
  classical
  apply Finset.sum_congr rfl
  intro colour _
  have hiff := graphSignalJoinedMap_colour_iff
    graph hseparate colour
  exact ite_congr (propext hiff) (fun _ => rfl) (fun _ => rfl)

end Undec.Core.Holant.Problem.NumberedThreeColouringPhysicalSignalJoinFoldColour
