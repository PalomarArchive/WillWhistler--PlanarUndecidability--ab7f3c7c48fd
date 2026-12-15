module

public import Undec.Core.Holant.Problem.NumberedThreeColouringHuntFullPacketBridge
public import Undec.Core.Holant.Problem.NumberedThreeColouringHuntForestIndexedFirstReturn
public import Undec.Core.Holant.Problem.NumberedThreeColouringHuntFinitePortFaces
public import Undec.Core.Holant.Problem.PlanarPottsFixedCodeTransport
public import Undec.Core.Holant.Source.MapFiniteCornerJoinMarkedReturn
public import Undec.Core.Holant.Source.MapFiniteCornerJoinMarkedOrbitCount
public import Undec.Core.Holant.Source.MapMarkedFirstReturnClosure
public import Undec.Core.Holant.Source.PermutationInjectiveOrbitSemiconjugacy
public import Undec.Core.Holant.Source.PermutationMarkedEmbeddedOrbitBalance

/-!
# Marked port returns of the physical Hunt grid

The exact 64/66-dart forest has four marked port darts per cell.
The south, east, and turn joins use predecessor corners whose current
rotation targets are these marked darts. The generic swap theorem
therefore transports the cellwise first-return certificate to the
complete source-paid grid.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open scoped Classical
open Undec.Core.Holant.Source
open Undec.Core.Holant.Source.Permutation
open NumberedThreeColouringHuntCellTablesProgram
open NumberedThreeColouringHuntPortPacket
open NumberedThreeColouringHalfMatrixSchedule
open NumberedThreeColouringHalfMatrixGlueSchedule

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

local notation "Requests" =>
  Undec.Core.Holant.Complexity.Structured.Program.run graphHalfMatrixScheduleProgram

/-- Valid cell-side labels have the same finite carrier as the
compact lower-triangular port type. -/
def huntValidPortEquivFinitePort
    (graph : NumberedThreeColouringGraph) :
    HuntValidPort graph ≃ FinitePort graph.vertexCount where
  toFun port :=
    ⟨port.val, (halfMatrixCells_mem_iff graph.vertexCount
      port.val.1.1 port.val.1.2).mp port.property⟩
  invFun port :=
    ⟨port.val, (halfMatrixCells_mem_iff graph.vertexCount
      port.val.1.1 port.val.1.2).mpr port.property⟩
  left_inv port := by cases port; rfl
  right_inv port := by cases port; rfl

noncomputable instance (graph : NumberedThreeColouringGraph) :
    Fintype (HuntValidPort graph) :=
  Fintype.ofEquiv (FinitePort graph.vertexCount)
    (huntValidPortEquivFinitePort graph).symm

private noncomputable def forestPortCast
    (graph : NumberedThreeColouringGraph) :
    Fin (huntMarkedForestData (Requests graph)).code.dartCount ≃
      Fin (huntCellForestCode (Requests graph)).dartCount :=
  finCongr (congrArg MapCode.dartCount
    (huntMarkedForestData_code (Requests graph)))

/-- The marked forest darts, in the carrier numbering of the cell forest. -/
@[no_expose] def forestMarked
    (graph : NumberedThreeColouringGraph) :
    Set (Fin (huntCellForestCode (Requests graph)).dartCount) :=
  forestPortCast graph ''
    (huntMarkedForestData (Requests graph)).marked

/-- The first-return permutation on the marked forest darts. -/
@[no_expose] noncomputable def forestNext
    (graph : NumberedThreeColouringGraph) :
    Equiv.Perm (Fin (huntCellForestCode (Requests graph)).dartCount) :=
  transportPerm (forestPortCast graph)
    (huntMarkedForestData (Requests graph)).next

private theorem forestPortCast_apply
    (graph : NumberedThreeColouringGraph)
    (dart : Fin (huntMarkedForestData (Requests graph)).code.dartCount) :
    forestPortCast graph dart =
      Fin.cast (congrArg MapCode.dartCount
        (huntMarkedForestData_code (Requests graph))) dart :=
  rfl

private theorem forest_firstReturn_fixed
    (graph : NumberedThreeColouringGraph) :
    FirstReturnOnMarked
      ((graphHuntSignalInitialMap graph).fixedFacePermutation
        (huntCellForestCode_isPlanar (Requests graph)).1)
      (forestMarked graph) (forestNext graph) := by
  let data := huntMarkedForestData (Requests graph)
  let equiv := forestPortCast graph
  apply FirstReturnOnMarked.transport equiv
    (data.code.facePermutation data.wellFormed) data.next
    ((graphHuntSignalInitialMap graph).fixedFacePermutation
      (huntCellForestCode_isPlanar (Requests graph)).1)
    (forestNext graph) ?_ ?_ data.marked data.firstReturn
  · intro point
    apply Fin.ext
    have hcode := fixedCode_faceRotation_eq
      data.code (huntCellForestCode (Requests graph))
      (huntMarkedForestData_code (Requests graph))
      (congrArg MapCode.dartCount
        (huntMarkedForestData_code (Requests graph)))
      rfl (forestPortCast graph point)
    have hval := congrArg Fin.val hcode
    have hcast :
        Fin.cast (congrArg MapCode.dartCount
          (huntMarkedForestData_code (Requests graph))).symm
          (forestPortCast graph point) = point := by
      apply Fin.ext
      rfl
    rw [hcast] at hval
    simpa only [FixedDartMap.fixedFacePermutation_apply,
      FixedDartMap.faceStep, graphHuntSignalInitialMap,
      MapCode.facePermutation_apply, Fin.val_cast,
      equiv, forestPortCast_apply] using hval
  · intro point
    exact (transportPerm_apply equiv data.next point).symm

private theorem markedCell_closed (marked : Bool) :
    (huntMarkedFirstReturnCell marked).MarkedClosed := by
  cases marked with
  | false =>
      change ∀ dart ∈ huntCellPortMarked false,
        huntCellPortReturn false dart ∈ huntCellPortMarked false
      exact huntCellPortReturn_closed false
  | true =>
      change ∀ dart ∈ huntCellPortMarked true,
        huntCellPortReturn true dart ∈ huntCellPortMarked true
      exact huntCellPortReturn_closed true

private theorem markedForest_closed
    (graph : NumberedThreeColouringGraph) :
    (huntMarkedForestData (Requests graph)).MarkedClosed := by
  unfold huntMarkedForestData
  apply MarkedFirstReturnMap.disjointSumList_markedClosed
  · intro point hpoint
    exact False.elim hpoint
  · intro item hitem
    obtain ⟨request, _, rfl⟩ := List.mem_map.mp hitem
    exact markedCell_closed request.2

private theorem forestNext_closed
    (graph : NumberedThreeColouringGraph) :
    ∀ point ∈ forestMarked graph,
      forestNext graph point ∈ forestMarked graph := by
  intro point hpoint
  obtain ⟨old, hold, rfl⟩ := hpoint
  rw [forestNext, transportPerm_apply]
  exact ⟨(huntMarkedForestData (Requests graph)).next old,
    markedForest_closed graph old hold, rfl⟩

/-- The next side in the cyclic order of a valid cell. -/
def validPortNext
    (graph : NumberedThreeColouringGraph)
    (port : HuntValidPort graph) : HuntValidPort graph :=
  ⟨(port.val.1, port.val.2 + 1), port.property⟩

/-- The initial forest return is the literal W→N→E→S step on each
valid cell's four physical port darts. -/
theorem graphHuntValidPortDart_next
    (graph : NumberedThreeColouringGraph)
    (port : HuntValidPort graph) :
    forestNext graph (graphHuntValidPortDart graph port) =
      graphHuntValidPortDart graph (validPortNext graph port) := by
  let index := graphHuntCellFin graph port.val.1 port.property
  have hstep := huntMarkedForestPort_next
    (Requests graph) index port.val.2
  apply Fin.ext
  have hval := congrArg Fin.val hstep
  simpa [forestNext, transportPerm,
    forestPortCast, graphHuntValidPortDart,
    validPortNext] using hval

/-- Distinct valid cell-side labels have distinct physical port darts. -/
theorem graphHuntValidPortDart_injective
    (graph : NumberedThreeColouringGraph) :
    Function.Injective (graphHuntValidPortDart graph) := by
  intro first second heq
  by_contra hne
  have hsep := graphHuntValidPortCorner_notSameVertex
    graph first second hne
  have htargets :
      (graphHuntSignalInitialMap graph).rotationTarget
        (graphHuntValidPortCorner graph first) =
      (graphHuntSignalInitialMap graph).rotationTarget
        (graphHuntValidPortCorner graph second) := by
    rw [graphHuntValidPortCorner_target,
      graphHuntValidPortCorner_target]
    exact heq
  have hcorner :=
    (graphHuntSignalInitialMap graph).rotationTarget_injective
      (huntCellForestCode_isPlanar (Requests graph)).1 htargets
  exact hsep (by
    rw [hcorner])

/-- Every evolving physical target is the published port dart of the
corresponding compact valid-cell label, in source-paid request order. -/
theorem graphHuntFull_joinTargets_eq_validPacket
    (graph : NumberedThreeColouringGraph) :
    (graphHuntSignalInitialMap graph).joinTargets
        (graphHuntFullTypedSites graph) =
      (graphHuntValidPacket graph).map fun pair =>
        (graphHuntValidPortDart graph pair.1,
         graphHuntValidPortDart graph pair.2) := by
  rw [FixedDartMap.joinTargets_eq_initial_of_fresh
    (graphHuntSignalInitialMap graph)
    (huntCellForestCode_isPlanar (Requests graph)).1
    (graphHuntFullTypedSites graph)
    (graphHuntFullInitialPorts_pairwiseVertexSeparated graph).1]
  rw [← graphHuntValidTypedSites_eq_fullTypedSites]
  simp only [graphHuntValidTypedSites, List.map_map,
    Function.comp_def]
  apply List.map_congr_left
  intro pair _
  simp only [graphHuntValidPortCorner_target]

/-- The compact W→N→E→S permutation on exactly the valid cells. -/
noncomputable def graphHuntValidInitialReturn
    (graph : NumberedThreeColouringGraph) :
    Equiv.Perm (HuntValidPort graph) :=
  initialPortReturn.subtypePerm (by
    intro port
    rfl)

/-- The compact finite port permutation after the exact public
south/east/turn packet. -/
noncomputable def graphHuntValidFinalReturn
    (graph : NumberedThreeColouringGraph) :
    Equiv.Perm (HuntValidPort graph) := by
  classical
  exact swapFoldFrom (graphHuntValidInitialReturn graph)
    (graphHuntValidPacket graph)

theorem graphHuntValidInitialReturn_apply
    (graph : NumberedThreeColouringGraph)
    (port : HuntValidPort graph) :
    graphHuntValidInitialReturn graph port =
      validPortNext graph port := by
  apply Subtype.ext
  rfl

/-- The actual forest return embeds the compact initial permutation. -/
theorem graphHuntForestNext_semiconjugacy
    (graph : NumberedThreeColouringGraph)
    (port : HuntValidPort graph) :
    forestNext graph (graphHuntValidPortDart graph port) =
      graphHuntValidPortDart graph
        (graphHuntValidInitialReturn graph port) := by
  rw [graphHuntValidInitialReturn_apply]
  exact graphHuntValidPortDart_next graph port

/-- The final physical first-return permutation embeds the complete
finite compact port permutation. -/
theorem graphHuntFinalNext_semiconjugacy
    (graph : NumberedThreeColouringGraph)
    (port : HuntValidPort graph) :
    swapFoldFrom (forestNext graph)
        ((graphHuntSignalInitialMap graph).joinTargets
          (graphHuntFullTypedSites graph))
        (graphHuntValidPortDart graph port) =
      graphHuntValidPortDart graph
        (graphHuntValidFinalReturn graph port) := by
  classical
  rw [graphHuntFull_joinTargets_eq_validPacket]
  exact swapFoldFrom_map_semiconjugacy
    (graphHuntValidInitialReturn graph) (forestNext graph)
    (graphHuntValidPortDart graph)
    (graphHuntValidPortDart_injective graph)
    (graphHuntForestNext_semiconjugacy graph)
    (graphHuntValidPacket graph) port

/-- The same compact return is the restriction of the raw grid
permutation to actual cells. -/
theorem graphHuntValidFinalReturn_raw
    (graph : NumberedThreeColouringGraph)
    (port : HuntValidPort graph) :
    finalPortReturn graph.vertexCount port.val =
      (graphHuntValidFinalReturn graph port).val := by
  classical
  have hbase (point : HuntValidPort graph) :
      initialPortReturn point.val =
        (graphHuntValidInitialReturn graph point).val := by
    rw [graphHuntValidInitialReturn_apply]
    rfl
  have h := swapFoldFrom_map_semiconjugacy
    (graphHuntValidInitialReturn graph) initialPortReturn
    Subtype.val Subtype.val_injective hbase
    (graphHuntValidPacket graph) port
  rw [graphHuntValidPacket_values] at h
  exact h

/-- Every valid four-side port is in the forest's certified marked set. -/
theorem graphHuntValidPortDart_marked
    (graph : NumberedThreeColouringGraph)
    (port : HuntValidPort graph) :
    graphHuntValidPortDart graph port ∈ forestMarked graph := by
  let index := graphHuntCellFin graph port.val.1 port.property
  let old : Fin (huntMarkedForestData (Requests graph)).code.dartCount :=
    Fin.cast (congrArg MapCode.dartCount
      (huntMarkedForestData_code (Requests graph))).symm
      (graphHuntValidPortDart graph port)
  have hmem : old ∈ (huntMarkedForestData (Requests graph)).marked := by
    exact huntMarkedForestPort_mem (Requests graph) index port.val.2
  refine ⟨old, hmem, ?_⟩
  apply Fin.ext
  rfl

/-- The literal physical packet uses marked rotation targets at
every evolving join stage. -/
theorem graphHuntFullMarkedJoinSchedule
    (graph : NumberedThreeColouringGraph) :
    FixedDartMap.MarkedJoinSchedule
      (graphHuntSignalInitialMap graph) (forestMarked graph)
      (graphHuntFullTypedSites graph) := by
  apply FixedDartMap.markedJoinSchedule_of_fresh
    (graphHuntSignalInitialMap graph)
    (huntCellForestCode_isPlanar (Requests graph)).1
    (forestMarked graph) (graphHuntFullTypedSites graph)
    (graphHuntFullInitialPorts_pairwiseVertexSeparated graph).1
  intro site hsite
  rw [← graphHuntValidTypedSites_eq_fullTypedSites] at hsite
  obtain ⟨pair, hpair, hsiteEq⟩ := List.mem_map.mp hsite
  subst site
  change
    (graphHuntSignalInitialMap graph).rotationTarget
        (graphHuntValidPortCorner graph pair.1) ∈ forestMarked graph ∧
      (graphHuntSignalInitialMap graph).rotationTarget
        (graphHuntValidPortCorner graph pair.2) ∈ forestMarked graph
  rw [graphHuntValidPortCorner_target,
    graphHuntValidPortCorner_target]
  exact ⟨graphHuntValidPortDart_marked graph pair.1,
    graphHuntValidPortDart_marked graph pair.2⟩

/-- The final physical face permutation has the exact marked
first-return obtained by swapping the forest return at each public
south, east, and diagonal-turn target. -/
theorem graphHuntFull_firstReturnOnMarked
    (graph : NumberedThreeColouringGraph) :
    FirstReturnOnMarked
      ((graphHuntFullJoinedMap graph).fixedFacePermutation
        ((graphHuntSignalInitialMap graph).joinFold_wellFormed
          (huntCellForestCode_isPlanar (Requests graph)).1
          (graphHuntFullTypedSites graph)))
      (forestMarked graph)
      (swapFoldFrom (forestNext graph)
        ((graphHuntSignalInitialMap graph).joinTargets
          (graphHuntFullTypedSites graph))) := by
  exact (graphHuntSignalInitialMap graph).joinFold_firstReturnOnMarked
    (huntCellForestCode_isPlanar (Requests graph)).1
    (forestMarked graph) (forestNext graph)
    (forest_firstReturn_fixed graph)
    (graphHuntFullTypedSites graph)
    (graphHuntFullMarkedJoinSchedule graph)

/-- The complete physical grid's ambient face count differs from the
forest face count by exactly the change in its marked port cycles.
All internal cell faces are covered by this equality. -/
theorem graphHuntFull_orbitCount_balance
    (graph : NumberedThreeColouringGraph) :
    orbitCount
        ((graphHuntFullJoinedMap graph).fixedFacePermutation
          ((graphHuntSignalInitialMap graph).joinFold_wellFormed
            (huntCellForestCode_isPlanar (Requests graph)).1
            (graphHuntFullTypedSites graph))) +
      orbitCount (forestNext graph) =
    orbitCount
        ((graphHuntSignalInitialMap graph).fixedFacePermutation
          (huntCellForestCode_isPlanar (Requests graph)).1) +
      orbitCount
        (swapFoldFrom (forestNext graph)
          ((graphHuntSignalInitialMap graph).joinTargets
            (graphHuntFullTypedSites graph))) := by
  exact (graphHuntSignalInitialMap graph).joinFold_orbitCount_balance
    (huntCellForestCode_isPlanar (Requests graph)).1
    (forestMarked graph) (forestNext graph)
    (forest_firstReturn_fixed graph) (forestNext_closed graph)
    (graphHuntFullTypedSites graph)
    (graphHuntFullMarkedJoinSchedule graph)

/-- The physical ambient face count and the finite valid-cell port
cycle count change by exactly the same amount over the complete
source-paid south/east/turn packet. -/
theorem graphHuntFull_compactOrbitBalance
    (graph : NumberedThreeColouringGraph) :
    orbitCount
        ((graphHuntFullJoinedMap graph).fixedFacePermutation
          ((graphHuntSignalInitialMap graph).joinFold_wellFormed
            (huntCellForestCode_isPlanar (Requests graph)).1
            (graphHuntFullTypedSites graph))) +
      orbitCount (graphHuntValidInitialReturn graph) =
    orbitCount
        ((graphHuntSignalInitialMap graph).fixedFacePermutation
          (huntCellForestCode_isPlanar (Requests graph)).1) +
      orbitCount (graphHuntValidFinalReturn graph) := by
  classical
  let state := graphHuntSignalInitialMap graph
  let sites := graphHuntFullTypedSites graph
  have hbalance :
      orbitCount
          (swapFoldFrom
            (state.fixedFacePermutation
              (huntCellForestCode_isPlanar (Requests graph)).1)
            (state.joinTargets sites)) +
        orbitCount (graphHuntValidInitialReturn graph) =
      orbitCount
          (state.fixedFacePermutation
            (huntCellForestCode_isPlanar (Requests graph)).1) +
        orbitCount (graphHuntValidFinalReturn graph) := by
    rw [graphHuntFull_joinTargets_eq_validPacket]
    exact orbitCount_embeddedSwapFold_balance
      (state.fixedFacePermutation
        (huntCellForestCode_isPlanar (Requests graph)).1)
      (forestNext graph) (graphHuntValidInitialReturn graph)
      (forestMarked graph) (graphHuntValidPortDart graph)
      (graphHuntValidPortDart_injective graph)
      (forest_firstReturn_fixed graph) (forestNext_closed graph)
      (graphHuntForestNext_semiconjugacy graph)
      (graphHuntValidPacket graph)
      (by
        intro pair _
        exact ⟨graphHuntValidPortDart_marked graph pair.1,
          graphHuntValidPortDart_marked graph pair.2⟩)
  rw [← state.joinFold_fixedFacePermutation
    (huntCellForestCode_isPlanar (Requests graph)).1 sites] at hbalance
  exact hbalance

end Undec.Core.Holant.Problem
