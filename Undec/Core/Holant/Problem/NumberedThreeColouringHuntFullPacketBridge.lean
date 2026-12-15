module

public import Undec.Core.Holant.Problem.NumberedThreeColouringHuntFullJoinFoldProgram
public import Undec.Core.Holant.Problem.NumberedThreeColouringHuntPortPacket
public import Undec.Core.Holant.Problem.NumberedThreeColouringHuntForestVertexOrbit
public import Undec.Core.Holant.Problem.NumberedThreeColouringPhysicalSignalJoinFoldColour
public import Undec.Core.Holant.Source.MapFiniteCornerJoinFreshVertex

/-!
# Compact ports and the literal physical Hunt join sites

The compact four-port packet and the source-paid numeric writer have
the same south/east/diagonal-turn order. This bridge records their
literal site correspondence before using the packet's freshness to
certify physical vertex-orbit separation.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open NumberedThreeColouringHuntCellTablesProgram
open NumberedThreeColouringHuntPortPacket
open NumberedThreeColouringPhysicalSignalJoinFoldProgram
open NumberedThreeColouringPhysicalSignalJoinFoldColour
open NumberedThreeColouringHalfMatrixGlueSchedule
open NumberedThreeColouringHalfMatrixSchedule

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

/-- The two numeric forest corners for a compact packet entry. -/
noncomputable def graphHuntPacketNumericSite
    (graph : NumberedThreeColouringGraph)
    (pair : Port × Port) : ℕ × ℕ :=
  if pair.1.2 = (3 : Fin 4) then
    graphHuntSignalSite graph (true, (pair.1.1, pair.2.1))
  else if pair.1.2 = (2 : Fin 4) then
    graphHuntSignalSite graph (false, (pair.1.1, pair.2.1))
  else
    graphHuntDiagonalTurnSite graph (pair.1.1, pair.2.1)

/-- The complete source-paid list of physical corner numbers is the
pointwise image of the compact packet in precisely the same order. -/
theorem graphHuntFullSites_eq_packetMap
    (graph : NumberedThreeColouringGraph) :
    graphHuntFullSites graph =
      (fullPacket graph.vertexCount).map
        (graphHuntPacketNumericSite graph) := by
  simp [graphHuntFullSites, graphHuntSignalSites,
    graphHuntDiagonalTurnSites, graphSignalRequests,
    fullPacket, southPacket, eastPacket, turnPacket,
    graphHuntPacketNumericSite, List.map_append,
    List.map_map, Function.comp_def]

/-- Both cell coordinates of every compact request are real cells of
the checked lower-triangular schedule. -/
theorem graphHuntPacket_cells_mem
    (graph : NumberedThreeColouringGraph)
    (pair : Port × Port)
    (hpair : pair ∈ fullPacket graph.vertexCount) :
    pair.1.1 ∈ halfMatrixCells graph.vertexCount ∧
      pair.2.1 ∈ halfMatrixCells graph.vertexCount := by
  simp only [fullPacket, List.mem_append] at hpair
  rcases hpair with hsignal | hturn
  · rcases hsignal with hsouth | heast
    · obtain ⟨request, hrequest, rfl⟩ := List.mem_map.mp hsouth
      exact graphHuntSignalRequest_cells_mem graph
        (true, request) (by
          simp [graphSignalRequests, hrequest])
    · obtain ⟨request, hrequest, rfl⟩ := List.mem_map.mp heast
      exact graphHuntSignalRequest_cells_mem graph
        (false, request) (by
          simp [graphSignalRequests, hrequest])
  · obtain ⟨request, hrequest, rfl⟩ := List.mem_map.mp hturn
    exact diagonalTurn_cells_mem graph request hrequest

/-- One compact packet entry selects exactly the typed predecessor
corner of each of its two side labels. -/
theorem graphHuntPacketNumericSite_eq_forestCorners
    (graph : NumberedThreeColouringGraph)
    (pair : Port × Port)
    (hpair : pair ∈ fullPacket graph.vertexCount) :
    let requests := graphHalfMatrixScheduleProgram.run graph
    let first := graphHuntCellFin graph pair.1.1
      (graphHuntPacket_cells_mem graph pair hpair).1
    let second := graphHuntCellFin graph pair.2.1
      (graphHuntPacket_cells_mem graph pair hpair).2
    graphHuntPacketNumericSite graph pair =
      ((huntCellForestCorner requests first pair.1.2).val,
       (huntCellForestCorner requests second pair.2.2).val) := by
  simp only [fullPacket, List.mem_append] at hpair
  rcases hpair with hsignal | hturn
  · rcases hsignal with hsouth | heast
    · obtain ⟨request, hrequest, rfl⟩ := List.mem_map.mp hsouth
      have hcells := graphHuntSignalRequest_cells_mem graph
        (true, request) (by simp [graphSignalRequests, hrequest])
      simpa [graphHuntPacketNumericSite] using
        graphHuntSignalSite_eq_forestCorners graph
          (true, request) hcells.1 hcells.2
    · obtain ⟨request, hrequest, rfl⟩ := List.mem_map.mp heast
      have hcells := graphHuntSignalRequest_cells_mem graph
        (false, request) (by simp [graphSignalRequests, hrequest])
      simpa [graphHuntPacketNumericSite] using
        graphHuntSignalSite_eq_forestCorners graph
          (false, request) hcells.1 hcells.2
  · obtain ⟨request, hrequest, rfl⟩ := List.mem_map.mp hturn
    have hcells := diagonalTurn_cells_mem graph request hrequest
    simpa [graphHuntPacketNumericSite] using
      graphHuntDiagonalTurnSite_eq_forestCorners graph request
        hcells.1 hcells.2

/-- Compact labels restricted to actual lower-triangular cells. -/
def HuntValidPort (graph : NumberedThreeColouringGraph) :=
  {port : Port // port.1 ∈ halfMatrixCells graph.vertexCount}

/-- The exact packet with the cell-validity proofs attached once. -/
noncomputable def graphHuntValidPacket
    (graph : NumberedThreeColouringGraph) :
    List (HuntValidPort graph × HuntValidPort graph) :=
  (fullPacket graph.vertexCount).attach.map fun ⟨pair, hpair⟩ =>
    (⟨pair.1, (graphHuntPacket_cells_mem graph pair hpair).1⟩,
     ⟨pair.2, (graphHuntPacket_cells_mem graph pair hpair).2⟩)

theorem graphHuntValidPacket_values
    (graph : NumberedThreeColouringGraph) :
    (graphHuntValidPacket graph).map
        (fun pair => (pair.1.val, pair.2.val)) =
      fullPacket graph.vertexCount := by
  simp [graphHuntValidPacket, List.map_map,
    Function.comp_def, List.attach_map_subtype_val]

/-- A valid compact side label is the literal predecessor corner of
its variable-size physical cell block. -/
noncomputable def graphHuntValidPortCorner
    (graph : NumberedThreeColouringGraph)
    (port : HuntValidPort graph) :
    Fin (huntCellForestCode
      (graphHalfMatrixScheduleProgram.run graph)).dartCount :=
  huntCellForestCorner (graphHalfMatrixScheduleProgram.run graph)
    (graphHuntCellFin graph port.val.1 port.property) port.val.2

/-- The rotation target of a valid predecessor corner is the
corresponding boundary port dart in the same numbered block. -/
noncomputable def graphHuntValidPortDart
    (graph : NumberedThreeColouringGraph)
    (port : HuntValidPort graph) :
    Fin (huntCellForestCode
      (graphHalfMatrixScheduleProgram.run graph)).dartCount :=
  huntCellForestPort (graphHalfMatrixScheduleProgram.run graph)
    (graphHuntCellFin graph port.val.1 port.property) port.val.2

theorem graphHuntValidPortCorner_target
    (graph : NumberedThreeColouringGraph)
    (port : HuntValidPort graph) :
    (graphHuntSignalInitialMap graph).rotationTarget
        (graphHuntValidPortCorner graph port) =
      graphHuntValidPortDart graph port := by
  change (huntCellForestCode
    (graphHalfMatrixScheduleProgram.run graph)).rotation
      (huntCellForestCorner
        (graphHalfMatrixScheduleProgram.run graph)
        (graphHuntCellFin graph port.val.1 port.property)
        port.val.2) = _
  exact huntCellForestCorner_target
    (graphHalfMatrixScheduleProgram.run graph)
    (graphHuntCellFin graph port.val.1 port.property)
    port.val.2

noncomputable def graphHuntValidTypedSites
    (graph : NumberedThreeColouringGraph) :
    List (Fin (huntCellForestCode
        (graphHalfMatrixScheduleProgram.run graph)).dartCount ×
      Fin (huntCellForestCode
        (graphHalfMatrixScheduleProgram.run graph)).dartCount) :=
  (graphHuntValidPacket graph).map fun pair =>
    (graphHuntValidPortCorner graph pair.1,
     graphHuntValidPortCorner graph pair.2)

theorem graphHuntValidTypedSites_values
    (graph : NumberedThreeColouringGraph) :
    (graphHuntValidTypedSites graph).map
        (fun site => (site.1.val, site.2.val)) =
      graphHuntFullSites graph := by
  rw [graphHuntFullSites_eq_packetMap]
  simp only [graphHuntValidTypedSites, graphHuntValidPacket,
    List.map_map, Function.comp_def]
  conv_rhs => rw [← List.attach_map_subtype_val
    (fullPacket graph.vertexCount)]
  rw [List.map_map]
  apply List.map_congr_left
  intro attached _
  rcases attached with ⟨pair, hpair⟩
  exact (graphHuntPacketNumericSite_eq_forestCorners
    graph pair hpair).symm

/-- The typed sites used by the public compiler are precisely the
physical corners indexed by the compact packet. -/
theorem graphHuntValidTypedSites_eq_fullTypedSites
    (graph : NumberedThreeColouringGraph) :
    graphHuntValidTypedSites graph =
      graphHuntFullTypedSites graph := by
  have hinj : Function.Injective
      (fun site : Fin (huntCellForestCode
          (graphHalfMatrixScheduleProgram.run graph)).dartCount ×
        Fin (huntCellForestCode
          (graphHalfMatrixScheduleProgram.run graph)).dartCount =>
          (site.1.val, site.2.val)) := by
    intro first second heq
    exact Prod.ext (Fin.ext (congrArg Prod.fst heq))
      (Fin.ext (congrArg Prod.snd heq))
  apply (List.map_injective_iff.mpr hinj)
  exact (graphHuntValidTypedSites_values graph).trans
    (graphHuntFullTypedSites_values graph)

private noncomputable def graphHuntValidEndpoints
    (graph : NumberedThreeColouringGraph) :
    List (HuntValidPort graph) :=
  (graphHuntValidPacket graph).flatMap fun pair => [pair.1, pair.2]

private theorem graphHuntValidEndpoints_values
    (graph : NumberedThreeColouringGraph) :
    (graphHuntValidEndpoints graph).map Subtype.val =
      (fullPacket graph.vertexCount).flatMap
        (fun pair => [pair.1, pair.2]) := by
  simp only [graphHuntValidEndpoints, graphHuntValidPacket,
    List.flatMap_map]
  conv_rhs => rw [← List.attach_map_subtype_val
    (fullPacket graph.vertexCount)]
  simp only [List.flatMap_map]
  generalize (fullPacket graph.vertexCount).attach = entries
  induction entries with
  | nil => rfl
  | cons entry rest ih =>
      change ([(entry.val).1, (entry.val).2] ++
          List.map Subtype.val
            (List.flatMap (fun a =>
              [⟨a.val.1, (graphHuntPacket_cells_mem
                graph a.val a.property).1⟩,
               ⟨a.val.2, (graphHuntPacket_cells_mem
                graph a.val a.property).2⟩]) rest)) =
        [(entry.val).1, (entry.val).2] ++
          List.flatMap (fun a => [a.val.1, a.val.2]) rest
      exact congrArg (fun values =>
        [(entry.val).1, (entry.val).2] ++ values) ih

private theorem graphHuntValidEndpoints_nodup
    (graph : NumberedThreeColouringGraph) :
    (graphHuntValidEndpoints graph).Nodup :=
  List.Nodup.of_map Subtype.val (by
    rw [graphHuntValidEndpoints_values]
    exact fullPacket_endpoints_nodup graph.vertexCount)

/-- Distinct compact cell-side labels have distinct vertices in the
actual initial forest, with the cell coordinate recovered through its
source-paid schedule index. -/
theorem graphHuntValidPortCorner_notSameVertex
    (graph : NumberedThreeColouringGraph)
    (first second : HuntValidPort graph)
    (hne : first ≠ second) :
    ¬ ((huntCellForestCode
        (graphHalfMatrixScheduleProgram.run graph)).rotationPermutation
          (huntCellForestCode_isPlanar
            (graphHalfMatrixScheduleProgram.run graph)).1).SameCycle
        (graphHuntValidPortCorner graph first)
        (graphHuntValidPortCorner graph second) := by
  let firstIndex := graphHuntCellFin graph first.val.1 first.property
  let secondIndex := graphHuntCellFin graph second.val.1 second.property
  have hlabels : (firstIndex, first.val.2) ≠
      (secondIndex, second.val.2) := by
    intro heq
    have hindex : firstIndex = secondIndex :=
      congrArg Prod.fst heq
    have hside : first.val.2 = second.val.2 :=
      congrArg (fun pair : Fin (graphHalfMatrixScheduleProgram.run graph).length ×
        Fin 4 => pair.2) heq
    have hcell : first.val.1 = second.val.1 := by
      calc
        first.val.1 =
            (graphHalfMatrixScheduleProgram.run graph)[firstIndex.val].1 :=
          (graphHuntCellFin_coordinate graph first.val.1
            first.property).symm
        _ = (graphHalfMatrixScheduleProgram.run graph)[
            secondIndex.val].1 :=
          congrArg (fun index : Fin (graphHalfMatrixScheduleProgram.run graph).length =>
            (graphHalfMatrixScheduleProgram.run graph)[index.val].1) hindex
        _ = second.val.1 :=
          graphHuntCellFin_coordinate graph second.val.1
            second.property
    exact hne (Subtype.ext (Prod.ext hcell hside))
  exact huntForestCorner_notSameVertex_of_ne
    (graphHalfMatrixScheduleProgram.run graph)
    firstIndex secondIndex first.val.2 second.val.2 hlabels

private theorem joinEndpoints_map_pair
    {α : Type*} {n : ℕ} (f : α → Fin n)
    (packet : List (α × α)) :
    FixedDartMap.joinEndpoints
        (packet.map fun pair => (f pair.1, f pair.2)) =
      (packet.flatMap fun pair => [pair.1, pair.2]).map f := by
  induction packet with
  | nil => rfl
  | cons pair rest ih =>
      change [f pair.1, f pair.2] ++
          FixedDartMap.joinEndpoints
            (rest.map fun item => (f item.1, f item.2)) =
        [f pair.1, f pair.2] ++
          (rest.flatMap fun item => [item.1, item.2]).map f
      exact congrArg (fun values =>
        [f pair.1, f pair.2] ++ values) ih

private theorem graphHuntValidTypedSites_endpoints
    (graph : NumberedThreeColouringGraph) :
    FixedDartMap.joinEndpoints (graphHuntValidTypedSites graph) =
      (graphHuntValidEndpoints graph).map
        (graphHuntValidPortCorner graph) := by
  exact joinEndpoints_map_pair (graphHuntValidPortCorner graph)
    (graphHuntValidPacket graph)

/-- The exact physical full-join endpoints are pairwise distinct
initial vertex orbits. This is stronger than numeric site freshness:
it rules out two different corners of the same cell sharing a vertex. -/
theorem graphHuntFullInitialPorts_pairwiseVertexSeparated
    (graph : NumberedThreeColouringGraph) :
    (graphHuntSignalInitialMap graph).PairwiseVertexSeparated
      (huntCellForestCode_isPlanar
        (graphHalfMatrixScheduleProgram.run graph)).1
      (FixedDartMap.joinEndpoints (graphHuntFullTypedSites graph)) := by
  rw [← graphHuntValidTypedSites_eq_fullTypedSites]
  rw [graphHuntValidTypedSites_endpoints]
  have hinj : Function.Injective
      (graphHuntValidPortCorner graph) := by
    intro first second heq
    by_contra hne
    have hsep := graphHuntValidPortCorner_notSameVertex
      graph first second hne
    exact hsep (by
      rw [heq])
  have hnodup : ((graphHuntValidEndpoints graph).map
      (graphHuntValidPortCorner graph)).Nodup :=
    (graphHuntValidEndpoints_nodup graph).map hinj
  refine ⟨hnodup, ?_⟩
  intro first hfirst second hsecond hne
  obtain ⟨firstPort, _, rfl⟩ := List.mem_map.mp hfirst
  obtain ⟨secondPort, _, rfl⟩ := List.mem_map.mp hsecond
  have hports : firstPort ≠ secondPort := by
    intro heq
    subst secondPort
    exact hne rfl
  exact graphHuntValidPortCorner_notSameVertex
    graph firstPort secondPort hports

/-- Every south/east/diagonal-turn join in the public Hunt writer
identifies two distinct *current* vertices. -/
theorem graphHuntFullDistinctVertexJoinSchedule
    (graph : NumberedThreeColouringGraph) :
    (graphHuntSignalInitialMap graph).DistinctVertexJoinSchedule
      (huntCellForestCode_isPlanar
        (graphHalfMatrixScheduleProgram.run graph)).1
      (graphHuntFullTypedSites graph) :=
  (graphHuntSignalInitialMap graph)
    |>.distinctVertexJoinSchedule_of_pairwiseVertexSeparated
      (huntCellForestCode_isPlanar
        (graphHalfMatrixScheduleProgram.run graph)).1
      (graphHuntFullTypedSites graph)
      (graphHuntFullInitialPorts_pairwiseVertexSeparated graph)

private theorem signalJoinOrbitSeparated_of_distinctVertexSchedule
    {n : ℕ} (state : FixedDartMap n)
    (hwell : state.val.WellFormed)
    (sites : List (Fin n × Fin n))
    (hseparate : state.DistinctVertexJoinSchedule hwell sites) :
    SignalJoinOrbitSeparated state sites := by
  induction sites generalizing state with
  | nil => trivial
  | cons site rest ih =>
      exact ⟨hwell, hseparate.1,
        ih (state.join site)
          (state.join_wellFormed hwell site) hseparate.2⟩

/-- The full literal Hunt south/east/turn writer satisfies the
successive vertex-orbit hypothesis used by its physical colouring law. -/
theorem graphHuntFullJoinOrbitGeometry
    (graph : NumberedThreeColouringGraph) :
    SignalJoinOrbitSeparated
      (graphHuntSignalInitialMap graph)
      (graphHuntFullTypedSites graph) :=
  signalJoinOrbitSeparated_of_distinctVertexSchedule
    (graphHuntSignalInitialMap graph)
    (huntCellForestCode_isPlanar
      (graphHalfMatrixScheduleProgram.run graph)).1
    (graphHuntFullTypedSites graph)
    (graphHuntFullDistinctVertexJoinSchedule graph)

/-- Every physical corner pair is paired with its compact `(cell,
side)` labels, in exactly the public join order. -/
noncomputable def graphHuntLabeledPacket
    (graph : NumberedThreeColouringGraph) :
    List ((Fin (huntCellForestCode
        (graphHalfMatrixScheduleProgram.run graph)).dartCount ×
      Fin (huntCellForestCode
        (graphHalfMatrixScheduleProgram.run graph)).dartCount) ×
      (Port × Port)) :=
  (graphHuntValidPacket graph).map fun pair =>
    ((graphHuntValidPortCorner graph pair.1,
      graphHuntValidPortCorner graph pair.2),
     (pair.1.val, pair.2.val))

theorem graphHuntLabeledPacket_physical
    (graph : NumberedThreeColouringGraph) :
    (graphHuntLabeledPacket graph).map Prod.fst =
      graphHuntFullTypedSites graph := by
  simp only [graphHuntLabeledPacket, List.map_map,
    Function.comp_def]
  change graphHuntValidTypedSites graph = _
  exact graphHuntValidTypedSites_eq_fullTypedSites graph

theorem graphHuntLabeledPacket_compact
    (graph : NumberedThreeColouringGraph) :
    (graphHuntLabeledPacket graph).map Prod.snd =
      fullPacket graph.vertexCount := by
  simp only [graphHuntLabeledPacket, List.map_map,
    Function.comp_def]
  change (graphHuntValidPacket graph).map
      (fun pair => (pair.1.val, pair.2.val)) = _
  exact graphHuntValidPacket_values graph

end Undec.Core.Holant.Problem
