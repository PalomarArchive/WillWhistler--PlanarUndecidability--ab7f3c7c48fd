module

public import Undec.Core.Holant.Problem.NumberedThreeColouringSouthJoinPhysicalCut

/-!
# Evolving component separation of the ordered south packet

The row-major south packet is a forest on crossing blocks. A column
cut for the current south request is constant across every preceding
south join, so its two physical signal corners remain in distinct
components of the evolving fixed-dart map.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.NumberedThreeColouringPhysicalSignalJoinFoldProgram

set_option maxHeartbeats 2000000

open Undec.Core.Holant.Source
open NumberedThreeColouringHalfMatrixSchedule
open NumberedThreeColouringHalfMatrixGlueSchedule
open NumberedThreeColouringPhysicalSignalJoinProgram

local notation:max "southLength" graph:arg =>
  List.length (southJoins (NumberedThreeColouringGraph.vertexCount graph))

private theorem southLength_le_typed
    (graph : NumberedThreeColouringGraph) :
    southLength graph ≤ (graphSignalTypedSites graph).length := by
  have hlen := congrArg List.length (graphSignalTypedSites_values graph)
  simp only [graphSignalSites, graphSignalRequests,
    List.length_map, List.length_append] at hlen
  omega

theorem typed_south_site_values
    (graph : NumberedThreeColouringGraph)
    (i : Fin (southLength graph)) :
    let pair := (southJoins graph.vertexCount)[i.val]
    ((graphSignalTypedSites graph)[i.val]'(by
      have h := southLength_le_typed graph
      omega)).1.val =
        (graphSignalRequestSite graph (true, pair)).1 ∧
    ((graphSignalTypedSites graph)[i.val]'(by
      have h := southLength_le_typed graph
      omega)).2.val =
        (graphSignalRequestSite graph (true, pair)).2 := by
  have hval := graphSignalTypedSites_values graph
  have hbound : i.val < (graphSignalTypedSites graph).length := by
    have h := southLength_le_typed graph
    omega
  have hindexSouth : i.val < (southJoins graph.vertexCount).length :=
    i.isLt
  have hindexSites : i.val < (graphSignalSites graph).length := by
    simp only [graphSignalSites, graphSignalRequests,
      List.length_map, List.length_append]
    omega
  have hnumeric :
      (graphSignalSites graph)[i.val]'hindexSites =
        (((graphSignalTypedSites graph)[i.val]'hbound).1.val,
          ((graphSignalTypedSites graph)[i.val]'hbound).2.val) := by
    have h := congrArg (fun sites : List (ℕ × ℕ) => sites[i.val]?) hval
    simpa [List.getElem?_eq_getElem hindexSites,
      List.getElem?_eq_getElem hbound] using h
  have hrequest :
      (graphSignalSites graph)[i.val]'hindexSites =
        graphSignalRequestSite graph
          (true, (southJoins graph.vertexCount)[i.val]) := by
    simp [graphSignalSites, graphSignalRequests,
      List.getElem_append_left, hindexSouth]
  have h := hnumeric.symm.trans hrequest
  exact Prod.mk.inj h

private theorem typed_south_site_columnCut
    (graph : NumberedThreeColouringGraph)
    (i : Fin (southLength graph)) (column row : ℕ) :
    let pair := (southJoins graph.vertexCount)[i.val]
    let site := (graphSignalTypedSites graph)[i.val]'(by
      have h := southLength_le_typed graph
      omega)
    (crossingSouthColumnCut
        (graphHalfMatrixScheduleProgram.run graph) column row site.1 ↔
      southColumnCut column row pair.1) ∧
    (crossingSouthColumnCut
        (graphHalfMatrixScheduleProgram.run graph) column row site.2 ↔
      southColumnCut column row pair.2) := by
  let pair := (southJoins graph.vertexCount)[i.val]
  let site := (graphSignalTypedSites graph)[i.val]'(by
    have h := southLength_le_typed graph
    omega)
  have hvalues := typed_south_site_values graph i
  have hsite : (site.1.val, site.2.val) =
      graphSignalRequestSite graph (true, pair) := by
    exact Prod.ext hvalues.1 hvalues.2
  have hrequest : pair ∈ southJoins graph.vertexCount :=
    List.getElem_mem _
  exact ⟨southRequest_site_columnCut graph pair.1 pair.2
      hrequest site hsite column row,
    southRequest_site_columnCut_second graph pair.1 pair.2
      hrequest site hsite column row⟩

/-- Each south request joins two different components of the map
obtained after all preceding south requests. This is the evolving
physical component theorem; east joins are intentionally absent from
the prefix. -/
theorem graphSouthSignalTypedSites_pointwiseCrossComponent
    (graph : NumberedThreeColouringGraph)
    (i : Fin (southLength graph)) :
    let state := graphSignalInitialMap graph
    let current := state.joinFold
      ((graphSignalTypedSites graph).take i.val)
    let site := (graphSignalTypedSites graph)[i.val]'(by
      have h := southLength_le_typed graph
      omega)
    ¬(current.val.componentPermutationSystem
      (state.joinFold_wellFormed
        (literalCellForestCode_wellFormed
          (graphHalfMatrixScheduleProgram.run graph))
        ((graphSignalTypedSites graph).take i.val))).Connected
          (current.val.rotation
            (Fin.cast current.property.symm site.1))
          (current.val.rotation
            (Fin.cast current.property.symm site.2)) := by
  let requests := graphHalfMatrixScheduleProgram.run graph
  let state := graphSignalInitialMap graph
  let typed := graphSignalTypedSites graph
  let pair := (southJoins graph.vertexCount)[i.val]
  have hbound : i.val < typed.length := by
    have h := southLength_le_typed graph
    simpa only [typed] using (lt_of_lt_of_le i.isLt h)
  let site := typed[i.val]'hbound
  let predicate := crossingSouthColumnCut requests pair.1.2 pair.1.1
  let priorSites := typed.take i.val
  let current := state.joinFold priorSites
  have hrotation : ∀ dart,
      predicate (state.rotationTarget dart) ↔ predicate dart := by
    intro dart
    exact crossingSouthColumnCut_rotation requests
      pair.1.2 pair.1.1 dart
  have hpairing : ∀ dart,
      predicate (state.pairingTarget dart) ↔ predicate dart := by
    intro dart
    exact crossingSouthColumnCut_pairing requests
      pair.1.2 pair.1.1 dart
  have hprior : ∀ item ∈ priorSites,
      predicate item.1 ↔ predicate item.2 := by
    intro item hitem
    obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp hitem
    have hjlt : j < i.val := by
      have htake : priorSites.length = min i.val typed.length :=
        List.length_take
      omega
    have hjSouth : j < southLength graph := by omega
    have hjTyped : j < typed.length := by
      have h := southLength_le_typed graph
      omega
    have hitemEq : typed[j] = item := by
      simpa only [priorSites, List.getElem_take] using heq
    subst item
    let previousIndex : Fin (southLength graph) := ⟨j, hjSouth⟩
    have horder := southJoins_earlier_same_columnCut
      graph.vertexCount previousIndex i hjlt
    have hcut := typed_south_site_columnCut graph previousIndex
      pair.1.2 pair.1.1
    simpa only [priorSites, List.getElem_take] using
      hcut.1.trans (horder.trans hcut.2.symm)
  have hcurrent := state.joinFold_preserves_predicate
    predicate hrotation hpairing priorSites hprior
  have hcut := typed_south_site_columnCut graph i
    pair.1.2 pair.1.1
  have hcross := southJoins_current_crosses_columnCut
    graph.vertexCount i
  have hfirst : predicate site.1 := hcut.1.mpr hcross.1
  have hsecond : ¬predicate site.2 := by
    intro h
    exact hcross.2 (hcut.2.mp h)
  have hfirstTarget : predicate (current.rotationTarget site.1) :=
    (hcurrent.1 site.1).mpr hfirst
  have hsecondTarget : ¬predicate (current.rotationTarget site.2) := by
    intro h
    exact hsecond ((hcurrent.1 site.2).mp h)
  have hseparate := current.notConnected_of_predicate
    (state.joinFold_wellFormed
      (literalCellForestCode_wellFormed requests) priorSites)
    predicate hcurrent.1 hcurrent.2
      (current.rotationTarget site.1)
      (current.rotationTarget site.2)
      hfirstTarget hsecondTarget
  simpa [current, FixedDartMap.rotationTarget] using hseparate

/-- The complete ordered south packet is a cross-component corner-join
schedule on the literal physical initial forest. -/
theorem graphSouthSignalTypedSites_crossComponentSchedule
    (graph : NumberedThreeColouringGraph) :
    (graphSignalInitialMap graph).CrossComponentJoinSchedule
      (literalCellForestCode_wellFormed
        (graphHalfMatrixScheduleProgram.run graph))
      ((graphSignalTypedSites graph).take (southLength graph)) := by
  let typed := graphSignalTypedSites graph
  have hle : southLength graph ≤ typed.length :=
    southLength_le_typed graph
  have hlength : (typed.take (southLength graph)).length =
      southLength graph := by
    simp only [List.length_take, Nat.min_eq_left hle]
  apply FixedDartMap.crossComponentJoinSchedule_of_pointwise
    (graphSignalInitialMap graph)
    (literalCellForestCode_wellFormed
      (graphHalfMatrixScheduleProgram.run graph))
  intro i
  have hi : i.val < southLength graph := by
    simpa only [typed, hlength] using i.isLt
  have hpoint := graphSouthSignalTypedSites_pointwiseCrossComponent
    graph ⟨i.val, hi⟩
  have htake : (typed.take (southLength graph)).take i.val =
      typed.take i.val := by
    rw [List.take_take, Nat.min_eq_left hi.le]
  rw [htake]
  simpa only [List.getElem_take] using hpoint

end Undec.Core.Holant.Problem.NumberedThreeColouringPhysicalSignalJoinFoldProgram
