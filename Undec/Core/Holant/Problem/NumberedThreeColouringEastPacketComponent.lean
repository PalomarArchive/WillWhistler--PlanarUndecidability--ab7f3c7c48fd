module

public import Undec.Core.Holant.Problem.NumberedThreeColouringEastPacketPhysicalCut
public import Undec.Core.Holant.Problem.NumberedThreeColouringSouthPacketComponent

/-!
# The first east joins after the physical south packet

At a minimal-row east request, the source and target columns lie on
opposite sides of a gap cut. The entire south packet and all earlier
east requests keep each join inside one side of that cut. The claim
uses the actual ordered typed source-paid site list, including the
evolving map after the complete south prefix.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.NumberedThreeColouringPhysicalSignalJoinFoldProgram

set_option maxHeartbeats 2000000

open Undec.Core.Holant.Source
open NumberedThreeColouringHalfMatrixSchedule
open NumberedThreeColouringHalfMatrixGlueSchedule
open NumberedThreeColouringPhysicalSignalJoinProgram

local notation:max "southCount" graph:arg =>
  List.length (southJoins (NumberedThreeColouringGraph.vertexCount graph))

local notation:max "eastCount" graph:arg =>
  List.length (eastJoins (NumberedThreeColouringGraph.vertexCount graph))

theorem graphSignalTypedSites_length
    (graph : NumberedThreeColouringGraph) :
    (graphSignalTypedSites graph).length =
      southCount graph + eastCount graph := by
  have h := congrArg List.length (graphSignalTypedSites_values graph)
  simpa only [graphSignalSites, graphSignalRequests,
    List.length_map, List.length_append] using h.symm

theorem typed_east_site_values
    (graph : NumberedThreeColouringGraph)
    (i : Fin (eastCount graph)) :
    let pair := (eastJoins graph.vertexCount)[i.val]
    ((graphSignalTypedSites graph)[southCount graph + i.val]'(by
      have h := graphSignalTypedSites_length graph
      omega)).1.val =
        (graphSignalRequestSite graph (false, pair)).1 ∧
    ((graphSignalTypedSites graph)[southCount graph + i.val]'(by
      have h := graphSignalTypedSites_length graph
      omega)).2.val =
        (graphSignalRequestSite graph (false, pair)).2 := by
  have hval := graphSignalTypedSites_values graph
  have hbound : southCount graph + i.val <
      (graphSignalTypedSites graph).length := by
    rw [graphSignalTypedSites_length]
    omega
  have hindexSites : southCount graph + i.val <
      (graphSignalSites graph).length := by
    simp only [graphSignalSites, graphSignalRequests,
      List.length_map, List.length_append] at *
    omega
  have hnumeric :
      (graphSignalSites graph)[southCount graph + i.val]'hindexSites =
        (((graphSignalTypedSites graph)[southCount graph + i.val]'hbound).1.val,
          ((graphSignalTypedSites graph)[southCount graph + i.val]'hbound).2.val) := by
    have h := congrArg
      (fun sites : List (ℕ × ℕ) => sites[southCount graph + i.val]?) hval
    simpa [List.getElem?_eq_getElem hindexSites,
      List.getElem?_eq_getElem hbound] using h
  have hrequest :
      (graphSignalSites graph)[southCount graph + i.val]'hindexSites =
        graphSignalRequestSite graph
          (false, (eastJoins graph.vertexCount)[i.val]) := by
    simp only [graphSignalSites, graphSignalRequests,
      List.getElem_map]
    rw [List.getElem_append_right (by
      simp only [List.length_map]
      omega)]
    simp
  have h := hnumeric.symm.trans hrequest
  exact Prod.mk.inj h

private theorem typed_south_site_gapCut
    (graph : NumberedThreeColouringGraph)
    (i : Fin (southCount graph)) (gap : ℕ) :
    let pair := (southJoins graph.vertexCount)[i.val]
    let site := (graphSignalTypedSites graph)[i.val]'(by
      have h := graphSignalTypedSites_length graph
      omega)
    (crossingEastColumnGapCut
        (graphHalfMatrixScheduleProgram.run graph) gap site.1 ↔
      eastColumnGapCut gap pair.1) ∧
    (crossingEastColumnGapCut
        (graphHalfMatrixScheduleProgram.run graph) gap site.2 ↔
      eastColumnGapCut gap pair.2) := by
  let pair := (southJoins graph.vertexCount)[i.val]
  let site := (graphSignalTypedSites graph)[i.val]'(by
    have h := graphSignalTypedSites_length graph
    omega)
  have hvalues := typed_south_site_values graph i
  have hsite : (site.1.val, site.2.val) =
      graphSignalRequestSite graph (true, pair) :=
    Prod.ext hvalues.1 hvalues.2
  have hrequest : pair ∈ southJoins graph.vertexCount :=
    List.getElem_mem _
  exact southRequest_site_eastColumnGapCut graph pair.1 pair.2
    hrequest site hsite gap

private theorem typed_east_site_gapCut
    (graph : NumberedThreeColouringGraph)
    (i : Fin (eastCount graph)) (gap : ℕ) :
    let pair := (eastJoins graph.vertexCount)[i.val]
    let site := (graphSignalTypedSites graph)[southCount graph + i.val]'(by
      have h := graphSignalTypedSites_length graph
      omega)
    (crossingEastColumnGapCut
        (graphHalfMatrixScheduleProgram.run graph) gap site.1 ↔
      eastColumnGapCut gap pair.1) ∧
    (crossingEastColumnGapCut
        (graphHalfMatrixScheduleProgram.run graph) gap site.2 ↔
      eastColumnGapCut gap pair.2) := by
  let pair := (eastJoins graph.vertexCount)[i.val]
  let site := (graphSignalTypedSites graph)[southCount graph + i.val]'(by
    have h := graphSignalTypedSites_length graph
    omega)
  have hvalues := typed_east_site_values graph i
  have hsite : (site.1.val, site.2.val) =
      graphSignalRequestSite graph (false, pair) :=
    Prod.ext hvalues.1 hvalues.2
  have hrequest : pair ∈ eastJoins graph.vertexCount :=
    List.getElem_mem _
  exact eastRequest_site_eastColumnGapCut graph pair.1 pair.2
    hrequest site hsite gap

/-- The first east join across a column gap remains a cross-component
join even after all south joins and all earlier east joins. The
minimal-row condition is exact: later east joins in the same gap may
close cycles and require a separate same-face certificate. -/
theorem graphEastFirstSignal_pointwiseCrossComponent
    (graph : NumberedThreeColouringGraph)
    (i : Fin (eastCount graph))
    (hminimal : (eastJoins graph.vertexCount)[i.val].1.1 =
      (eastJoins graph.vertexCount)[i.val].1.2 + 2) :
    let state := graphSignalInitialMap graph
    let current := state.joinFold
      ((graphSignalTypedSites graph).take (southCount graph + i.val))
    let site :=
      (graphSignalTypedSites graph)[southCount graph + i.val]'(by
        have h := graphSignalTypedSites_length graph
        omega)
    ¬(current.val.componentPermutationSystem
      (state.joinFold_wellFormed
        (literalCellForestCode_wellFormed
          (graphHalfMatrixScheduleProgram.run graph))
        ((graphSignalTypedSites graph).take (southCount graph + i.val)))).Connected
          (current.val.rotation
            (Fin.cast current.property.symm site.1))
          (current.val.rotation
            (Fin.cast current.property.symm site.2)) := by
  let requests := graphHalfMatrixScheduleProgram.run graph
  let state := graphSignalInitialMap graph
  let typed := graphSignalTypedSites graph
  let pair := (eastJoins graph.vertexCount)[i.val]
  let gap := pair.1.2
  let index := southCount graph + i.val
  have hbound : index < typed.length := by
    have h := graphSignalTypedSites_length graph
    dsimp only [index, typed]
    omega
  let site := typed[index]'hbound
  let predicate := crossingEastColumnGapCut requests gap
  let priorSites := typed.take index
  let current := state.joinFold priorSites
  have hrotation : ∀ dart,
      predicate (state.rotationTarget dart) ↔ predicate dart := by
    intro dart
    exact crossingEastColumnGapCut_rotation requests gap dart
  have hpairing : ∀ dart,
      predicate (state.pairingTarget dart) ↔ predicate dart := by
    intro dart
    exact crossingEastColumnGapCut_pairing requests gap dart
  have hprior : ∀ item ∈ priorSites,
      predicate item.1 ↔ predicate item.2 := by
    intro item hitem
    obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp hitem
    have hjlt : j < index := by
      have htake : priorSites.length = min index typed.length :=
        List.length_take
      omega
    have hjTyped : j < typed.length := by omega
    have hitemEq : typed[j] = item := by
      simpa only [priorSites, List.getElem_take] using heq
    subst item
    by_cases hjsouth : j < southCount graph
    · let previousIndex : Fin (southCount graph) := ⟨j, hjsouth⟩
      let previous := (southJoins graph.vertexCount)[previousIndex.val]
      have hcut := typed_south_site_gapCut graph previousIndex gap
      have hpair : previous.2 = south previous.1 :=
        southJoins_second_eq_south graph.vertexCount previous
          (List.getElem_mem _)
      have hsame : eastColumnGapCut gap previous.1 ↔
          eastColumnGapCut gap previous.2 := by
        rw [hpair]
        exact eastColumnGapCut_south gap previous.1
      simpa only [priorSites, List.getElem_take] using
        hcut.1.trans (hsame.trans hcut.2.symm)
    · let k := j - southCount graph
      have hkEast : k < eastCount graph := by
        have h := graphSignalTypedSites_length graph
        omega
      have hkBefore : k < i.val := by
        dsimp only [index, k] at hjlt ⊢
        omega
      have hjEq : j = southCount graph + k := by
        dsimp only [k]
        omega
      let previousIndex : Fin (eastCount graph) := ⟨k, hkEast⟩
      let previous := (eastJoins graph.vertexCount)[previousIndex.val]
      have hcolumn : previous.1.2 < gap :=
        eastJoins_earlier_column_lt_of_minimal graph.vertexCount
          previousIndex i hkBefore hminimal
      have hcut := typed_east_site_gapCut graph previousIndex gap
      have hpair : previous.2 = east previous.1 :=
        eastJoins_second_eq_east graph.vertexCount previous
          (List.getElem_mem _)
      have hsame : eastColumnGapCut gap previous.1 ↔
          eastColumnGapCut gap previous.2 := by
        rw [hpair]
        exact eastColumnGapCut_east_of_lt gap previous.1 hcolumn
      simpa only [priorSites, List.getElem_take, hjEq] using
        hcut.1.trans (hsame.trans hcut.2.symm)
  have hcurrent := state.joinFold_preserves_predicate
    predicate hrotation hpairing priorSites hprior
  have hcut := typed_east_site_gapCut graph i gap
  have hpair : pair.2 = east pair.1 :=
    eastJoins_second_eq_east graph.vertexCount pair
      (List.getElem_mem _)
  have hcross : eastColumnGapCut gap pair.1 ∧
      ¬eastColumnGapCut gap pair.2 := by
    rw [hpair]
    exact eastColumnGapCut_crosses pair.1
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

end Undec.Core.Holant.Problem.NumberedThreeColouringPhysicalSignalJoinFoldProgram
