module

public import Undec.Core.Holant.Problem.NumberedThreeColouringPhysicalSignalJoinProgram
public import Undec.Core.Holant.Problem.PlanarPottsDisjointSumListComponents
public import Mathlib.Tactic

/-!
# First physical signal join between distinct initial components

Every checked south/east request selects signal darts in two different
740-dart crossing blocks of the *initial disjoint forest*. This gives
the cross-component branch of the corner-join certificate, hence a
planar result for one join. It does not certify later joins after the
grid's components have started to merge.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.NumberedThreeColouringPhysicalSignalJoinProgram

set_option maxHeartbeats 2000000

open Undec.Core.Holant.Source
open Undec.Core.Holant.Problem.Potts
open NumberedThreeColouringPhysicalCellTablesProgram
open NumberedThreeColouringPhysicalDisjointTablesProgram
open NumberedThreeColouringHalfMatrixSchedule
open NumberedThreeColouringHalfMatrixGlueSchedule

private theorem crossingBlocks_before_cut_count
    (requests : List ((ℕ × ℕ) × Bool)) (k : ℕ)
    (hk : k ≤ requests.length) :
    (disjointSumList emptyBlockCode
      ((requests.map fun _ => booleanCrossGuardedCode).take k)).dartCount =
        740 * k := by
  rw [disjointSumList_dartCount]
  simp [emptyBlockCode, booleanCrossGuardedCode_dartCount,
    List.sum_replicate, Nat.min_eq_left hk]
  omega

/-- A cut after any initial crossing block separates the numbered
intervals even after every remaining crossing and marked prism has
been appended. -/
theorem literalCellForestCode_notConnected_crossingCut
    (requests : List ((ℕ × ℕ) × Bool)) (k : ℕ)
    (hk : k ≤ requests.length)
    (first second : Fin (literalCellForestCode requests).dartCount)
    (hfirst : first.val < 740 * k)
    (hsecond : 740 * k ≤ second.val) :
    ¬ ((literalCellForestCode requests).componentPermutationSystem
      (literalCellForestCode_wellFormed requests)).Connected
        first second := by
  let crossings := requests.map fun _ => booleanCrossGuardedCode
  let prisms := (requests.filter fun request => request.2).map
    (fun _ => prismPhysicalFullCode)
  let before := disjointSumList emptyBlockCode (crossings.take k)
  let rest := crossings.drop k ++ prisms
  have hsplit : literalCellForestCode requests =
      disjointSumList before rest := by
    calc
      literalCellForestCode requests =
          disjointSumList emptyBlockCode (crossings ++ prisms) := rfl
      _ = disjointSumList emptyBlockCode
            ((crossings.take k ++ crossings.drop k) ++ prisms) := by
          congr 1
          exact (List.take_append_drop k crossings).symm ▸ rfl
      _ = disjointSumList before rest := by
          simp only [before, rest, disjointSumList, List.foldl_append]
  have hbeforeWell : before.WellFormed := by
    apply disjointSumList_wellFormed emptyBlockCode
      (crossings.take k) (by decide)
    intro code hmem
    have hcross : code ∈ crossings := List.mem_of_mem_take hmem
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hcross
    exact booleanCrossGuardedCode_isPlane.1
  have hrestWell : ∀ code ∈ rest, code.WellFormed := by
    intro code hmem
    rcases List.mem_append.mp hmem with hcross | hprism
    · have hcross' : code ∈ crossings := List.mem_of_mem_drop hcross
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hcross'
      exact booleanCrossGuardedCode_isPlane.1
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hprism
      exact prismPhysicalFullCode_isPlane.1
  have hbeforeCount : before.dartCount = 740 * k :=
    crossingBlocks_before_cut_count requests k hk
  let source : FixedDartMap (literalCellForestCode requests).dartCount :=
    ⟨disjointSumList before rest,
      congrArg MapCode.dartCount hsplit.symm⟩
  let target : FixedDartMap (literalCellForestCode requests).dartCount :=
    ⟨literalCellForestCode requests, rfl⟩
  have heq : source = target := Subtype.ext hsplit.symm
  let firstSource : Fin (disjointSumList before rest).dartCount :=
    Fin.cast (congrArg MapCode.dartCount hsplit) first
  let secondSource : Fin (disjointSumList before rest).dartCount :=
    Fin.cast (congrArg MapCode.dartCount hsplit) second
  have hnot := disjointSumList_notConnected_initial_interval
    before rest hbeforeWell hrestWell firstSource secondSource
      (by simpa [firstSource, hbeforeCount] using hfirst)
      (by simpa [secondSource, hbeforeCount] using hsecond)
  have htransport := FixedDartMap.notConnected_fixed_of_eq
    source target heq
    (disjointSumList_wellFormed before rest hbeforeWell hrestWell)
    (literalCellForestCode_wellFormed requests)
    first second (by simpa [source, firstSource, secondSource] using hnot)
  simpa [target] using htransport

private theorem crossingOffset_index
    (requests : List ((ℕ × ℕ) × Bool))
    (entry : (ℕ × ℕ) × ℕ)
    (hentry : entry ∈ (packetBlockOffsets (cellTables requests)).1) :
    ∃ index : ℕ,
      ∃ hindex : index < requests.length,
        entry.1 = requests[index].1 ∧
        entry.2 = 740 * index := by
  change entry ∈
    (cellTables requests).1.mapIdx
      (fun index row => (row.1, 740 * index)) at hentry
  obtain ⟨index, hindex, heq⟩ :=
    List.exists_of_mem_mapIdx hentry
  have hbound : index < requests.length := by
    simpa [cellTables] using hindex
  refine ⟨index, hbound, ?_, ?_⟩
  · have hcoord := congrArg Prod.fst heq
    simpa [cellTables] using hcoord.symm
  · exact (congrArg Prod.snd heq).symm

private theorem checkedSignalRequest_coordinates_ne
    (graph : NumberedThreeColouringGraph)
    (south : Bool) (first second : (ℕ × ℕ) × ℕ)
    (hchecked : CheckedSignalRequest graph south first second) :
    first.1 ≠ second.1 := by
  cases south
  · obtain ⟨cell, _, hpair⟩ :=
      List.mem_map.mp (show (first.1, second.1) ∈
        eastJoins graph.vertexCount from hchecked.1)
    obtain ⟨hfirst, hsecond⟩ := Prod.mk.inj hpair
    rw [← hfirst, ← hsecond]
    rcases cell with ⟨i, j⟩
    simp [east]
  · obtain ⟨cell, _, hpair⟩ :=
      List.mem_map.mp (show (first.1, second.1) ∈
        southJoins graph.vertexCount from hchecked.1)
    obtain ⟨hfirst, hsecond⟩ := Prod.mk.inj hpair
    rw [← hfirst, ← hsecond]
    rcases cell with ⟨i, j⟩
    simp [south]

/-- The physical predecessor corners of a checked south/east request lie in
different components before the first join. The result uses the
actual checked offset rows, not an assumed geometry certificate. -/
theorem checkedSignalRequest_notConnected
    (graph : NumberedThreeColouringGraph)
    (south : Bool) (first second : (ℕ × ℕ) × ℕ)
    (hchecked : CheckedSignalRequest graph south first second)
    (firstDart secondDart : Fin
      (literalCellForestCode
        (graphHalfMatrixScheduleProgram.run graph)).dartCount)
    (hfirstSite : firstDart.val =
      (globalSignalSites south first second).1)
    (hsecondSite : secondDart.val =
      (globalSignalSites south first second).2) :
    ¬ ((literalCellForestCode
        (graphHalfMatrixScheduleProgram.run graph)).componentPermutationSystem
      (literalCellForestCode_wellFormed
        (graphHalfMatrixScheduleProgram.run graph))).Connected
        firstDart secondDart := by
  let requests := graphHalfMatrixScheduleProgram.run graph
  have hfirstMem : first ∈
      (packetBlockOffsets (cellTables requests)).1 := by
    simpa [requests, graphCellTables] using hchecked.2.1
  have hsecondMem : second ∈
      (packetBlockOffsets (cellTables requests)).1 := by
    simpa [requests, graphCellTables] using hchecked.2.2
  obtain ⟨i, hi, hfirstCoord, hfirstOffset⟩ :=
    crossingOffset_index requests first hfirstMem
  obtain ⟨j, hj, hsecondCoord, hsecondOffset⟩ :=
    crossingOffset_index requests second hsecondMem
  have hij : i ≠ j := by
    intro heq
    apply checkedSignalRequest_coordinates_ne graph south first second hchecked
    rw [hfirstCoord, hsecondCoord]
    simp [heq]
  have hfirstValue :
      firstDart.val = 740 * i +
        (if south then 476 else 324) := by
    cases south <;>
      simpa [globalSignalSites, localSignalSites_east,
        localSignalSites_south, hfirstOffset] using hfirstSite
  have hsecondValue :
      secondDart.val = 740 * j +
        (if south then 172 else 20) := by
    cases south <;>
      simpa [globalSignalSites, localSignalSites_east,
        localSignalSites_south, hsecondOffset] using hsecondSite
  rcases lt_or_gt_of_ne hij with hij | hji
  · have hcut : i + 1 ≤ requests.length := by omega
    exact literalCellForestCode_notConnected_crossingCut
      requests (i + 1) hcut firstDart secondDart
        (by cases south <;> simp_all <;> omega)
        (by cases south <;> simp_all <;> omega)
  · have hcut : j + 1 ≤ requests.length := by omega
    have hseparate := literalCellForestCode_notConnected_crossingCut
      requests (j + 1) hcut secondDart firstDart
        (by cases south <;> simp_all <;> omega)
        (by cases south <;> simp_all <;> omega)
    intro hconnected
    exact hseparate (Relation.EqvGen.symm _ _ hconnected)

private theorem rotation_preserves_component_separation
    (code : MapCode) (hwell : code.WellFormed)
    (first second : Fin code.dartCount)
    (hseparate :
      ¬ (code.componentPermutationSystem hwell).Connected
        first second) :
    ¬ (code.componentPermutationSystem hwell).Connected
      (code.rotation first) (code.rotation second) := by
  let system := code.componentPermutationSystem hwell
  have hfirstStep : system.Connected first (code.rotation first) :=
    Relation.EqvGen.rel _ _ (Or.inl rfl)
  have hsecondStep : system.Connected second (code.rotation second) :=
    Relation.EqvGen.rel _ _ (Or.inl rfl)
  intro hconnected
  exact hseparate
    (Relation.EqvGen.trans _ _ _ hfirstStep
      (Relation.EqvGen.trans _ _ _ hconnected
        (Relation.EqvGen.symm _ _ hsecondStep)))

/-- For one checked request on the initial disjoint forest, the
geometry certificate is derivable from block distinctness and the
disjoint-sum component theorem. -/
theorem graphOneSignalJoin_geometry
    (graph : NumberedThreeColouringGraph)
    (south : Bool) (first second : ℕ × ℕ)
    (hrequest : if south then
        (first, second) ∈ southJoins graph.vertexCount
      else (first, second) ∈ eastJoins graph.vertexCount) :
    SignalJoinGeometry graph south first second := by
  intro firstDart secondDart hsites
  cases hselected :
      graphSignalOffsetRowsProgram.run
        (graph, (south, (first, second))) with
  | mk firstRow secondRow =>
      have hchecked : CheckedSignalRequest graph south
          firstRow secondRow := by
        simpa only [hselected, Prod.fst, Prod.snd] using
          graphSignalOffsetRowsProgram_checked
            graph south first second hrequest
      have hsites' :
          globalSignalSites south firstRow secondRow =
            (firstDart.val, secondDart.val) := by
        simpa only [graphOneSignalJoinWithSitesProgram_run,
          hselected] using hsites
      have hfirst : firstDart.val =
          (globalSignalSites south firstRow secondRow).1 :=
        (congrArg Prod.fst hsites').symm
      have hsecond : secondDart.val =
          (globalSignalSites south firstRow secondRow).2 :=
        (congrArg Prod.snd hsites').symm
      have hseparate := checkedSignalRequest_notConnected
        graph south firstRow secondRow hchecked
          firstDart secondDart hfirst hsecond
      let code := literalCellForestCode
        (graphHalfMatrixScheduleProgram.run graph)
      have hwell : code.WellFormed :=
        literalCellForestCode_wellFormed _
      refine ⟨firstDart, secondDart, rfl, hwell, Or.inl ?_⟩
      exact rotation_preserves_component_separation
        code hwell firstDart secondDart hseparate

/-- One physical corner join selected by the public source-paid
machine is unconditionally planar for a checked request on the
initial forest. The exact numeric table equality is retained. -/
theorem graphOneSignalJoinWithSites_planar
    (graph : NumberedThreeColouringGraph)
    (south : Bool) (first second : ℕ × ℕ)
    (hrequest : if south then
        (first, second) ∈ southJoins graph.vertexCount
      else (first, second) ∈ eastJoins graph.vertexCount) :
    ∃ joined : MapCode,
      joined.IsPlanar ∧
      (graphOneSignalJoinWithSitesProgram.run
        (graph, (south, (first, second)))).2 =
          rawPottsTables joined :=
  graphOneSignalJoinWithSites_planar_of_geometry
    graph south first second hrequest
      (graphOneSignalJoin_geometry graph south first second hrequest)

end Undec.Core.Holant.Problem.NumberedThreeColouringPhysicalSignalJoinProgram
