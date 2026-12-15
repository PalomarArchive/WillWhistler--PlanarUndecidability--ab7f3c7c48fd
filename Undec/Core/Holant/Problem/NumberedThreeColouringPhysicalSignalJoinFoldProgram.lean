module

public import Undec.Core.Holant.Problem.NumberedThreeColouringPhysicalSignalJoinPlanar
public import Undec.Core.Holant.Problem.PlanarPottsVertexCornerListProgram
public import Undec.Core.Holant.Complexity.Structured.RetainedWordRow
public import Undec.Core.Holant.Complexity.Structured.FramedListMap
public import Undec.Core.Holant.Complexity.Structured.FramedListAppend
public import Mathlib.Tactic

/-!
# Source-paid south/east signal joins of the physical crossing grid

The two checked adjacency families are tagged with their directions,
translated through the graph's crossing-block offsets, and folded over
the literal initial forest's numeric tables. A capped standard-TM2
host writes the final two rows. The exact map equality is independent
of planarity; later joins need their own geometric certificates.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.NumberedThreeColouringPhysicalSignalJoinFoldProgram

set_option maxHeartbeats 2000000

open Undec.Core.Holant.Problem
open Undec.Core.Holant.Source
open Undec.Core.Holant.Complexity.Structured
open NumberedThreeColouringPhysicalSignalJoinProgram
open NumberedThreeColouringPhysicalDisjointTablesProgram
open NumberedThreeColouringPhysicalCellTablesProgram
open NumberedThreeColouringHalfMatrixSchedule
open NumberedThreeColouringHalfMatrixGlueSchedule
open Potts

local notation "N" => natBitEncoding
local notation "NL" => listBitEncoding N
local notation "Rows" => prodBitEncoding NL NL
local notation "Cell" => prodBitEncoding N N
local notation "Join" => prodBitEncoding Cell Cell
local notation "Sites" => prodBitEncoding N N
local notation "Request" => prodBitEncoding boolBitEncoding Join
local notation "Requests" => listBitEncoding Request
local notation "SiteList" => listBitEncoding Sites
local notation "Graph" =>
  numberedThreeColouringBitEncoding
private noncomputable abbrev GraphRequest :=
  prodBitEncoding Graph Request

abbrev SignalRequest :=
  Bool × ((ℕ × ℕ) × (ℕ × ℕ))

/-- Every south request precedes every east request, each in the
source schedule's own order. -/
def graphSignalRequests (graph : NumberedThreeColouringGraph) :
    List SignalRequest :=
  (southJoins graph.vertexCount).map (fun pair => (true, pair)) ++
    (eastJoins graph.vertexCount).map (fun pair => (false, pair))

theorem graphSignalRequests_length_le_square
    (graph : NumberedThreeColouringGraph) :
    (graphSignalRequests graph).length ≤
      2 * graph.vertexCount * graph.vertexCount := by
  have hsouth := southJoins_length_le_square graph.vertexCount
  have heast := eastJoins_length_le_square graph.vertexCount
  simp only [graphSignalRequests, List.length_append,
    List.length_map]
  calc
    _ ≤ 2 * (graph.vertexCount * graph.vertexCount) := by omega
    _ = 2 * graph.vertexCount * graph.vertexCount := by ring

private noncomputable def graphWidth :
    Program NumberedThreeColouringGraph ℕ Graph
      unaryNatBitEncoding :=
  (projectFirst unaryNatBitEncoding (listBitEncoding N)).comp
    NumberedThreeColouringPublicParser.graphUnaryFieldsProgram

@[simp] private theorem graphWidth_run
    (graph : NumberedThreeColouringGraph) :
    graphWidth.run graph = graph.vertexCount := by
  simp [graphWidth]

private noncomputable def tagSouth :
    Program ((ℕ × ℕ) × (ℕ × ℕ)) SignalRequest
      Join Request :=
  (constant Join boolBitEncoding true).fanout
    (Program.identity Join)

private noncomputable def tagEast :
    Program ((ℕ × ℕ) × (ℕ × ℕ)) SignalRequest
      Join Request :=
  (constant Join boolBitEncoding false).fanout
    (Program.identity Join)

@[no_expose]
noncomputable def graphSignalRequestsProgram :
    Program NumberedThreeColouringGraph
      (List SignalRequest) Graph Requests :=
  (appendFramedList Request).comp
    (((mapFramedList tagSouth).comp
        (southJoinsProgram.comp graphWidth)).fanout
      ((mapFramedList tagEast).comp
        (eastJoinsProgram.comp graphWidth)))

@[simp] theorem graphSignalRequestsProgram_run
    (graph : NumberedThreeColouringGraph) :
    graphSignalRequestsProgram.run graph =
      graphSignalRequests graph := by
  have hsouth : tagSouth.run =
      (fun pair => (true, pair)) := by funext pair; rfl
  have heast : tagEast.run =
      (fun pair => (false, pair)) := by funext pair; rfl
  simp [graphSignalRequestsProgram, graphSignalRequests,
    hsouth, heast]

/-- One checked request's actual physical signal dart numbers. The
site projection reuses the audited one-step graph compiler. -/
noncomputable def graphSignalRequestSite
    (graph : NumberedThreeColouringGraph)
    (request : SignalRequest) : ℕ × ℕ :=
  (graphOneSignalJoinWithSitesProgram.run
    (graph, request)).1

private noncomputable def requestSiteProgram :
    Program (NumberedThreeColouringGraph × SignalRequest)
      (ℕ × ℕ) GraphRequest Sites :=
  (projectFirst Sites Rows).comp
    graphOneSignalJoinWithSitesProgram

@[simp] private theorem requestSiteProgram_run
    (graph : NumberedThreeColouringGraph)
    (request : SignalRequest) :
    requestSiteProgram.run (graph, request) =
      graphSignalRequestSite graph request := rfl

noncomputable def graphSignalSites (graph : NumberedThreeColouringGraph) :
    List (ℕ × ℕ) :=
  (graphSignalRequests graph).map
    (graphSignalRequestSite graph)

theorem graphSignalSites_length_le_square
    (graph : NumberedThreeColouringGraph) :
    (graphSignalSites graph).length ≤
      2 * graph.vertexCount * graph.vertexCount := by
  simpa [graphSignalSites] using
    graphSignalRequests_length_le_square graph

/-- Source-paid translation of the complete south/east request packet
to one ordered list of global dart pairs. -/
@[no_expose]
noncomputable def graphSignalSitesProgram :
    Program NumberedThreeColouringGraph
      (List (ℕ × ℕ)) Graph SiteList :=
  (retainedWordRow requestSiteProgram).comp
    ((Program.identity Graph).fanout graphSignalRequestsProgram)

@[simp] theorem graphSignalSitesProgram_run
    (graph : NumberedThreeColouringGraph) :
    graphSignalSitesProgram.run graph =
      graphSignalSites graph := by
  simp [graphSignalSitesProgram, graphSignalSites]

/-- All-input standard-TM2 graph-to-tables writer for every checked
south/east signal request. The numeric cap is derived from the fully
materialized initial rows and site list. -/
noncomputable def graphSignalJoinFoldProgram :
    Program NumberedThreeColouringGraph
      (List ℕ × List ℕ) Graph Rows :=
  vertexCornerListCappedTablesProgram.comp
    (graphDisjointTablesProgram.fanout graphSignalSitesProgram)

theorem graphSignalJoinFoldProgram_polytime :
    Undec.Core.Holant.Complexity.PolytimeComputable
      Graph Rows graphSignalJoinFoldProgram.run :=
  graphSignalJoinFoldProgram.polytime

theorem graphSignalJoinFoldProgram_outputSize :
    Undec.Core.Holant.Complexity.PolynomialOutputSize
      Graph Rows graphSignalJoinFoldProgram.run :=
  graphSignalJoinFoldProgram.outputSize

@[simp] theorem graphSignalJoinFoldProgram_run
    (graph : NumberedThreeColouringGraph) :
    graphSignalJoinFoldProgram.run graph =
      vertexCornerListCappedTablesProgram.run
        (graphDisjointTablesProgram.run graph,
          graphSignalSites graph) := by
  simp [graphSignalJoinFoldProgram]

/-- Every request printed by the source-paid packet belongs to the
family named by its direction bit. -/
theorem graphSignalRequests_checked
    (graph : NumberedThreeColouringGraph)
    (request : SignalRequest)
    (hrequest : request ∈ graphSignalRequests graph) :
    if request.1 then
      request.2 ∈ southJoins graph.vertexCount
    else
      request.2 ∈ eastJoins graph.vertexCount := by
  simp only [graphSignalRequests, List.mem_append,
    List.mem_map] at hrequest
  rcases hrequest with
      ⟨pair, hpair, rfl⟩ | ⟨pair, hpair, rfl⟩
  · simpa using hpair
  · simpa using hpair

theorem graphSignalSites_valid
    (graph : NumberedThreeColouringGraph) :
    ∀ site ∈ graphSignalSites graph,
      ∃ first second : Fin
        (literalCellForestCode
          (graphHalfMatrixScheduleProgram.run graph)).dartCount,
        site = (first.val, second.val) ∧ first ≠ second := by
  intro site hsite
  obtain ⟨request, hrequest, hsiteEq⟩ :=
    List.mem_map.mp (show site ∈ graphSignalSites graph from hsite)
  rcases request with ⟨direction, ⟨firstCell, secondCell⟩⟩
  have hchecked : if direction then
      (firstCell, secondCell) ∈ southJoins graph.vertexCount
    else
      (firstCell, secondCell) ∈ eastJoins graph.vertexCount :=
    graphSignalRequests_checked graph
      (direction, (firstCell, secondCell)) hrequest
  obtain ⟨first, second, hdistinct, hsites, _⟩ :=
    graphOneSignalJoinWithSites_literal graph direction
      firstCell secondCell hchecked
  refine ⟨first, second, ?_, hdistinct⟩
  exact hsiteEq.symm.trans hsites

private theorem numericSiteList_lift
    {n : ℕ} (sites : List (ℕ × ℕ))
    (hvalid : ∀ site ∈ sites,
      ∃ first second : Fin n,
        site = (first.val, second.val) ∧ first ≠ second) :
    ∃ typed : List (Fin n × Fin n),
      sites = typed.map (fun site => (site.1.val, site.2.val)) ∧
        ∀ site ∈ typed, site.1 ≠ site.2 := by
  induction sites with
  | nil =>
      exact ⟨[], rfl, by simp⟩
  | cons site rest ih =>
      obtain ⟨first, second, hsite, hdistinct⟩ :=
        hvalid site (by simp)
      have hrest : ∀ item ∈ rest,
          ∃ first second : Fin n,
            item = (first.val, second.val) ∧ first ≠ second := by
        intro item hitem
        exact hvalid item (by simp [hitem])
      obtain ⟨typed, htyped, htypedDistinct⟩ := ih hrest
      refine ⟨(first, second) :: typed, ?_, ?_⟩
      · simp [hsite, htyped]
      · intro item hitem
        rcases List.mem_cons.mp hitem with rfl | htail
        · exact hdistinct
        · exact htypedDistinct item htail

theorem graphSignalSites_typed
    (graph : NumberedThreeColouringGraph) :
    ∃ sites : List
      (Fin (literalCellForestCode
        (graphHalfMatrixScheduleProgram.run graph)).dartCount ×
       Fin (literalCellForestCode
        (graphHalfMatrixScheduleProgram.run graph)).dartCount),
      graphSignalSites graph =
        sites.map (fun site => (site.1.val, site.2.val)) ∧
      ∀ site ∈ sites, site.1 ≠ site.2 :=
  numericSiteList_lift (graphSignalSites graph)
    (graphSignalSites_valid graph)

noncomputable def graphSignalTypedSites
    (graph : NumberedThreeColouringGraph) :
    List
      (Fin (literalCellForestCode
        (graphHalfMatrixScheduleProgram.run graph)).dartCount ×
       Fin (literalCellForestCode
        (graphHalfMatrixScheduleProgram.run graph)).dartCount) :=
  Classical.choose (graphSignalSites_typed graph)

theorem graphSignalTypedSites_values
    (graph : NumberedThreeColouringGraph) :
    graphSignalSites graph =
      (graphSignalTypedSites graph).map
        (fun site => (site.1.val, site.2.val)) :=
  (Classical.choose_spec (graphSignalSites_typed graph)).1

theorem graphSignalTypedSites_distinct
    (graph : NumberedThreeColouringGraph) :
    ∀ site ∈ graphSignalTypedSites graph,
      site.1 ≠ site.2 :=
  (Classical.choose_spec (graphSignalSites_typed graph)).2

noncomputable def graphSignalInitialMap
    (graph : NumberedThreeColouringGraph) :
    FixedDartMap
      (literalCellForestCode
        (graphHalfMatrixScheduleProgram.run graph)).dartCount :=
  ⟨literalCellForestCode
    (graphHalfMatrixScheduleProgram.run graph), rfl⟩

/-- The mathematical map fold applies each scheduled physical corner
pair to the current map on one fixed numbered dart carrier. -/
noncomputable def graphSignalJoinedMap
    (graph : NumberedThreeColouringGraph) :
    FixedDartMap
      (literalCellForestCode
        (graphHalfMatrixScheduleProgram.run graph)).dartCount :=
  (graphSignalInitialMap graph).joinFold
    (graphSignalTypedSites graph)

/-- The public TM2 writer returns the exact two successor rows of the
literal MapCode join fold, for every numbered input graph. No
planarity premise enters this table equality. -/
theorem graphSignalJoinFoldProgram_raw
    (graph : NumberedThreeColouringGraph) :
    graphSignalJoinFoldProgram.run graph =
      rawPottsTables (graphSignalJoinedMap graph).val := by
  rw [graphSignalJoinFoldProgram_run,
    graphDisjointTablesProgram_literal,
    graphSignalTypedSites_values]
  rw [vertexCornerListCappedTablesProgram_raw]
  exact vertexCornerListNumericFold_raw
    (graphSignalInitialMap graph)
    (literalCellForestCode_wellFormed
      (graphHalfMatrixScheduleProgram.run graph))
    (graphSignalTypedSites graph)

/-- Every corner join preserves the dart carrier, so the complete
output has the same two table lengths as the source disjoint forest.
The original unary graph word pays for both rows. -/
theorem graphSignalJoinFoldProgram_sourcePaidEntryBound
    (graph : NumberedThreeColouringGraph) :
    (graphSignalJoinFoldProgram.run graph).1.length +
      (graphSignalJoinFoldProgram.run graph).2.length ≤
        2140 * (graph.encode.length * graph.encode.length) := by
  rw [graphSignalJoinFoldProgram_raw]
  simp only [rawPottsTables, List.length_ofFn]
  have hcount : (graphSignalJoinedMap graph).val.dartCount =
      (literalCellForestCode
        (graphHalfMatrixScheduleProgram.run graph)).dartCount :=
    (graphSignalJoinedMap graph).property
  rw [hcount, literalCellForestCode_dartCount]
  have hbudget : printedDartBudget
      (cellTables (graphHalfMatrixScheduleProgram.run graph)) ≤
      1070 * (graph.encode.length * graph.encode.length) := by
    simpa [graphCellTables] using
      graphCellTables_sourcePaidDartBudget graph
  omega

/-- Explicit geometry certificate for each stage of a fixed-carrier
corner-join sequence. This is a mathematical premise for later joins,
not a property inferred from the coordinate request packet. -/
def CertifiedSignalJoinSchedule {n : ℕ}
    (state : FixedDartMap n) :
    List (Fin n × Fin n) → Prop
  | [] => True
  | site :: rest =>
      state.val.CertifiedPlanarCornerJoin (state.join site).val ∧
        CertifiedSignalJoinSchedule (state.join site) rest

theorem certifiedSignalJoinSchedule_isPlanar
    {n : ℕ} (state : FixedDartMap n)
    (hinitial : state.val.IsPlanar)
    (sites : List (Fin n × Fin n))
    (hgeometry : CertifiedSignalJoinSchedule state sites) :
    (state.joinFold sites).val.IsPlanar := by
  induction sites generalizing state with
  | nil => exact hinitial
  | cons site rest ih =>
      rcases hgeometry with ⟨hstep, hrest⟩
      exact ih (state.join site)
        (MapCode.isPlanar_of_certifiedPlanarCornerJoin
          hinitial hstep) hrest

def SignalJoinFoldGeometry
    (graph : NumberedThreeColouringGraph) : Prop :=
  CertifiedSignalJoinSchedule
    (graphSignalInitialMap graph)
    (graphSignalTypedSites graph)

/-- If the later physical joins are supplied with sound component or
face certificates, the graph-derived numeric writer is the tables of
a componentwise planar map. -/
theorem graphSignalJoinFoldProgram_planar_of_geometry
    (graph : NumberedThreeColouringGraph)
    (hgeometry : SignalJoinFoldGeometry graph) :
    (graphSignalJoinedMap graph).val.IsPlanar ∧
      graphSignalJoinFoldProgram.run graph =
        rawPottsTables (graphSignalJoinedMap graph).val := by
  constructor
  · exact certifiedSignalJoinSchedule_isPlanar
      (graphSignalInitialMap graph)
      (literalCellForestCode_isPlanar
        (graphHalfMatrixScheduleProgram.run graph))
      (graphSignalTypedSites graph) hgeometry
  · exact graphSignalJoinFoldProgram_raw graph

/-- The first entry of a nonempty checked packet has its geometry
certificate already: its two ports start in different components of
the literal disjoint forest. -/
theorem graphSignalTypedSites_firstGeometry
    (graph : NumberedThreeColouringGraph)
    (site : Fin
        (literalCellForestCode
          (graphHalfMatrixScheduleProgram.run graph)).dartCount ×
      Fin (literalCellForestCode
          (graphHalfMatrixScheduleProgram.run graph)).dartCount)
    (rest : List
      (Fin (literalCellForestCode
          (graphHalfMatrixScheduleProgram.run graph)).dartCount ×
       Fin (literalCellForestCode
          (graphHalfMatrixScheduleProgram.run graph)).dartCount))
    (hsites : graphSignalTypedSites graph = site :: rest) :
    (graphSignalInitialMap graph).val.CertifiedPlanarCornerJoin
      ((graphSignalInitialMap graph).join site).val := by
  have hvalues := graphSignalTypedSites_values graph
  rw [hsites] at hvalues
  cases hrequests : graphSignalRequests graph with
  | nil =>
      simp [graphSignalSites, hrequests] at hvalues
  | cons request requests =>
      have hfirstValues :
          graphSignalRequestSite graph request =
            (site.1.val, site.2.val) := by
        simp only [graphSignalSites, hrequests, List.map_cons] at hvalues
        exact (List.cons.inj hvalues).1
      rcases request with ⟨south, ⟨firstCell, secondCell⟩⟩
      have hrequest : if south then
          (firstCell, secondCell) ∈ southJoins graph.vertexCount
        else
          (firstCell, secondCell) ∈ eastJoins graph.vertexCount :=
        graphSignalRequests_checked graph
          (south, (firstCell, secondCell)) (by rw [hrequests]; simp)
      have hgeometry := graphOneSignalJoin_geometry
        graph south firstCell secondCell hrequest
      have hcertificate := hgeometry site.1 site.2
        (by simpa [graphSignalRequestSite] using hfirstValues)
      simpa [graphSignalInitialMap, FixedDartMap.join]
        using hcertificate

/-- Only the joins after the first require additional geometry. The
first join is certified by the initial disjoint-block theorem above;
an empty request packet needs no certificate. -/
def SignalJoinTailGeometry
    (graph : NumberedThreeColouringGraph) : Prop :=
  match graphSignalTypedSites graph with
  | [] => True
  | site :: rest =>
      CertifiedSignalJoinSchedule
        ((graphSignalInitialMap graph).join site) rest

theorem graphSignalJoinFoldProgram_planar_of_tailGeometry
    (graph : NumberedThreeColouringGraph)
    (hgeometry : SignalJoinTailGeometry graph) :
    (graphSignalJoinedMap graph).val.IsPlanar ∧
      graphSignalJoinFoldProgram.run graph =
        rawPottsTables (graphSignalJoinedMap graph).val := by
  have hinitial : (graphSignalInitialMap graph).val.IsPlanar :=
    literalCellForestCode_isPlanar
      (graphHalfMatrixScheduleProgram.run graph)
  constructor
  · cases hsites : graphSignalTypedSites graph with
    | nil =>
        simpa [graphSignalJoinedMap, hsites,
          FixedDartMap.joinFold] using hinitial
    | cons site rest =>
        have hfirst := graphSignalTypedSites_firstGeometry
          graph site rest hsites
        have hafter :
            ((graphSignalInitialMap graph).join site).val.IsPlanar :=
          MapCode.isPlanar_of_certifiedPlanarCornerJoin
            hinitial hfirst
        have htail : CertifiedSignalJoinSchedule
            ((graphSignalInitialMap graph).join site) rest := by
          simpa [SignalJoinTailGeometry, hsites] using hgeometry
        have hfinal := certifiedSignalJoinSchedule_isPlanar
          ((graphSignalInitialMap graph).join site)
          hafter rest htail
        simpa [graphSignalJoinedMap, hsites,
          FixedDartMap.joinFold] using hfinal
  · exact graphSignalJoinFoldProgram_raw graph

end Undec.Core.Holant.Problem.NumberedThreeColouringPhysicalSignalJoinFoldProgram
