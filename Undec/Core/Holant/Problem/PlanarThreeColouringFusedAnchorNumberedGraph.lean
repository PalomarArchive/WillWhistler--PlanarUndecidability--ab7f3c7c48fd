module

public import Undec.Core.Holant.Problem.NumberedThreeColouringGraph
public import Undec.Core.Holant.Problem.PlanarThreeColouringFusedAnchorGraph

/-!
# The fused-anchor reduction as a public numbered graph

The local 34-dart clause relation and its full formula count are
packaged as one unrestricted finite edge-list graph. This is the
actual source graph for the later planarization; the theorem here
does not grant a planar embedding to it.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Statement
open scoped Classical

def fusedAnchorNumberedGraph
    (formula : PositiveOneInThreeCNF) :
    NumberedThreeColouringGraph where
  vertexCount := fusedAnchorNumericVertexCount formula
  edges := fusedAnchorNumericEdges formula

@[simp] theorem fusedAnchorNumberedGraph_vertexCount
    (formula : PositiveOneInThreeCNF) :
    (fusedAnchorNumberedGraph formula).vertexCount =
      3 + (formula.varCount + formula.clauses.length * 5) := rfl

@[simp] theorem fusedAnchorNumberedGraph_edgeCount
    (formula : PositiveOneInThreeCNF) :
    (fusedAnchorNumberedGraph formula).edges.length =
      3 + formula.varCount + 17 * formula.clauses.length :=
  fusedAnchorNumericEdges_length formula

theorem fusedAnchorNumberedGraph_loopless
    (formula : PositiveOneInThreeCNF) :
    (fusedAnchorNumberedGraph formula).Loopless :=
  fusedAnchorNumericEdges_loopless formula

/-- The shared triangle supplies a concrete source edge for the
final grid-frame anchoring step, independently of the formula's
clauses or variable count. -/
theorem fusedAnchorNumberedGraph_hasAnchorEdge
    (formula : PositiveOneInThreeCNF) :
    (fusedAnchorNumberedGraph formula).HasAnchorEdge := by
  let first := FusedAnchorVertex.anchor formula 0
  let second := FusedAnchorVertex.anchor formula 1
  let edge :=
    (fusedAnchorNumericEquiv formula first,
      fusedAnchorNumericEquiv formula second)
  refine ⟨edge, ?_, ?_⟩
  · unfold edge fusedAnchorNumberedGraph fusedAnchorNumericEdges
    apply List.mem_map.mpr
    refine ⟨(first, second), ?_, rfl⟩
    simp [first, second, fusedAnchorEdges]
  · exact (fusedAnchorNumericEquiv formula).injective.ne
      (by simp [first, second, FusedAnchorVertex.anchor])

/-- Every proper colouring of the complete graph word corresponds to
one global colour frame and one satisfying numbered assignment.
Repeated clause variables and unused variables are included. -/
theorem fusedAnchorNumberedGraph_count
    (formula : PositiveOneInThreeCNF) :
    (fusedAnchorNumberedGraph formula).count =
      6 * formula.count := by
  classical
  calc
    (fusedAnchorNumberedGraph formula).count =
        fusedAnchorNumericColouringCount formula := by
      unfold NumberedThreeColouringGraph.count
        fusedAnchorNumericColouringCount
      rw [Fintype.card_subtype, Finset.card_filter]
      rfl
    _ = 6 * formula.count :=
      fusedAnchorNumericColouringCount_eq_six_mul formula

/-- The same count holds in Mathlib's simple-graph colouring model,
which discards duplicate entries but retains all vertices. -/
theorem fusedAnchorNumberedGraph_simpleGraph_count
    (formula : PositiveOneInThreeCNF) :
    Fintype.card
      ((fusedAnchorNumberedGraph formula).toSimpleGraph.Coloring (Fin 3)) =
      6 * formula.count := by
  rw [← (fusedAnchorNumberedGraph formula).count_eq_card_simpleGraphColoring
    (fusedAnchorNumberedGraph_loopless formula)]
  exact fusedAnchorNumberedGraph_count formula

private theorem formula_clauseCount_le_encode_length
    (formula : PositiveOneInThreeCNF) :
    formula.clauses.length ≤ formula.encode.length := by
  have h := list_length_le_encodeList_length
    PositiveOneInThreeCNF.encodeClause formula.clauses
  calc
    formula.clauses.length ≤
        (encodeList PositiveOneInThreeCNF.encodeClause formula.clauses).length := h
    _ ≤ formula.encode.length := by
      simp [PositiveOneInThreeCNF.encode, encodePair_length]

/-- The explicit numeric graph word is at most quadratic in the
source-paid one-in-three formula word. This is a size bound; the TM2
writer that computes the word remains a separate obligation. -/
theorem fusedAnchorNumberedGraph_encode_length_le
    (formula : PositiveOneInThreeCNF) :
    (fusedAnchorNumberedGraph formula).encode.length ≤
      500 * (formula.encode.length + 1) ^ 2 := by
  let L := formula.encode.length
  have hv : formula.varCount ≤ L :=
    formula.varCount_le_encode_length
  have hm : formula.clauses.length ≤ L :=
    formula_clauseCount_le_encode_length formula
  have hn : 3 + (formula.varCount + formula.clauses.length * 5) ≤
      3 + 6 * L := by omega
  have he : 3 + formula.varCount + 17 * formula.clauses.length ≤
      3 + 18 * L := by omega
  have hstruct :=
    (fusedAnchorNumberedGraph formula).encode_length_le_structure
  have hn' : (fusedAnchorNumberedGraph formula).vertexCount ≤
      3 + 6 * L := by simpa using hn
  have he' : (fusedAnchorNumberedGraph formula).edges.length ≤
      3 + 18 * L := by simpa only [fusedAnchorNumberedGraph_edgeCount] using he
  have hprod :
      2 * (fusedAnchorNumberedGraph formula).edges.length *
          ((fusedAnchorNumberedGraph formula).vertexCount + 2) ≤
        2 * (3 + 18 * L) * (5 + 6 * L) := by
    calc
      _ ≤ 2 * (3 + 18 * L) *
          ((fusedAnchorNumberedGraph formula).vertexCount + 2) := by
        gcongr
      _ ≤ 2 * (3 + 18 * L) * (5 + 6 * L) := by
        have hvplus :
            (fusedAnchorNumberedGraph formula).vertexCount + 2 ≤
              5 + 6 * L := by omega
        exact Nat.mul_le_mul_left (2 * (3 + 18 * L)) hvplus
  calc
    (fusedAnchorNumberedGraph formula).encode.length ≤
        5 + (fusedAnchorNumberedGraph formula).vertexCount +
          2 * (fusedAnchorNumberedGraph formula).edges.length *
            ((fusedAnchorNumberedGraph formula).vertexCount + 2) := hstruct
    _ ≤ 5 + (3 + 6 * L) +
        2 * (3 + 18 * L) * (5 + 6 * L) := by omega
    _ ≤ 500 * (L + 1) ^ 2 := by nlinarith

end Undec.Core.Holant.Problem
