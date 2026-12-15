module

public import Undec.Core.Holant.Problem.PlanarPottsRadialBandCoordinate
public import Undec.Core.Holant.Problem.FiniteMultigraphSeriesRank

/-!
# The blue graph of a variable-width radial tile

The diamond grid becomes an odd checkerboard in square coordinates:
`0 ≤ u,v ≤ 2k` and `u+v` is odd. Every blue edge can be oriented
from `u` to `u+1`; its other coordinate changes by one. The northeast
half at the source meets the southwest half at an interior target,
or the sole half at a boundary target.

This file defines only the blue edge-occurrence graph and proves its
band label is constant along each edge. It does not assert that a band
is connected or that the later special switches produce a plane map.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

/-- Odd checkerboard points in the `(u,v)` square of side `2k`. -/
structure RadialSquareVertex (k : ℕ) where
  u : ℕ
  v : ℕ
  u_bound : u ≤ 2 * k
  v_bound : v ≤ 2 * k
  parity : (u + v) % 2 = 1

namespace RadialSquareVertex

/-- Grid vertices are determined by their two coordinates. -/
theorem ext {k : ℕ} {first second : RadialSquareVertex k}
    (hu : first.u = second.u) (hv : first.v = second.v) :
    first = second := by
  cases first
  cases second
  simp_all

/-- On an even `u` rail, checkerboard parity makes `v` odd. -/
theorem odd_v_of_even_u {k : ℕ} (point : RadialSquareVertex k)
    (hu : point.u % 2 = 0) :
    ∃ t < k, point.v = 2 * t + 1 := by
  refine ⟨point.v / 2, ?_, ?_⟩
  · have hbound := point.v_bound
    have hparity := point.parity
    omega
  · have hparity := point.parity
    omega

/-- On an odd `u` rail, checkerboard parity makes `v` even. -/
theorem even_v_of_odd_u {k : ℕ} (point : RadialSquareVertex k)
    (hu : point.u % 2 = 1) :
    ∃ t ≤ k, point.v = 2 * t := by
  refine ⟨point.v / 2, ?_, ?_⟩
  · have hbound := point.v_bound
    omega
  · have hparity := point.parity
    omega

end RadialSquareVertex

instance (k : ℕ) : Finite (RadialSquareVertex k) := by
  let encode (point : RadialSquareVertex k) :
      Fin (2 * k + 1) × Fin (2 * k + 1) :=
    (⟨point.u, by have := point.u_bound; omega⟩,
      ⟨point.v, by have := point.v_bound; omega⟩)
  apply Finite.of_injective encode
  intro first second heq
  have hu : first.u = second.u :=
    congrArg Fin.val (congrArg Prod.fst heq)
  have hv : first.v = second.v :=
    congrArg Fin.val (congrArg Prod.snd heq)
  cases first
  cases second
  simp_all

/-- A split grid vertex has two halves; a side vertex has only its
northeast half. -/
structure RadialSquareHalf (k : ℕ) where
  vertex : RadialSquareVertex k
  southwest : Bool
  boundary_part :
    radialSquareBoundary k vertex.u vertex.v → southwest = false

namespace RadialSquareHalf

/-- Split halves are determined by their grid vertex and side. -/
theorem ext {k : ℕ} {first second : RadialSquareHalf k}
    (hvertex : first.vertex = second.vertex)
    (hside : first.southwest = second.southwest) :
    first = second := by
  cases first
  cases second
  simp_all

end RadialSquareHalf

instance (k : ℕ) : Finite (RadialSquareHalf k) := by
  apply Finite.of_injective
    (fun half : RadialSquareHalf k => (half.vertex, half.southwest))
  intro first second heq
  cases first
  cases second
  simp_all

/-- An occurrence of a blue grid edge, oriented toward increasing
`u`. The disjunction records its two diagonal directions. -/
structure RadialSquareBlueEdge (k : ℕ) where
  source : RadialSquareVertex k
  targetV : ℕ
  targetU_bound : source.u + 1 ≤ 2 * k
  targetV_bound : targetV ≤ 2 * k
  diagonal : source.v + 1 = targetV ∨ targetV + 1 = source.v

instance (k : ℕ) : Finite (RadialSquareBlueEdge k) := by
  let encode (edge : RadialSquareBlueEdge k) :
      RadialSquareVertex k × Fin (2 * k + 1) :=
    (edge.source, ⟨edge.targetV,
      by have := edge.targetV_bound; omega⟩)
  apply Finite.of_injective encode
  intro first second heq
  have hsource : first.source = second.source :=
    congrArg Prod.fst heq
  have htarget : first.targetV = second.targetV :=
    congrArg Fin.val (congrArg Prod.snd heq)
  cases first
  cases second
  simp_all

namespace RadialSquareBlueEdge

variable {k : ℕ}

/-- The target is again on the odd checkerboard. -/
def targetVertex (edge : RadialSquareBlueEdge k) : RadialSquareVertex k where
  u := edge.source.u + 1
  v := edge.targetV
  u_bound := edge.targetU_bound
  v_bound := edge.targetV_bound
  parity := by
    have hparity := edge.source.parity
    rcases edge.diagonal with hstep | hstep <;> omega

/-- The edge leaves the northeast half, including at a side vertex. -/
def sourceHalf (edge : RadialSquareBlueEdge k) : RadialSquareHalf k where
  vertex := edge.source
  southwest := false
  boundary_part := by intros; rfl

/-- The edge enters the southwest half when the target is split. -/
def targetHalf (edge : RadialSquareBlueEdge k) : RadialSquareHalf k where
  vertex := edge.targetVertex
  southwest :=
    if radialSquareBoundary k (edge.source.u + 1) edge.targetV then
      false else true
  boundary_part := by
    intro hboundary
    simp only [targetVertex] at hboundary
    simp [hboundary]

end RadialSquareBlueEdge

/-- The unswitched blue edge-occurrence graph; edge occurrences remain
distinct even when a later quotient identifies vertices. -/
def radialSquareBlueGraph (k : ℕ) :
    EdgeOccurrenceGraph (RadialSquareHalf k) (RadialSquareBlueEdge k) where
  source := RadialSquareBlueEdge.sourceHalf
  target := RadialSquareBlueEdge.targetHalf

/-- An undirected blue path is the equivalence closure of the
edge-occurrence endpoint relation. This version does not need to
choose a `Fintype` enumeration of the typed carriers. -/
def radialSquareBlueStep (k : ℕ)
    (first second : RadialSquareHalf k) : Prop :=
  ∃ edge : RadialSquareBlueEdge k,
    first = edge.sourceHalf ∧ second = edge.targetHalf

def radialSquareBlueConnected (k : ℕ)
    (first second : RadialSquareHalf k) : Prop :=
  Relation.EqvGen (radialSquareBlueStep k) first second

/-- One physical blue edge, traversed in either direction. -/
def radialSquareBlueAdjacent (k : ℕ)
    (first second : RadialSquareHalf k) : Prop :=
  radialSquareBlueStep k first second ∨
    radialSquareBlueStep k second first

theorem radialSquareBlueAdjacent_of_edge {k : ℕ}
    (edge : RadialSquareBlueEdge k) :
    radialSquareBlueAdjacent k edge.sourceHalf edge.targetHalf :=
  Or.inl ⟨edge, rfl, rfl⟩

theorem radialSquareBlueAdjacent_symm {k : ℕ}
    {first second : RadialSquareHalf k}
    (h : radialSquareBlueAdjacent k first second) :
    radialSquareBlueAdjacent k second first := by
  rcases h with h | h
  · exact Or.inr h
  · exact Or.inl h

theorem radialSquareBlueConnected_edge {k : ℕ}
    (edge : RadialSquareBlueEdge k) :
    radialSquareBlueConnected k edge.sourceHalf edge.targetHalf := by
  apply Relation.EqvGen.rel
  exact ⟨edge, rfl, rfl⟩

/-- The band index of a split grid half. -/
def radialSquareHalfBand {k : ℕ} (half : RadialSquareHalf k) : ℕ :=
  radialSquareBand k half.vertex.u half.southwest

/-- Every unswitched blue edge stays in one band. -/
theorem radialSquareBlueGraph_band_eq
    {k : ℕ} (hk : 0 < k) (edge : RadialSquareBlueEdge k) :
    radialSquareHalfBand
        ((radialSquareBlueGraph k).source edge) =
      radialSquareHalfBand
        ((radialSquareBlueGraph k).target edge) := by
  exact radialSquareBand_grid_blue_step k edge.source.u
    edge.source.v edge.targetV hk edge.targetU_bound
    edge.source.v_bound edge.source.parity edge.diagonal

/-- No selected blue path can cross from one unswitched band to
another. This holds for every selected set, including all blue edges. -/
theorem radialSquareBlueGraph_band_of_connected
    {k : ℕ} [Fintype (RadialSquareHalf k)]
    [Fintype (RadialSquareBlueEdge k)]
    (hk : 0 < k) (selected : Finset (RadialSquareBlueEdge k))
    (first second : RadialSquareHalf k)
    (hconnected :
      ((radialSquareBlueGraph k).selectedSetoid selected)
        first second) :
    radialSquareHalfBand first = radialSquareHalfBand second := by
  induction hconnected with
  | rel _ _ hstep =>
      obtain ⟨edge, _, rfl, rfl⟩ := hstep
      exact radialSquareBlueGraph_band_eq hk edge
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ihfirst ihsecond =>
      exact ihfirst.trans ihsecond

end Undec.Core.Holant.Problem
