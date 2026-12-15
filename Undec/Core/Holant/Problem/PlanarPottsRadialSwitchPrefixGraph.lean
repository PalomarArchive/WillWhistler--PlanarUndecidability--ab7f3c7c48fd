module

public import Undec.Core.Holant.Problem.PlanarPottsRadialTileSwitchGraph

/-!
# Simultaneous special split edits on the typed blue graph

The first `t` diagonal special vertices are edited in index order.
The changed source occurrences are the north edges and the changed
target occurrences are the south edges. Each family has distinct
edge occurrences across indices, so a later edit leaves the earlier
one's selected endpoint intact.

This is still a typed edge-occurrence graph. A numbered planar
`MapCode` and the comparison of all successor steps are separate.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

/-- One special split edit applied to any graph on the same carriers. -/
noncomputable def radialSquareBlueEdit
    (k j : ℕ) (hj : j + 1 < k)
    (graph : EdgeOccurrenceGraph
      (RadialSquareHalf k) (RadialSquareBlueEdge k)) :
    EdgeOccurrenceGraph (RadialSquareHalf k) (RadialSquareBlueEdge k) := by
  classical
  exact {
    source := fun edge =>
      if edge = radialBandSpecialNorthEdge k j hj then
        radialBandSpecialRight k j hj else graph.source edge
    target := fun edge =>
      if edge = radialBandSpecialSouthEdge k j hj then
        radialBandSpecialLeft k j hj else graph.target edge
  }

/-- The first edit is definitionally the previously checked
one-switch graph. -/
theorem radialSquareBlueEdit_original
    (k j : ℕ) (hj : j + 1 < k) :
    radialSquareBlueEdit k j hj (radialSquareBlueGraph k) =
      radialSquareBlueSwitchAt k j hj := by
  rfl

/-- A source edit changes only the specified north occurrence. -/
theorem radialSquareBlueEdit_source_other
    (k j : ℕ) (hj : j + 1 < k)
    (graph : EdgeOccurrenceGraph
      (RadialSquareHalf k) (RadialSquareBlueEdge k))
    (edge : RadialSquareBlueEdge k)
    (hne : edge ≠ radialBandSpecialNorthEdge k j hj) :
    (radialSquareBlueEdit k j hj graph).source edge =
      graph.source edge := by
  simp [radialSquareBlueEdit, hne]

/-- A target edit changes only the specified south occurrence. -/
theorem radialSquareBlueEdit_target_other
    (k j : ℕ) (hj : j + 1 < k)
    (graph : EdgeOccurrenceGraph
      (RadialSquareHalf k) (RadialSquareBlueEdge k))
    (edge : RadialSquareBlueEdge k)
    (hne : edge ≠ radialBandSpecialSouthEdge k j hj) :
    (radialSquareBlueEdit k j hj graph).target edge =
      graph.target edge := by
  simp [radialSquareBlueEdit, hne]

/-- First `t` local edits. For indices outside the square, the
recursor remains the last valid graph. -/
noncomputable def radialSquareBluePrefixGraph (k : ℕ) :
    ℕ → EdgeOccurrenceGraph
      (RadialSquareHalf k) (RadialSquareBlueEdge k)
  | 0 => radialSquareBlueGraph k
  | t + 1 =>
      if ht : t + 1 < k then
        radialSquareBlueEdit k t ht
          (radialSquareBluePrefixGraph k t)
      else radialSquareBluePrefixGraph k t

theorem radialSquareBluePrefixGraph_zero (k : ℕ) :
    radialSquareBluePrefixGraph k 0 = radialSquareBlueGraph k := rfl

theorem radialSquareBluePrefixGraph_step
    (k t : ℕ) (ht : t + 1 < k) :
    radialSquareBluePrefixGraph k (t + 1) =
      radialSquareBlueEdit k t ht
        (radialSquareBluePrefixGraph k t) := by
  simp [radialSquareBluePrefixGraph, ht]

/-- Different special north edges have different source `u`
coordinates `2(i+1)`. -/
theorem radialBandSpecialNorthEdge_injective
    (k i j : ℕ) (hi : i + 1 < k) (hj : j + 1 < k)
    (heq : radialBandSpecialNorthEdge k i hi =
      radialBandSpecialNorthEdge k j hj) :
    i = j := by
  have hu := congrArg
    (fun edge : RadialSquareBlueEdge k => edge.source.u) heq
  change 2 * (i + 1) = 2 * (j + 1) at hu
  omega

/-- Different special south edges have different source `u`
coordinates `2i+1`. -/
theorem radialBandSpecialSouthEdge_injective
    (k i j : ℕ) (hi : i + 1 < k) (hj : j + 1 < k)
    (heq : radialBandSpecialSouthEdge k i hi =
      radialBandSpecialSouthEdge k j hj) :
    i = j := by
  have hu := congrArg
    (fun edge : RadialSquareBlueEdge k => edge.source.u) heq
  change 2 * i + 1 = 2 * j + 1 at hu
  omega

/-- A north occurrence ends at height `2k`, whereas a south
occurrence ends at height `2k−1`; this holds across indices. -/
theorem radialBandSpecialNorth_ne_south
    (k i j : ℕ) (hi : i + 1 < k) (hj : j + 1 < k) :
    radialBandSpecialNorthEdge k i hi ≠
      radialBandSpecialSouthEdge k j hj := by
  intro heq
  have hv := congrArg
    (fun edge : RadialSquareBlueEdge k => edge.targetV) heq
  change 2 * k = 2 * (k - 1) + 1 at hv
  omega

/-- Any edge outside all edited north occurrences keeps its old
source endpoint after a valid prefix. -/
theorem radialSquareBluePrefixGraph_source_other
    (k t : ℕ) (ht : t < k)
    (edge : RadialSquareBlueEdge k)
    (hne : ∀ j, j < t → (hj : j + 1 < k) →
      edge ≠ radialBandSpecialNorthEdge k j hj) :
    (radialSquareBluePrefixGraph k t).source edge =
      edge.sourceHalf := by
  induction t with
  | zero => rfl
  | succ prior ih =>
      rw [radialSquareBluePrefixGraph_step k prior ht]
      rw [radialSquareBlueEdit_source_other k prior ht
        (radialSquareBluePrefixGraph k prior) edge
        (hne prior (by omega) ht)]
      apply ih (by omega)
      intro j hj hvalid
      exact hne j (by omega) hvalid

/-- Any edge outside all edited south occurrences keeps its old
target endpoint after a valid prefix. -/
theorem radialSquareBluePrefixGraph_target_other
    (k t : ℕ) (ht : t < k)
    (edge : RadialSquareBlueEdge k)
    (hne : ∀ j, j < t → (hj : j + 1 < k) →
      edge ≠ radialBandSpecialSouthEdge k j hj) :
    (radialSquareBluePrefixGraph k t).target edge =
      edge.targetHalf := by
  induction t with
  | zero => rfl
  | succ prior ih =>
      rw [radialSquareBluePrefixGraph_step k prior ht]
      rw [radialSquareBlueEdit_target_other k prior ht
        (radialSquareBluePrefixGraph k prior) edge
        (hne prior (by omega) ht)]
      apply ih (by omega)
      intro j hj hvalid
      exact hne j (by omega) hvalid

/-- Once the `i`th north source has been switched, every later
prefix retains its new endpoint. -/
theorem radialSquareBluePrefixGraph_north_source
    (k t i : ℕ) (ht : t < k) (hi : i < t)
    (hvalid : i + 1 < k) :
    (radialSquareBluePrefixGraph k t).source
        (radialBandSpecialNorthEdge k i hvalid) =
      radialBandSpecialRight k i hvalid := by
  induction t with
  | zero => omega
  | succ prior ih =>
      rw [radialSquareBluePrefixGraph_step k prior ht]
      by_cases heq : i = prior
      · subst i
        simp [radialSquareBlueEdit]
      · rw [radialSquareBlueEdit_source_other]
        · exact ih (by omega) (by omega)
        · intro hedge
          exact heq (radialBandSpecialNorthEdge_injective
            k i prior hvalid ht hedge)

/-- Once the `i`th south target has been switched, every later
prefix retains its new endpoint. -/
theorem radialSquareBluePrefixGraph_south_target
    (k t i : ℕ) (ht : t < k) (hi : i < t)
    (hvalid : i + 1 < k) :
    (radialSquareBluePrefixGraph k t).target
        (radialBandSpecialSouthEdge k i hvalid) =
      radialBandSpecialLeft k i hvalid := by
  induction t with
  | zero => omega
  | succ prior ih =>
      rw [radialSquareBluePrefixGraph_step k prior ht]
      by_cases heq : i = prior
      · subst i
        simp [radialSquareBlueEdit]
      · rw [radialSquareBlueEdit_target_other]
        · exact ih (by omega) (by omega)
        · intro hedge
          exact heq (radialBandSpecialSouthEdge_injective
            k i prior hvalid ht hedge)

/-- The other endpoint of a switched north occurrence remains its
old bottom half, because no south edit touches that edge. -/
theorem radialSquareBluePrefixGraph_north_target
    (k t i : ℕ) (ht : t < k) (hvalid : i + 1 < k) :
    (radialSquareBluePrefixGraph k t).target
        (radialBandSpecialNorthEdge k i hvalid) =
      (radialBandSpecialNorthEdge k i hvalid).targetHalf := by
  apply radialSquareBluePrefixGraph_target_other k t ht
  intro j _ hj
  exact radialBandSpecialNorth_ne_south k i j hvalid hj

/-- The other endpoint of a switched south occurrence remains its
old northeast-middle half. -/
theorem radialSquareBluePrefixGraph_south_source
    (k t i : ℕ) (ht : t < k) (hvalid : i + 1 < k) :
    (radialSquareBluePrefixGraph k t).source
        (radialBandSpecialSouthEdge k i hvalid) =
      (radialBandSpecialSouthEdge k i hvalid).sourceHalf := by
  apply radialSquareBluePrefixGraph_source_other k t ht
  intro j _ hj
  exact (radialBandSpecialNorth_ne_south k j i hj hvalid).symm

end Undec.Core.Holant.Problem
