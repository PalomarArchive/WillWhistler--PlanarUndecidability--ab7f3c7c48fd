module

public import Undec.Core.Holant.Problem.PlanarPottsSeriesOutputPairIncidence

/-!
# Classifier images of public series path edges

These endpoint formulas compare the public paired darts with the
abstract edge-occurrence series graph. The public smaller-dart
representative points from source to target only at path position zero;
the other positions point in the reverse direction.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open EdgeOccurrenceGraph

theorem seriesOutputClassifiedPair_zero
    (input : PlanarPottsInput)
    (edge : Fin (planarPottsSortedEdgeRepresentatives input.val).length) :
    seriesOutputDartVertex input 0
        (seriesOutputRepresentative input 0 edge ⟨0, by omega⟩) =
      Sum.inl ((planarPottsSortedOccurrenceGraph input).source edge) ∧
    seriesOutputDartVertex input 0
        ((seriesSubdivideAllPlanarPottsInput input 0).val.pairing
          (seriesOutputRepresentative input 0 edge ⟨0, by omega⟩)) =
      Sum.inl ((planarPottsSortedOccurrenceGraph input).target edge) := by
  constructor
  · rw [seriesOutputRepresentative_first,
      seriesOutputDartVertex_old]
    rfl
  · rw [seriesOutputPair_zero,
      seriesOutputDartVertex_old]
    rfl

theorem seriesOutputClassifiedPair_first_succ
    (input : PlanarPottsInput) (k : ℕ)
    (edge : Fin (planarPottsSortedEdgeRepresentatives input.val).length) :
    seriesOutputDartVertex input (k + 1)
        (seriesOutputRepresentative input (k + 1) edge
          ⟨0, by omega⟩) =
      Sum.inl ((planarPottsSortedOccurrenceGraph input).source edge) ∧
    seriesOutputDartVertex input (k + 1)
        ((seriesSubdivideAllPlanarPottsInput input (k + 1)).val.pairing
          (seriesOutputRepresentative input (k + 1) edge
            ⟨0, by omega⟩)) =
      Sum.inr (edge, ⟨0, by omega⟩) := by
  constructor
  · rw [seriesOutputRepresentative_first,
      seriesOutputDartVertex_old]
    rfl
  · rw [seriesOutputPair_first_succ,
      seriesOutputDartVertex_blockRoot]
    congr 2
    apply Fin.ext
    change k + 1 - k - 1 = 0
    omega

theorem seriesOutputClassifiedPair_last_succ
    (input : PlanarPottsInput) (k : ℕ)
    (edge : Fin (planarPottsSortedEdgeRepresentatives input.val).length) :
    seriesOutputDartVertex input (k + 1)
        (seriesOutputRepresentative input (k + 1) edge
          ⟨k + 1, by omega⟩) =
      Sum.inl ((planarPottsSortedOccurrenceGraph input).target edge) ∧
    seriesOutputDartVertex input (k + 1)
        ((seriesSubdivideAllPlanarPottsInput input (k + 1)).val.pairing
          (seriesOutputRepresentative input (k + 1) edge
            ⟨k + 1, by omega⟩)) =
      Sum.inr (edge, ⟨k, by omega⟩) := by
  constructor
  · rw [seriesOutputRepresentative_last_succ,
      seriesOutputDartVertex_old]
    rfl
  · rw [seriesOutputPair_last_succ,
      seriesOutputDartVertex_blockLeaf]
    congr 2

theorem seriesOutputClassifiedPair_interior
    (input : PlanarPottsInput) (k : ℕ)
    (edge : Fin (planarPottsSortedEdgeRepresentatives input.val).length)
    (position : Fin (k + 2))
    (hfirst : position.val ≠ 0)
    (hlast : position.val ≠ k + 1) :
    seriesOutputDartVertex input (k + 1)
        (seriesOutputRepresentative input (k + 1) edge position) =
      Sum.inr (edge, ⟨position.val, by omega⟩) ∧
    seriesOutputDartVertex input (k + 1)
        ((seriesSubdivideAllPlanarPottsInput input (k + 1)).val.pairing
          (seriesOutputRepresentative input (k + 1) edge position)) =
      Sum.inr (edge, ⟨position.val - 1, by omega⟩) := by
  constructor
  · rw [seriesOutputRepresentative_interior input k edge position
      hfirst hlast, seriesOutputDartVertex_blockRoot]
    congr 2
    apply Fin.ext
    change k + 1 - (k + 1 - position.val - 1) - 1 =
      position.val
    omega
  · rw [seriesOutputPair_interior input k edge position
      hfirst hlast, seriesOutputDartVertex_blockLeaf]
    congr 2
    apply Fin.ext
    change k + 1 - (k + 1 - position.val) - 1 =
      position.val - 1
    omega

/-- The classified public paired edge has exactly the endpoints of
the matching abstract series edge. At nonzero path positions the
public representative traverses the edge in reverse. -/
theorem seriesOutputClassifiedPair
    (input : PlanarPottsInput) (k : ℕ)
    (edge : Fin (planarPottsSortedEdgeRepresentatives input.val).length)
    (position : Fin (k + 1)) :
    let output := seriesSubdivideAllPlanarPottsInput input k
    let graph := (planarPottsSortedOccurrenceGraph input).seriesStretch k
    if position.val = 0 then
      seriesOutputDartVertex input k
          (seriesOutputRepresentative input k edge position) =
            graph.source (edge, position) ∧
        seriesOutputDartVertex input k
          (output.val.pairing
            (seriesOutputRepresentative input k edge position)) =
              graph.target (edge, position)
    else
      seriesOutputDartVertex input k
          (seriesOutputRepresentative input k edge position) =
            graph.target (edge, position) ∧
        seriesOutputDartVertex input k
          (output.val.pairing
            (seriesOutputRepresentative input k edge position)) =
              graph.source (edge, position) := by
  cases k with
  | zero =>
    have hposition : position = ⟨0, by omega⟩ :=
      Fin.ext (by omega)
    subst position
    simpa [EdgeOccurrenceGraph.seriesStretch] using
      seriesOutputClassifiedPair_zero input edge
  | succ k =>
    by_cases hfirst : position.val = 0
    · have hposition : position = ⟨0, by omega⟩ :=
        Fin.ext hfirst
      rw [hposition]
      simpa [EdgeOccurrenceGraph.seriesStretch] using
        seriesOutputClassifiedPair_first_succ input k edge
    · by_cases hlast : position.val = k + 1
      · have hposition : position = ⟨k + 1, by omega⟩ :=
          Fin.ext hlast
        rw [hposition]
        simpa [EdgeOccurrenceGraph.seriesStretch] using
          seriesOutputClassifiedPair_last_succ input k edge
      · have hposNe : position ≠ 0 := by
          intro heq
          exact hfirst (congrArg Fin.val heq)
        simpa [EdgeOccurrenceGraph.seriesStretch,
          hfirst, hlast, hposNe] using
          seriesOutputClassifiedPair_interior input k edge position
            hfirst hlast

end Undec.Core.Holant.Problem
