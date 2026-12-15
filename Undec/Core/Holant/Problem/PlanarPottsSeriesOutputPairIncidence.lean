module

public import Undec.Core.Holant.Problem.PlanarPottsSeriesOutputFibres

/-!
# Pairing incidence of output path-edge representatives

The public representative for a replacement-path edge is a smaller
numeric dart. At the first path position it points forward; at later
positions it points backward relative to the abstract series graph.
These exact pairing identities are the graph-level bridge required for
selected-component comparison.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open EdgeOccurrenceGraph

theorem seriesOutputRepresentative_first
    (input : PlanarPottsInput) (k : ℕ)
    (edge : Fin (planarPottsSortedEdgeRepresentatives input.val).length) :
    seriesOutputRepresentative input k edge ⟨0, by omega⟩ =
      (seriesSubdivideAllState input k).oldDart
        ((planarPottsSortedEdgeRepresentatives input.val).get edge) := by
  apply Fin.ext
  rw [seriesOutputRepresentative_val,
    seriesSubdivideAll_oldDart_val]
  simp

theorem seriesOutputRepresentative_last_succ
    (input : PlanarPottsInput) (k : ℕ)
    (edge : Fin (planarPottsSortedEdgeRepresentatives input.val).length) :
    seriesOutputRepresentative input (k + 1) edge
        ⟨k + 1, by omega⟩ =
      (seriesSubdivideAllState input (k + 1)).oldDart
        (input.val.pairing
          ((planarPottsSortedEdgeRepresentatives input.val).get edge)) := by
  apply Fin.ext
  rw [seriesOutputRepresentative_val,
    seriesSubdivideAll_oldDart_val]
  simp

theorem seriesOutputRepresentative_interior
    (input : PlanarPottsInput) (k : ℕ)
    (edge : Fin (planarPottsSortedEdgeRepresentatives input.val).length)
    (position : Fin (k + 2))
    (hfirst : position.val ≠ 0)
    (hlast : position.val ≠ k + 1) :
    seriesOutputRepresentative input (k + 1) edge position =
      seriesOutputBlockRoot input (k + 1) edge
        ⟨k + 1 - position.val - 1, by omega⟩ := by
  apply Fin.ext
  rw [seriesOutputRepresentative_val]
  simp only [ite_eq_right hfirst, ite_eq_right hlast]
  rfl

/-- At a nonempty stretch, the first representative pairs to the
newest append-block low dart. -/
theorem seriesOutputPair_first_succ
    (input : PlanarPottsInput) (k : ℕ)
    (edge : Fin (planarPottsSortedEdgeRepresentatives input.val).length) :
    (seriesSubdivideAllPlanarPottsInput input (k + 1)).val.pairing
      (seriesOutputRepresentative input (k + 1) edge
        ⟨0, by omega⟩) =
      seriesOutputBlockRoot input (k + 1) edge ⟨k, by omega⟩ := by
  let site := (planarPottsSortedEdgeRepresentatives input.val).get edge
  let processed := seriesSortedProcessed input edge
  let later := seriesSortedLater input edge
  have hsplit : planarPottsSortedEdgeRepresentatives input.val =
      processed ++ site :: later := seriesSorted_decomposition input edge
  rw [seriesOutputRepresentative_first]
  apply Fin.ext
  have hpair := seriesSortedGroup_final_pairing_site_val
    input k processed later site hsplit
  dsimp only at hpair
  rw [seriesSortedGroup_before_dartCount,
    seriesSortedProcessed_length] at hpair
  change ((seriesSubdivideAllPlanarPottsInput input (k + 1)).val.pairing
      ((seriesSubdivideAllState input (k + 1)).oldDart site)).val =
    input.val.dartCount + 2 * (edge.val * (k + 1) + k)
  omega

/-- At a nonempty stretch, the last representative is the original
opposite dart and pairs to the first append-block high dart. -/
theorem seriesOutputPair_last_succ
    (input : PlanarPottsInput) (k : ℕ)
    (edge : Fin (planarPottsSortedEdgeRepresentatives input.val).length) :
    (seriesSubdivideAllPlanarPottsInput input (k + 1)).val.pairing
      (seriesOutputRepresentative input (k + 1) edge
        ⟨k + 1, by omega⟩) =
      seriesOutputBlockLeaf input (k + 1) edge ⟨0, by omega⟩ := by
  let site := (planarPottsSortedEdgeRepresentatives input.val).get edge
  let processed := seriesSortedProcessed input edge
  let later := seriesSortedLater input edge
  have hsplit : planarPottsSortedEdgeRepresentatives input.val =
      processed ++ site :: later := seriesSorted_decomposition input edge
  rw [seriesOutputRepresentative_last_succ]
  apply Fin.ext
  have hpair := seriesSortedGroup_final_pairing_original_partner_val
    input k processed later site hsplit
  dsimp only at hpair
  rw [seriesSortedGroup_before_dartCount,
    seriesSortedProcessed_length] at hpair
  change ((seriesSubdivideAllPlanarPottsInput input (k + 1)).val.pairing
      ((seriesSubdivideAllState input (k + 1)).oldDart
        (input.val.pairing site))).val =
    input.val.dartCount + 2 * (edge.val * (k + 1)) + 1
  omega

/-- An interior representative pairs from block `t` to the high dart
of block `t+1`. -/
theorem seriesOutputPair_interior
    (input : PlanarPottsInput) (k : ℕ)
    (edge : Fin (planarPottsSortedEdgeRepresentatives input.val).length)
    (position : Fin (k + 2))
    (hfirst : position.val ≠ 0)
    (hlast : position.val ≠ k + 1) :
    (seriesSubdivideAllPlanarPottsInput input (k + 1)).val.pairing
      (seriesOutputRepresentative input (k + 1) edge position) =
      seriesOutputBlockLeaf input (k + 1) edge
        ⟨k + 1 - position.val, by omega⟩ := by
  let site := (planarPottsSortedEdgeRepresentatives input.val).get edge
  let processed := seriesSortedProcessed input edge
  let later := seriesSortedLater input edge
  have hsplit : planarPottsSortedEdgeRepresentatives input.val =
      processed ++ site :: later := seriesSorted_decomposition input edge
  let block : Fin (k + 1) :=
    ⟨k + 1 - position.val - 1, by omega⟩
  have hnext : block.val + 1 < k + 1 := by
    dsimp [block]
    omega
  rw [seriesOutputRepresentative_interior input k edge position
    hfirst hlast]
  apply Fin.ext
  have hpair := seriesSortedGroup_final_pairing_interior_val
    input k processed later site hsplit block hnext
  dsimp only at hpair
  rw [seriesSortedGroup_before_dartCount,
    seriesSortedProcessed_length] at hpair
  have hroot : seriesSortedGroup_outputRoot input (k + 1)
      processed later site hsplit block =
      seriesOutputBlockRoot input (k + 1) edge block := by
    apply Fin.ext
    rw [seriesSortedGroup_outputRoot_val]
    rw [show processed.length = edge.val from
      seriesSortedProcessed_length input edge]
    rfl
  rw [hroot] at hpair
  change ((seriesSubdivideAllPlanarPottsInput input (k + 1)).val.pairing
      (seriesOutputBlockRoot input (k + 1) edge block)).val =
    input.val.dartCount + 2 *
      (edge.val * (k + 1) + (k + 1 - position.val)) + 1
  have hblockVal : block.val + 1 = k + 1 - position.val := by
    dsimp [block]
    omega
  omega

/-- With zero subdivisions, the sole output representative retains
the original paired edge. -/
theorem seriesOutputPair_zero
    (input : PlanarPottsInput)
    (edge : Fin (planarPottsSortedEdgeRepresentatives input.val).length) :
    (seriesSubdivideAllPlanarPottsInput input 0).val.pairing
      (seriesOutputRepresentative input 0 edge ⟨0, by omega⟩) =
    (seriesSubdivideAllState input 0).oldDart
      (input.val.pairing
        ((planarPottsSortedEdgeRepresentatives input.val).get edge)) := by
  have hsites : seriesSubdivisionSites input 0 = [] := by
    unfold seriesSubdivisionSites
    exact List.flatMap_eq_nil_iff.mpr (by intros; rfl)
  have hstate : seriesSubdivideAllState input 0 =
      OriginalSeriesState.initial input := by
    unfold seriesSubdivideAllState
    rw [hsites]
    rfl
  rw [seriesOutputRepresentative_first]
  apply Fin.ext
  change (((seriesSubdivideAllState input 0).input.val.pairing
      ((seriesSubdivideAllState input 0).oldDart
        ((planarPottsSortedEdgeRepresentatives input.val).get edge))).val) =
    ((seriesSubdivideAllState input 0).oldDart
      (input.val.pairing
        ((planarPottsSortedEdgeRepresentatives input.val).get edge))).val
  rw [hstate]
  rfl

end Undec.Core.Holant.Problem
