module

public import Undec.Core.Holant.Problem.PlanarPottsRadialE5RedPathEndpoints
public import Undec.Core.Holant.Problem.PlanarPottsSelectedDartDegreeOneBridge

/-!
# Counting selected edges on the physical E5 red paths

A nonzero public flow term selects either all or none of the edges
on each named red path. The path indices are injective, so its red
selected-edge count is the number of selected red sites times the
physical path length. Loops and parallel edges remain separate sites.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open scoped Classical

/-- A red site is selected when the first edge of its physical path
is selected in the public sorted output edge list. -/
noncomputable def radialE5SelectedRedSites
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (selectedEdges : Finset (Fin
      (planarPottsSortedEdgeRepresentatives
        (radialSourceE5Input source k hk).val).length)) :
    Finset (Fin (source.val.edgeCount * (2 * k * (k + 1)))) :=
  Finset.univ.filter fun redSite =>
    radialE5RedPathEdgeIndex source k hk redSite
      ⟨0, by have hp := radialE5RedExtra_pos source k hk; omega⟩ ∈
      selectedEdges

/-- For a nonzero flow term, the selected status of any public red
path edge equals that of the first edge of the same path. -/
theorem radialE5RedPathEdgeIndex_mem_iff_selectedSite_of_nonzero_flow
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (q : ℤ)
    (selectedEdges : Finset (Fin
      (planarPottsSortedEdgeRepresentatives
        (radialSourceE5Input source k hk).val).length))
    (redSite : Fin (source.val.edgeCount * (2 * k * (k + 1))))
    (position : Fin (pottsE5RedPathLength k source.val.edgeCount - 1 + 1))
    (hnonzero :
      flowSupportCoefficient q
        (planarPottsSubsetGraphicRank (radialSourceE5Input source k hk))
        (planarPottsSortedSelectedDarts
          (radialSourceE5Input source k hk) selectedEdges) ≠ 0) :
    radialE5RedPathEdgeIndex source k hk redSite position ∈
        selectedEdges ↔
      redSite ∈ radialE5SelectedRedSites source k hk selectedEdges := by
  let first : Fin (pottsE5RedPathLength k source.val.edgeCount - 1 + 1) :=
    ⟨0, by have hp := radialE5RedExtra_pos source k hk; omega⟩
  have hfirst : redSite ∈
      radialE5SelectedRedSites source k hk selectedEdges ↔
      radialE5RedPathEdgeIndex source k hk redSite first ∈
        selectedEdges := by
    simp only [radialE5SelectedRedSites, Finset.mem_filter,
      Finset.mem_univ, true_and]
    rfl
  rw [hfirst]
  rcases radialE5PublicSelectedRedPath_indices_all_or_none_of_nonzero_flow
      source k hk q selectedEdges redSite hnonzero with hall | hnone
  · exact iff_of_true (hall position) (hall first)
  · exact iff_of_false (hnone position) (hnone first)

/-- Exactly the selected red-site fibers constitute the selected
portion of the complete public red-path index image. -/
theorem radialE5SelectedRedPathIndices_eq_image_of_nonzero_flow
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (q : ℤ)
    (selectedEdges : Finset (Fin
      (planarPottsSortedEdgeRepresentatives
        (radialSourceE5Input source k hk).val).length))
    (hnonzero :
      flowSupportCoefficient q
        (planarPottsSubsetGraphicRank (radialSourceE5Input source k hk))
        (planarPottsSortedSelectedDarts
          (radialSourceE5Input source k hk) selectedEdges) ≠ 0) :
    ((Finset.univ : Finset
      (Fin (source.val.edgeCount * (2 * k * (k + 1))) ×
        Fin (pottsE5RedPathLength k source.val.edgeCount - 1 + 1))).image
      (fun occurrence => radialE5RedPathEdgeIndex source k hk
        occurrence.1 occurrence.2)) ∩ selectedEdges =
      ((radialE5SelectedRedSites source k hk selectedEdges).product
        Finset.univ).image
      (fun occurrence => radialE5RedPathEdgeIndex source k hk
        occurrence.1 occurrence.2) := by
  ext index
  constructor
  · intro hselected
    obtain ⟨⟨redSite, position⟩, _, rfl⟩ :=
      Finset.mem_image.mp (Finset.mem_inter.mp hselected).1
    have hsite :=
      (radialE5RedPathEdgeIndex_mem_iff_selectedSite_of_nonzero_flow
        source k hk q selectedEdges redSite position hnonzero).mp
        (Finset.mem_inter.mp hselected).2
    exact Finset.mem_image.mpr
      ⟨(redSite, position), Finset.mem_product.mpr
        ⟨hsite, Finset.mem_univ _⟩, rfl⟩
  · intro hselected
    obtain ⟨⟨redSite, position⟩, hpair, rfl⟩ :=
      Finset.mem_image.mp hselected
    have hsite := (Finset.mem_product.mp hpair).1
    apply Finset.mem_inter.mpr
    constructor
    · exact Finset.mem_image.mpr
        ⟨(redSite, position), Finset.mem_univ _, rfl⟩
    · exact
        (radialE5RedPathEdgeIndex_mem_iff_selectedSite_of_nonzero_flow
          source k hk q selectedEdges redSite position hnonzero).mpr hsite

/-- The selected red contribution to any nonzero public flow term is
an exact multiple of the physical red-path length. -/
theorem radialE5SelectedRedPathIndices_card_of_nonzero_flow
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (q : ℤ)
    (selectedEdges : Finset (Fin
      (planarPottsSortedEdgeRepresentatives
        (radialSourceE5Input source k hk).val).length))
    (hnonzero :
      flowSupportCoefficient q
        (planarPottsSubsetGraphicRank (radialSourceE5Input source k hk))
        (planarPottsSortedSelectedDarts
          (radialSourceE5Input source k hk) selectedEdges) ≠ 0) :
    (((Finset.univ : Finset
      (Fin (source.val.edgeCount * (2 * k * (k + 1))) ×
        Fin (pottsE5RedPathLength k source.val.edgeCount - 1 + 1))).image
      (fun occurrence => radialE5RedPathEdgeIndex source k hk
        occurrence.1 occurrence.2)) ∩ selectedEdges).card =
      (radialE5SelectedRedSites source k hk selectedEdges).card *
        (pottsE5RedPathLength k source.val.edgeCount - 1 + 1) := by
  rw [radialE5SelectedRedPathIndices_eq_image_of_nonzero_flow
    source k hk q selectedEdges hnonzero]
  rw [Finset.card_image_of_injective _
    (radialE5RedPathEdgeIndex_injective source k hk)]
  simp

end Undec.Core.Holant.Problem
