module

public import Undec.Core.Holant.Problem.PlanarPottsRadialE5DegreeBarrier

/-!
# Selected red legs at the old E5 blue vertices

Every compact red dart belongs to one explicitly numbered red site
or its compact mate. The two public endpoint representatives of that
site's stretched path are exactly these old darts. Consequently an
all-red public edge selection selects the physical red leg at every
old trivalent tile vertex.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open scoped Classical

/-- Membership of an explicitly scheduled compact red site gives
its canonical numeric red-site index. -/
theorem radialE5RedSiteAt_covers_mem
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (site : Fin
      (radialSourceJoinedMap source.val source.property.1 k hk).dartCount)
    (hsite : site ∈ radialSourceJoinedExplicitRedEdgeSites
      source.val source.property.1 k hk) :
    ∃ redSite : Fin (source.val.edgeCount * (2 * k * (k + 1))),
      radialE5RedSiteAt source k hk redSite = site := by
  obtain ⟨index, hindex⟩ := List.mem_iff_get.mp hsite
  let redSite : Fin (source.val.edgeCount * (2 * k * (k + 1))) :=
    Fin.cast (radialSourceJoinedExplicitRedEdgeSites_length
      source.val source.property.1 k hk) index
  refine ⟨redSite, ?_⟩
  simpa [radialE5RedSiteAt, redSite] using hindex

/-- A selected official sorted red-path index selects its canonical
smaller paired-edge dart in the physical pairing-closed lift. -/
theorem radialE5RedPathRepresentative_mem_pairedSelection
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (selectedEdges : Finset (Fin
      (planarPottsSortedEdgeRepresentatives
        (radialSourceE5Input source k hk).val).length))
    (redSite : Fin (source.val.edgeCount * (2 * k * (k + 1))))
    (position : Fin (pottsE5RedPathLength k source.val.edgeCount - 1 + 1))
    (hselected : radialE5RedPathEdgeIndex source k hk redSite position ∈
      selectedEdges) :
    radialE5RedPathEdgeRepresentative source k hk redSite position ∈
      pairedDartSelection (radialSourceE5Input source k hk)
        (selectedSortedRepresentativeDarts
          (radialSourceE5Input source k hk) selectedEdges) := by
  have hselected' :=
    (pairedDartSelection_sortedRepresentative_iff
      (radialSourceE5Input source k hk) selectedEdges
      (radialE5RedPathEdgeIndex source k hk redSite position)).mpr
      hselected
  rw [radialE5RedPathEdgeIndex_get] at hselected'
  exact hselected'

/-- When all named public red-path indices are selected, every old
compact red dart is selected in the physical pairing-closed lift. -/
theorem radialE5OldRedDart_mem_pairedSelection_of_allRed
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (selectedEdges : Finset (Fin
      (planarPottsSortedEdgeRepresentatives
        (radialSourceE5Input source k hk).val).length))
    (hall : radialE5AllRedPathIndices source k hk ⊆ selectedEdges)
    (dart : Fin
      (radialSourceJoinedMap source.val source.property.1 k hk).dartCount)
    (hred : radialSourceJoinedDartIsRed
      source.val source.property.1 k hk dart = true) :
    radialE5OldDart source k hk dart ∈
      pairedDartSelection (radialSourceE5Input source k hk)
        (selectedSortedRepresentativeDarts
          (radialSourceE5Input source k hk) selectedEdges) := by
  obtain ⟨site, hsite, hcase⟩ :=
    radialSourceJoinedExplicitRedEdgeSites_covers_red
      source.val source.property.1 k hk dart hred
  obtain ⟨redSite, hsiteEq⟩ :=
    radialE5RedSiteAt_covers_mem source k hk site hsite
  let first : Fin (pottsE5RedPathLength k source.val.edgeCount - 1 + 1) :=
    ((⟨0, radialE5RedExtra_pos source k hk⟩ : Fin
      (pottsE5RedPathLength k source.val.edgeCount - 1)).castSucc)
  let last : Fin (pottsE5RedPathLength k source.val.edgeCount - 1 + 1) :=
    Fin.last (pottsE5RedPathLength k source.val.edgeCount - 1)
  rcases hcase with rfl | rfl
  · have hindex : radialE5RedPathEdgeIndex source k hk
        redSite last ∈ selectedEdges := by
      apply hall
      exact Finset.mem_image.mpr
        ⟨(redSite, last), Finset.mem_univ _, rfl⟩
    have hselected := radialE5RedPathRepresentative_mem_pairedSelection
      source k hk selectedEdges redSite last hindex
    simpa [last, radialE5RedPathEdgeRepresentative_last,
      hsiteEq] using hselected
  · have hindex : radialE5RedPathEdgeIndex source k hk
        redSite first ∈ selectedEdges := by
      apply hall
      exact Finset.mem_image.mpr
        ⟨(redSite, first), Finset.mem_univ _, rfl⟩
    have hselected := radialE5RedPathRepresentative_mem_pairedSelection
      source k hk selectedEdges redSite first hindex
    change radialE5RedPathEdgeRepresentative source k hk redSite
      ((⟨0, radialE5RedExtra_pos source k hk⟩ : Fin
        (pottsE5RedPathLength k source.val.edgeCount - 1)).castSucc) ∈
      pairedDartSelection (radialSourceE5Input source k hk)
        (selectedSortedRepresentativeDarts
          (radialSourceE5Input source k hk) selectedEdges) at hselected
    rw [radialE5RedPathEdgeRepresentative_first, hsiteEq] at hselected
    exact hselected

/-- Every old trivalent E5 tile vertex has its physical red leg
selected in a nonzero public flow term at the target degree. -/
theorem radialE5BlueMainRedDart_selected_of_target_degree_nonzero_flow
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (q : ℤ)
    (selectedEdges : Finset (Fin
      (planarPottsSortedEdgeRepresentatives
        (radialSourceE5Input source k hk).val).length))
    (hdegree : selectedEdges.card =
      pottsE5FlowTargetDegree k source.val.edgeCount)
    (hnonzero :
      flowSupportCoefficient q
        (planarPottsSubsetGraphicRank (radialSourceE5Input source k hk))
        (planarPottsSortedSelectedDarts
          (radialSourceE5Input source k hk) selectedEdges) ≠ 0)
    (tile : Fin source.val.edgeCount) (slot : RadialTileSlot k) :
    radialE5BlueMainDart source k hk tile slot 2 ∈
      pairedDartSelection (radialSourceE5Input source k hk)
        (selectedSortedRepresentativeDarts
          (radialSourceE5Input source k hk) selectedEdges) := by
  have hall :=
    radialE5AllRedPathIndices_subset_selected_of_target_degree_nonzero_flow
      source k hk q selectedEdges hdegree hnonzero
  let old := radialJoinedBlueSlotDart
    source.val source.property.1 k hk tile slot 2
  have hred : radialSourceJoinedDartIsRed
      source.val source.property.1 k hk old = true := by
    change radialSourceJoinedDartIsRed source.val source.property.1 k hk
      (radialJoinedMainDart source.val source.property.1 k hk tile
        ((radialTileVertexLabelEquiv k hk).symm slot) 2) = true
    exact (radialSourceJoinedMap_main_red_iff
      source.val source.property.1 k hk tile
      ((radialTileVertexLabelEquiv k hk).symm slot) 2).mpr rfl
  exact radialE5OldRedDart_mem_pairedSelection_of_allRed
    source k hk selectedEdges hall old hred

end Undec.Core.Holant.Problem
