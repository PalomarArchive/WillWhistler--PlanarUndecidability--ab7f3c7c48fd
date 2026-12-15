module

public import Undec.Core.Holant.Problem.PlanarPottsRadialE5RedPathClassifier
public import Undec.Core.Holant.Problem.FiniteMultigraphSeriesNoDegreeOne
public import Undec.Core.Holant.Problem.PlanarPottsRepresentativeIndex
public import Undec.Core.Holant.Problem.PlanarPottsSelectedGraphQuotient
public import Mathlib.Tactic

/-!
# Selected physical edges along one E5 red path

An edge selection is represented by its paired-dart closure. The
closure contains both darts of every selected public edge. At a new
two-dart vertex, absence of a selected degree-one dart equates the
selections on its two incident edges. The exact red-path pairing then
propagates this equality between consecutive blocks.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open EdgeOccurrenceGraph
open scoped Classical

/-- Both darts of an edge receive the same selection status, even if
the input set uses only one representative of that edge. -/
noncomputable def pairedDartSelection
    (input : PlanarPottsInput)
    (selectedRepresentatives : Finset (Fin input.val.dartCount)) :
    Finset (Fin input.val.dartCount) :=
  Finset.univ.filter fun dart =>
    min dart (input.val.pairing dart) ∈ selectedRepresentatives

theorem pairedDartSelection_pairing_iff
    (input : PlanarPottsInput)
    (selectedRepresentatives : Finset (Fin input.val.dartCount))
    (dart : Fin input.val.dartCount) :
    input.val.pairing dart ∈
        pairedDartSelection input selectedRepresentatives ↔
      dart ∈ pairedDartSelection input selectedRepresentatives := by
  simp only [pairedDartSelection, Finset.mem_filter,
    Finset.mem_univ, true_and]
  rw [input.property.1.2.1 dart]
  rw [min_comm (input.val.pairing dart) dart]

/-- A selected degree-one dart at a physical vertex is the unique
selected dart in that rotation orbit. -/
def HasSelectedDartDegreeOneAt
    (input : PlanarPottsInput)
    (selectedDarts : Finset (Fin input.val.dartCount))
    (vertexDart : Fin input.val.dartCount) : Prop :=
  let rotation := input.val.rotationPermutation input.property.1
  ∃ chosen ∈ selectedDarts,
    canonicalOrbitIndex rotation chosen =
      canonicalOrbitIndex rotation vertexDart ∧
      ∀ other ∈ selectedDarts,
        canonicalOrbitIndex rotation other =
          canonicalOrbitIndex rotation vertexDart → other = chosen

/-- The orbit of an appended E5 red block contains exactly its low
and high darts. -/
theorem radialE5RedBlock_orbit_iff
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (redSite : Fin (source.val.edgeCount * (2 * k * (k + 1))))
    (step : Fin (pottsE5RedPathLength k source.val.edgeCount - 1))
    (dart : Fin (radialSourceE5Input source k hk).val.dartCount) :
    let input := radialSourceE5Input source k hk
    let rotation := input.val.rotationPermutation input.property.1
    canonicalOrbitIndex rotation dart =
        canonicalOrbitIndex rotation
          (radialE5RedBlockRoot source k hk redSite step) ↔
      dart = radialE5RedBlockRoot source k hk redSite step ∨
        dart = radialE5RedBlockLeaf source k hk redSite step := by
  let input := radialSourceE5Input source k hk
  let rotation := input.val.rotationPermutation input.property.1
  let root := radialE5RedBlockRoot source k hk redSite step
  let leaf := radialE5RedBlockLeaf source k hk redSite step
  have hroot : rotation root = leaf := by
    exact radialE5RedBlock_rotation_root source k hk redSite step
  have hleaf : rotation leaf = root := by
    exact radialE5RedBlock_rotation_leaf source k hk redSite step
  have htwo : rotation (rotation root) = root := by
    rw [hroot, hleaf]
  constructor
  · intro heq
    have hcycle := (canonicalOrbitIndex_eq_iff_sameCycle
      rotation dart root).mp heq
    obtain ⟨power, hpower⟩ := hcycle.symm
    rcases Equiv.Perm.zpow_apply_eq_of_apply_apply_eq_self
      htwo power with h | h
    · exact Or.inl (hpower.symm.trans h)
    · exact Or.inr (hpower.symm.trans (h.trans hroot))
  · rintro (rfl | rfl)
    · rfl
    · apply (canonicalOrbitIndex_eq_iff_sameCycle
        rotation leaf root).mpr
      have hcycle : rotation.SameCycle root leaf :=
        ⟨1, by simpa using hroot⟩
      exact hcycle.symm

theorem radialE5RedBlock_root_ne_leaf
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (redSite : Fin (source.val.edgeCount * (2 * k * (k + 1))))
    (step : Fin (pottsE5RedPathLength k source.val.edgeCount - 1)) :
    radialE5RedBlockRoot source k hk redSite step ≠
      radialE5RedBlockLeaf source k hk redSite step := by
  intro heq
  have hval := congrArg Fin.val heq
  rw [radialE5RedBlockRoot_val,
    radialE5RedBlockLeaf_val] at hval
  omega

/-- At a physical new degree-two vertex, absence of a selected
degree-one dart makes the two incident edge selections agree. -/
theorem radialE5RedBlock_selection_iff
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (redSite : Fin (source.val.edgeCount * (2 * k * (k + 1))))
    (step : Fin (pottsE5RedPathLength k source.val.edgeCount - 1))
    (selectedDarts : Finset
      (Fin (radialSourceE5Input source k hk).val.dartCount))
    (hno : ¬ HasSelectedDartDegreeOneAt
      (radialSourceE5Input source k hk) selectedDarts
      (radialE5RedBlockRoot source k hk redSite step)) :
    radialE5RedBlockRoot source k hk redSite step ∈ selectedDarts ↔
      radialE5RedBlockLeaf source k hk redSite step ∈ selectedDarts := by
  let root := radialE5RedBlockRoot source k hk redSite step
  let leaf := radialE5RedBlockLeaf source k hk redSite step
  have hne : root ≠ leaf :=
    radialE5RedBlock_root_ne_leaf source k hk redSite step
  have horbit (dart : Fin (radialSourceE5Input source k hk).val.dartCount) :
      canonicalOrbitIndex
          ((radialSourceE5Input source k hk).val.rotationPermutation
            (radialSourceE5Input source k hk).property.1) dart =
        canonicalOrbitIndex
          ((radialSourceE5Input source k hk).val.rotationPermutation
            (radialSourceE5Input source k hk).property.1) root ↔
      dart = root ∨ dart = leaf :=
    radialE5RedBlock_orbit_iff source k hk redSite step dart
  constructor
  · intro hroot
    by_contra hleaf
    apply hno
    refine ⟨root, hroot, rfl, ?_⟩
    intro other hselected hsame
    rcases (horbit other).mp hsame with h | h
    · exact h
    · rw [h] at hselected
      exact False.elim (hleaf hselected)
  · intro hleaf
    by_contra hroot
    apply hno
    refine ⟨leaf, hleaf, ?_, ?_⟩
    · exact (horbit leaf).mpr (Or.inr rfl)
    · intro other hselected hsame
      rcases (horbit other).mp hsame with h | h
      · rw [h] at hselected
        exact False.elim (hroot hselected)
      · exact h

/-- Every E5 red path has at least one appended block. -/
theorem radialE5RedExtra_pos
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k) :
    0 < pottsE5RedPathLength k source.val.edgeCount - 1 := by
  have hsource : 0 < source.val.edgeCount := by
    have hpositive := source.property.2.1
    rw [MapCode.dartCount_eq_two_mul_edgeCount
      source.val source.property.1] at hpositive
    omega
  have hmul : 0 < k ^ 2 * source.val.edgeCount :=
    Nat.mul_pos (pow_pos hk _) hsource
  unfold pottsE5RedPathLength
  rw [Nat.mul_assoc]
  omega

/-- A named physical edge on a red path. Earlier positions use the
high dart of their block; the final position uses the last low dart. -/
noncomputable def radialE5RedPathEdgeDart
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (redSite : Fin (source.val.edgeCount * (2 * k * (k + 1))))
    (position : Fin (pottsE5RedPathLength k source.val.edgeCount - 1 + 1)) :
    Fin (radialSourceE5Input source k hk).val.dartCount :=
  if h : position.val < pottsE5RedPathLength k source.val.edgeCount - 1 then
    radialE5RedBlockLeaf source k hk redSite ⟨position.val, h⟩
  else
    radialE5RedBlockRoot source k hk redSite
      ⟨pottsE5RedPathLength k source.val.edgeCount - 1 - 1,
        by have hp := radialE5RedExtra_pos source k hk; omega⟩

/-- The canonical smaller dart of the actual output edge displayed
at a named red-path position. -/
noncomputable def radialE5RedPathEdgeRepresentative
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (redSite : Fin (source.val.edgeCount * (2 * k * (k + 1))))
    (position : Fin (pottsE5RedPathLength k source.val.edgeCount - 1 + 1)) :
    Fin (radialSourceE5Input source k hk).val.dartCount :=
  let output := radialSourceE5Input source k hk
  let dart := radialE5RedPathEdgeDart source k hk redSite position
  min dart (output.val.pairing dart)

/-- The named red-path representative belongs to the public map's
official paired-edge representative set. -/
theorem radialE5RedPathEdgeRepresentative_mem
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (redSite : Fin (source.val.edgeCount * (2 * k * (k + 1))))
    (position : Fin (pottsE5RedPathLength k source.val.edgeCount - 1 + 1)) :
    radialE5RedPathEdgeRepresentative source k hk redSite position ∈
      planarPottsEdgeRepresentatives
        (radialSourceE5Input source k hk).val := by
  let output := radialSourceE5Input source k hk
  let dart := radialE5RedPathEdgeDart source k hk redSite position
  have hne : dart ≠ output.val.pairing dart := by
    exact (output.property.1.2.2 dart).symm
  simp only [planarPottsEdgeRepresentatives, Finset.mem_filter,
    Finset.mem_univ, true_and]
  unfold radialE5RedPathEdgeRepresentative
  change min dart (output.val.pairing dart) <
    output.val.pairing (min dart (output.val.pairing dart))
  by_cases hlt : dart < output.val.pairing dart
  · have hmin : min dart (output.val.pairing dart) = dart :=
      min_eq_left hlt.le
    rw [hmin]
    exact hlt
  · have hlt' : output.val.pairing dart < dart :=
      lt_of_le_of_ne (le_of_not_gt hlt) hne.symm
    have hmin : min dart (output.val.pairing dart) =
        output.val.pairing dart := min_eq_right hlt'.le
    rw [hmin]
    rw [output.property.1.2.1]
    exact hlt'

/-- The position of a named red-path edge in the official sorted
output edge-occurrence list. -/
noncomputable def radialE5RedPathEdgeIndex
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (redSite : Fin (source.val.edgeCount * (2 * k * (k + 1))))
    (position : Fin (pottsE5RedPathLength k source.val.edgeCount - 1 + 1)) :
    Fin (planarPottsSortedEdgeRepresentatives
      (radialSourceE5Input source k hk).val).length :=
  ⟨(planarPottsSortedEdgeRepresentatives
      (radialSourceE5Input source k hk).val).idxOf
      (radialE5RedPathEdgeRepresentative source k hk redSite position),
    List.idxOf_lt_length_iff.mpr
      ((Finset.mem_sort (· ≤ ·)).mpr
        (radialE5RedPathEdgeRepresentative_mem source k hk
          redSite position))⟩

/-- The sorted edge occurrence at this index is exactly the actual
paired-dart representative of the named red-path edge. -/
theorem radialE5RedPathEdgeIndex_get
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (redSite : Fin (source.val.edgeCount * (2 * k * (k + 1))))
    (position : Fin (pottsE5RedPathLength k source.val.edgeCount - 1 + 1)) :
    (planarPottsSortedEdgeRepresentatives
      (radialSourceE5Input source k hk).val)[
        radialE5RedPathEdgeIndex source k hk redSite position] =
      radialE5RedPathEdgeRepresentative source k hk redSite position := by
  exact List.getElem_idxOf
    (radialE5RedPathEdgeIndex source k hk redSite position).isLt

theorem radialE5RedPathEdgeIndex_mem_iff
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (selectedEdges : Finset (Fin
      (planarPottsSortedEdgeRepresentatives
        (radialSourceE5Input source k hk).val).length))
    (redSite : Fin (source.val.edgeCount * (2 * k * (k + 1))))
    (position : Fin (pottsE5RedPathLength k source.val.edgeCount - 1 + 1)) :
    radialE5RedPathEdgeIndex source k hk redSite position ∈
        selectedEdges ↔
      radialE5RedPathEdgeRepresentative source k hk redSite position ∈
        planarPottsSortedSelectedDarts
          (radialSourceE5Input source k hk) selectedEdges := by
  constructor
  · intro hselected
    exact Finset.mem_image.mpr
      ⟨radialE5RedPathEdgeIndex source k hk redSite position,
        hselected, radialE5RedPathEdgeIndex_get source k hk
          redSite position⟩
  · intro hselected
    obtain ⟨other, hother, heq⟩ := Finset.mem_image.mp hselected
    have hindex : other =
        radialE5RedPathEdgeIndex source k hk redSite position := by
      apply planarPottsSortedRepresentative_injective
        (radialSourceE5Input source k hk)
      change (planarPottsSortedEdgeRepresentatives
          (radialSourceE5Input source k hk).val)[other] =
        (planarPottsSortedEdgeRepresentatives
          (radialSourceE5Input source k hk).val)[
            radialE5RedPathEdgeIndex source k hk redSite position]
      rw [radialE5RedPathEdgeIndex_get]
      exact heq
    exact hindex ▸ hother

theorem radialE5RedPathEdgeDart_selected_iff_representative
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (selectedRepresentatives : Finset
      (Fin (radialSourceE5Input source k hk).val.dartCount))
    (redSite : Fin (source.val.edgeCount * (2 * k * (k + 1))))
    (position : Fin (pottsE5RedPathLength k source.val.edgeCount - 1 + 1)) :
    radialE5RedPathEdgeDart source k hk redSite position ∈
        pairedDartSelection (radialSourceE5Input source k hk)
          selectedRepresentatives ↔
      radialE5RedPathEdgeRepresentative source k hk redSite position ∈
        selectedRepresentatives := by
  simp [pairedDartSelection, radialE5RedPathEdgeRepresentative]

@[simp] theorem radialE5RedPathEdgeDart_beforeLast
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (redSite : Fin (source.val.edgeCount * (2 * k * (k + 1))))
    (step : Fin (pottsE5RedPathLength k source.val.edgeCount - 1)) :
    radialE5RedPathEdgeDart source k hk redSite step.castSucc =
      radialE5RedBlockLeaf source k hk redSite step := by
  unfold radialE5RedPathEdgeDart
  simp only [Fin.val_castSucc, dite_eq_left step.isLt]

@[simp] theorem radialE5RedPathEdgeDart_last
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (redSite : Fin (source.val.edgeCount * (2 * k * (k + 1)))) :
    radialE5RedPathEdgeDart source k hk redSite
      (Fin.last (pottsE5RedPathLength k source.val.edgeCount - 1)) =
    radialE5RedBlockRoot source k hk redSite
      ⟨pottsE5RedPathLength k source.val.edgeCount - 1 - 1,
        by have hp := radialE5RedExtra_pos source k hk; omega⟩ := by
  unfold radialE5RedPathEdgeDart
  simp

/-- Consecutive named physical red-path edges have the same selected
status when their intervening two-dart vertex has no selected degree
one. -/
theorem radialE5RedPathEdgeDart_adjacent_iff
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (selectedRepresentatives : Finset
      (Fin (radialSourceE5Input source k hk).val.dartCount))
    (redSite : Fin (source.val.edgeCount * (2 * k * (k + 1))))
    (step : Fin (pottsE5RedPathLength k source.val.edgeCount - 1))
    (hno : ¬ HasSelectedDartDegreeOneAt
      (radialSourceE5Input source k hk)
      (pairedDartSelection (radialSourceE5Input source k hk)
        selectedRepresentatives)
      (radialE5RedBlockRoot source k hk redSite step)) :
    radialE5RedPathEdgeDart source k hk redSite step.castSucc ∈
        pairedDartSelection (radialSourceE5Input source k hk)
          selectedRepresentatives ↔
      radialE5RedPathEdgeDart source k hk redSite step.succ ∈
        pairedDartSelection (radialSourceE5Input source k hk)
          selectedRepresentatives := by
  let selected := pairedDartSelection (radialSourceE5Input source k hk)
    selectedRepresentatives
  have hlocal := radialE5RedBlock_selection_iff
    source k hk redSite step selected hno
  rw [radialE5RedPathEdgeDart_beforeLast]
  by_cases hnext : step.val + 1 <
      pottsE5RedPathLength k source.val.edgeCount - 1
  · have hpair := pairedDartSelection_pairing_iff
      (radialSourceE5Input source k hk) selectedRepresentatives
      (radialE5RedBlockRoot source k hk redSite step)
    rw [radialE5RedBlockRoot_pairing_nextLeaf source k hk
      redSite step hnext] at hpair
    have hnextDart :
        radialE5RedPathEdgeDart source k hk redSite step.succ =
        radialE5RedBlockLeaf source k hk redSite
          ⟨step.val + 1, hnext⟩ := by
      unfold radialE5RedPathEdgeDart
      simp only [Fin.val_succ, dite_eq_left hnext]
    rw [hnextDart]
    exact hlocal.symm.trans hpair.symm
  · have hnextDart :
        radialE5RedPathEdgeDart source k hk redSite step.succ =
        radialE5RedBlockRoot source k hk redSite step := by
      unfold radialE5RedPathEdgeDart
      simp only [Fin.val_succ, dite_eq_right hnext]
      congr 1
      apply Fin.ext
      change pottsE5RedPathLength k source.val.edgeCount - 1 - 1 =
        step.val
      have hlt := step.isLt
      omega
    rw [hnextDart]
    exact hlocal.symm

/-- The compact red-edge occurrence graph, retaining the explicit
red-site order and the actual rotation-orbit endpoints. -/
noncomputable def radialE5CompactRedOccurrenceGraph
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k) :
    EdgeOccurrenceGraph
      (Fin (planarPottsCanonicalVertexCount
        (radialE5CompactInput source k hk)))
      (Fin (source.val.edgeCount * (2 * k * (k + 1)))) :=
  let compact := radialE5CompactInput source k hk
  let site (redSite : Fin (source.val.edgeCount * (2 * k * (k + 1)))) :=
    (radialSourceJoinedExplicitRedEdgeSites source.val
      source.property.1 k hk)[Fin.cast
        (radialSourceJoinedExplicitRedEdgeSites_length
          source.val source.property.1 k hk).symm redSite]
  { source := fun redSite =>
      canonicalOrbitIndex
        (compact.val.rotationPermutation compact.property.1)
        (site redSite)
    target := fun redSite =>
      canonicalOrbitIndex
        (compact.val.rotationPermutation compact.property.1)
        (compact.val.pairing (site redSite)) }

/-- Reindex a selected set of physical public edges along the named
red replacement paths. A series occurrence is selected exactly when
its displayed physical dart belongs to the pairing-closed selection. -/
noncomputable def radialE5RedSelectedSeries
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (selectedRepresentatives : Finset
      (Fin (radialSourceE5Input source k hk).val.dartCount)) :
    Finset (SeriesEdge
      (Fin (source.val.edgeCount * (2 * k * (k + 1))))
      (pottsE5RedPathLength k source.val.edgeCount - 1)) :=
  Finset.univ.filter fun occurrence =>
    radialE5RedPathEdgeDart source k hk occurrence.1 occurrence.2 ∈
      pairedDartSelection (radialSourceE5Input source k hk)
        selectedRepresentatives

@[simp] theorem radialE5RedSelectedSeries_mem
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (selectedRepresentatives : Finset
      (Fin (radialSourceE5Input source k hk).val.dartCount))
    (redSite : Fin (source.val.edgeCount * (2 * k * (k + 1))))
    (position : Fin (pottsE5RedPathLength k source.val.edgeCount - 1 + 1)) :
    (redSite, position) ∈
        radialE5RedSelectedSeries source k hk selectedRepresentatives ↔
      radialE5RedPathEdgeDart source k hk redSite position ∈
        pairedDartSelection (radialSourceE5Input source k hk)
          selectedRepresentatives := by
  simp [radialE5RedSelectedSeries]

/-- A physical no-degree-one resource yields no degree one in the
reindexed abstract series graph at the corresponding internal vertex. -/
theorem radialE5RedSelectedSeries_no_degreeOne
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (selectedRepresentatives : Finset
      (Fin (radialSourceE5Input source k hk).val.dartCount))
    (redSite : Fin (source.val.edgeCount * (2 * k * (k + 1))))
    (step : Fin (pottsE5RedPathLength k source.val.edgeCount - 1))
    (hno : ¬ HasSelectedDartDegreeOneAt
      (radialSourceE5Input source k hk)
      (pairedDartSelection (radialSourceE5Input source k hk)
        selectedRepresentatives)
      (radialE5RedBlockRoot source k hk redSite step)) :
    ¬ ((radialE5CompactRedOccurrenceGraph source k hk).seriesStretch
        (pottsE5RedPathLength k source.val.edgeCount - 1)).HasSelectedDegreeOneAt
      (radialE5RedSelectedSeries source k hk selectedRepresentatives)
      (Sum.inr (redSite, step)) := by
  apply EdgeOccurrenceGraph.seriesStretch_internal_no_degreeOne_of_iff
  simp only [seriesPathBefore, seriesPathAfter,
    radialE5RedSelectedSeries_mem]
  change radialE5RedPathEdgeDart source k hk redSite
        ⟨step.val, by omega⟩ ∈
        pairedDartSelection (radialSourceE5Input source k hk)
          selectedRepresentatives ↔
      radialE5RedPathEdgeDart source k hk redSite
        ⟨step.val + 1, by omega⟩ ∈
        pairedDartSelection (radialSourceE5Input source k hk)
          selectedRepresentatives
  simpa only [show (⟨step.val, by omega⟩ :
      Fin (pottsE5RedPathLength k source.val.edgeCount - 1 + 1)) =
      step.castSucc from Fin.ext rfl,
    show (⟨step.val + 1, by omega⟩ :
      Fin (pottsE5RedPathLength k source.val.edgeCount - 1 + 1)) =
      step.succ from Fin.ext rfl] using
    radialE5RedPathEdgeDart_adjacent_iff source k hk
      selectedRepresentatives redSite step hno

/-- Physical no-degree-one at each appended vertex makes every named
edge of one red replacement path selected, or every such edge absent.
The compact red occurrence graph supplies the source endpoints; its
series stretch supplies the formal all-or-none theorem. -/
theorem radialE5RedSelectedSeries_path_all_or_none
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (selectedRepresentatives : Finset
      (Fin (radialSourceE5Input source k hk).val.dartCount))
    (redSite : Fin (source.val.edgeCount * (2 * k * (k + 1))))
    (hno : ∀ step : Fin
      (pottsE5RedPathLength k source.val.edgeCount - 1),
      ¬ HasSelectedDartDegreeOneAt
        (radialSourceE5Input source k hk)
        (pairedDartSelection (radialSourceE5Input source k hk)
          selectedRepresentatives)
        (radialE5RedBlockRoot source k hk redSite step)) :
    (∀ position : Fin
      (pottsE5RedPathLength k source.val.edgeCount - 1 + 1),
      (redSite, position) ∈
        radialE5RedSelectedSeries source k hk selectedRepresentatives) ∨
      (∀ position : Fin
        (pottsE5RedPathLength k source.val.edgeCount - 1 + 1),
        (redSite, position) ∉
          radialE5RedSelectedSeries source k hk
            selectedRepresentatives) := by
  exact EdgeOccurrenceGraph.seriesStretch_path_all_or_none_of_no_degreeOne
    (radialE5CompactRedOccurrenceGraph source k hk)
    (pottsE5RedPathLength k source.val.edgeCount - 1)
    (radialE5RedSelectedSeries source k hk selectedRepresentatives)
    redSite (fun step =>
      radialE5RedSelectedSeries_no_degreeOne source k hk
        selectedRepresentatives redSite step (hno step))

/-- The all-or-none conclusion stated directly on the actual output
darts corresponding to one red path's paired-edge occurrences. -/
theorem radialE5RedPathEdgeDart_all_or_none
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (selectedRepresentatives : Finset
      (Fin (radialSourceE5Input source k hk).val.dartCount))
    (redSite : Fin (source.val.edgeCount * (2 * k * (k + 1))))
    (hno : ∀ step : Fin
      (pottsE5RedPathLength k source.val.edgeCount - 1),
      ¬ HasSelectedDartDegreeOneAt
        (radialSourceE5Input source k hk)
        (pairedDartSelection (radialSourceE5Input source k hk)
          selectedRepresentatives)
        (radialE5RedBlockRoot source k hk redSite step)) :
    (∀ position : Fin
      (pottsE5RedPathLength k source.val.edgeCount - 1 + 1),
      radialE5RedPathEdgeDart source k hk redSite position ∈
        pairedDartSelection (radialSourceE5Input source k hk)
          selectedRepresentatives) ∨
      (∀ position : Fin
        (pottsE5RedPathLength k source.val.edgeCount - 1 + 1),
        radialE5RedPathEdgeDart source k hk redSite position ∉
          pairedDartSelection (radialSourceE5Input source k hk)
            selectedRepresentatives) := by
  rcases radialE5RedSelectedSeries_path_all_or_none source k hk
      selectedRepresentatives redSite hno with hall | hnone
  · left
    intro position
    exact (radialE5RedSelectedSeries_mem source k hk
      selectedRepresentatives redSite position).mp (hall position)
  · right
    intro position hselected
    exact hnone position
      ((radialE5RedSelectedSeries_mem source k hk
        selectedRepresentatives redSite position).mpr hselected)

/-- Pairing-closed dart set associated to an official selected set of
sorted public E5 edge occurrences. -/
noncomputable def radialE5PublicSelectedDarts
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (selectedEdges : Finset (Fin
      (planarPottsSortedEdgeRepresentatives
        (radialSourceE5Input source k hk).val).length)) :
    Finset (Fin (radialSourceE5Input source k hk).val.dartCount) :=
  pairedDartSelection (radialSourceE5Input source k hk)
    (planarPottsSortedSelectedDarts
      (radialSourceE5Input source k hk) selectedEdges)

/-- For an official selected public edge subset, physical absence of
degree one at the path's appended vertices forces all its named edge
occurrences to be selected or all to be absent. -/
theorem radialE5PublicSelectedRedPath_all_or_none
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (selectedEdges : Finset (Fin
      (planarPottsSortedEdgeRepresentatives
        (radialSourceE5Input source k hk).val).length))
    (redSite : Fin (source.val.edgeCount * (2 * k * (k + 1))))
    (hno : ∀ step : Fin
      (pottsE5RedPathLength k source.val.edgeCount - 1),
      ¬ HasSelectedDartDegreeOneAt
        (radialSourceE5Input source k hk)
        (radialE5PublicSelectedDarts source k hk selectedEdges)
        (radialE5RedBlockRoot source k hk redSite step)) :
    (∀ position : Fin
      (pottsE5RedPathLength k source.val.edgeCount - 1 + 1),
      radialE5RedPathEdgeDart source k hk redSite position ∈
        radialE5PublicSelectedDarts source k hk selectedEdges) ∨
      (∀ position : Fin
        (pottsE5RedPathLength k source.val.edgeCount - 1 + 1),
        radialE5RedPathEdgeDart source k hk redSite position ∉
          radialE5PublicSelectedDarts source k hk selectedEdges) := by
  exact radialE5RedPathEdgeDart_all_or_none source k hk
    (planarPottsSortedSelectedDarts
      (radialSourceE5Input source k hk) selectedEdges)
    redSite hno

/-- The official representative form of the same physical
all-or-none theorem. Every named representative is certified to be
an edge representative by `radialE5RedPathEdgeRepresentative_mem`. -/
theorem radialE5PublicSelectedRedPath_representatives_all_or_none
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (selectedEdges : Finset (Fin
      (planarPottsSortedEdgeRepresentatives
        (radialSourceE5Input source k hk).val).length))
    (redSite : Fin (source.val.edgeCount * (2 * k * (k + 1))))
    (hno : ∀ step : Fin
      (pottsE5RedPathLength k source.val.edgeCount - 1),
      ¬ HasSelectedDartDegreeOneAt
        (radialSourceE5Input source k hk)
        (radialE5PublicSelectedDarts source k hk selectedEdges)
        (radialE5RedBlockRoot source k hk redSite step)) :
    (∀ position : Fin
      (pottsE5RedPathLength k source.val.edgeCount - 1 + 1),
      radialE5RedPathEdgeRepresentative source k hk redSite position ∈
        planarPottsSortedSelectedDarts
          (radialSourceE5Input source k hk) selectedEdges) ∨
      (∀ position : Fin
        (pottsE5RedPathLength k source.val.edgeCount - 1 + 1),
        radialE5RedPathEdgeRepresentative source k hk redSite position ∉
          planarPottsSortedSelectedDarts
            (radialSourceE5Input source k hk) selectedEdges) := by
  rcases radialE5PublicSelectedRedPath_all_or_none source k hk
      selectedEdges redSite hno with hall | hnone
  · left
    intro position
    exact (radialE5RedPathEdgeDart_selected_iff_representative
      source k hk _ redSite position).mp (hall position)
  · right
    intro position hselected
    exact hnone position
      ((radialE5RedPathEdgeDart_selected_iff_representative
        source k hk _ redSite position).mpr hselected)

end Undec.Core.Holant.Problem
