module

public import Undec.Core.Holant.Problem.PlanarPottsSeriesSubdivideAll
public import Undec.Core.Holant.Problem.PlanarPottsRepresentativeCount

/-!
# Rotation entries retained by the public series writer

Each subdivision appends one isolated two-dart rotation cycle and
leaves every prior rotation entry unchanged. This module proves the
preservation theorem for an arbitrary suffix of the writer's site list.
It gives the old-dart part of the eventual output vertex classifier.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source

namespace OriginalSeriesState

/-- Include an existing numeric dart into the output of a sequence of
series subdivisions. -/
def runExistingDart {n : ℕ} (state : OriginalSeriesState n)
    (sites : List (Fin n))
    (dart : Fin state.input.val.dartCount) :
    Fin (run sites state).input.val.dartCount :=
  ⟨dart.val, by rw [run_dartCount]; omega⟩

@[simp] theorem runExistingDart_val {n : ℕ}
    (state : OriginalSeriesState n) (sites : List (Fin n))
    (dart : Fin state.input.val.dartCount) :
    (runExistingDart state sites dart).val = dart.val := rfl

private theorem runExistingDart_cons {n : ℕ}
    (state : OriginalSeriesState n)
    (site : Fin n) (rest : List (Fin n))
    (dart : Fin state.input.val.dartCount) :
    runExistingDart state (site :: rest) dart =
      runExistingDart (state.step site) rest
        (pendantOldDart state.input.val dart) := by
  apply Fin.ext
  rfl

/-- The entire all-edge fold retains each pre-existing rotation entry.
This includes blocks appended by earlier subdivisions. -/
theorem run_rotation_existing {n : ℕ}
    (state : OriginalSeriesState n)
    (sites : List (Fin n))
    (dart : Fin state.input.val.dartCount) :
    (run sites state).input.val.rotation
      (runExistingDart state sites dart) =
    runExistingDart state sites (state.input.val.rotation dart) := by
  induction sites generalizing state with
  | nil => rfl
  | cons site rest ih =>
    rw [runExistingDart_cons, runExistingDart_cons]
    have hstep :
        (state.step site).input.val.rotation
          (pendantOldDart state.input.val dart) =
        pendantOldDart state.input.val
          (state.input.val.rotation dart) :=
      seriesSubdivideRotation_old state.input.val dart
    have htail := ih (state.step site)
      (pendantOldDart state.input.val dart)
    simpa only [run_cons, hstep] using htail

/-- A newly appended low dart remains paired with its high dart by
rotation after every later subdivision. -/
theorem run_rotation_appended_root {n : ℕ}
    (state : OriginalSeriesState n) (site : Fin n)
    (rest : List (Fin n)) :
    (run rest (state.step site)).input.val.rotation
      (runExistingDart (state.step site) rest
        (pendantRootDart state.input.val)) =
    runExistingDart (state.step site) rest
      (pendantLeafDart state.input.val) := by
  have h := run_rotation_existing (state.step site) rest
    (pendantRootDart state.input.val)
  have hrot :
      (state.step site).input.val.rotation
        (pendantRootDart state.input.val) =
      pendantLeafDart state.input.val :=
    seriesSubdivideRotation_root state.input.val
  rw [hrot] at h
  exact h

/-- The other half of the appended rotation two-cycle also survives
every later subdivision. -/
theorem run_rotation_appended_leaf {n : ℕ}
    (state : OriginalSeriesState n) (site : Fin n)
    (rest : List (Fin n)) :
    (run rest (state.step site)).input.val.rotation
      (runExistingDart (state.step site) rest
        (pendantLeafDart state.input.val)) =
    runExistingDart (state.step site) rest
      (pendantRootDart state.input.val) := by
  have h := run_rotation_existing (state.step site) rest
    (pendantLeafDart state.input.val)
  have hrot :
      (state.step site).input.val.rotation
        (pendantLeafDart state.input.val) =
      pendantRootDart state.input.val :=
    seriesSubdivideRotation_leaf state.input.val
  rw [hrot] at h
  exact h

/-- The low dart appended by site-list entry `index`, numbered from
zero. -/
def runAppendedRoot {n : ℕ} (state : OriginalSeriesState n)
    (sites : List (Fin n)) (index : Fin sites.length) :
    Fin (run sites state).input.val.dartCount :=
  ⟨state.input.val.dartCount + 2 * index.val, by
    rw [run_dartCount]
    have := index.isLt
    omega⟩

/-- The high dart appended by site-list entry `index`. -/
def runAppendedLeaf {n : ℕ} (state : OriginalSeriesState n)
    (sites : List (Fin n)) (index : Fin sites.length) :
    Fin (run sites state).input.val.dartCount :=
  ⟨state.input.val.dartCount + 2 * index.val + 1, by
    rw [run_dartCount]
    have := index.isLt
    omega⟩

@[simp] theorem runAppendedRoot_val {n : ℕ}
    (state : OriginalSeriesState n) (sites : List (Fin n))
    (index : Fin sites.length) :
    (runAppendedRoot state sites index).val =
      state.input.val.dartCount + 2 * index.val := rfl

@[simp] theorem runAppendedLeaf_val {n : ℕ}
    (state : OriginalSeriesState n) (sites : List (Fin n))
    (index : Fin sites.length) :
    (runAppendedLeaf state sites index).val =
      state.input.val.dartCount + 2 * index.val + 1 := rfl

/-- Every appended block is a rotation two-cycle in the final map,
independently of which old edge each subdivision used. -/
theorem run_rotation_appended_root_at {n : ℕ}
    (state : OriginalSeriesState n) (sites : List (Fin n))
    (index : Fin sites.length) :
    (run sites state).input.val.rotation
      (runAppendedRoot state sites index) =
    runAppendedLeaf state sites index := by
  induction sites generalizing state with
  | nil => exact Fin.elim0 index
  | cons site rest ih =>
    cases index using Fin.cases with
    | zero =>
      have hroot :
          runAppendedRoot state (site :: rest) 0 =
            runExistingDart (state.step site) rest
              (pendantRootDart state.input.val) := by
        apply Fin.ext
        rfl
      have hleaf :
          runAppendedLeaf state (site :: rest) 0 =
            runExistingDart (state.step site) rest
              (pendantLeafDart state.input.val) := by
        apply Fin.ext
        rfl
      rw [hroot, hleaf]
      exact run_rotation_appended_root state site rest
    | succ index =>
      have hroot :
          runAppendedRoot state (site :: rest) index.succ =
            runAppendedRoot (state.step site) rest index := by
        apply Fin.ext
        simp only [runAppendedRoot_val, step_dartCount,
          Fin.val_succ]
        omega
      have hleaf :
          runAppendedLeaf state (site :: rest) index.succ =
            runAppendedLeaf (state.step site) rest index := by
        apply Fin.ext
        simp only [runAppendedLeaf_val, step_dartCount,
          Fin.val_succ]
        omega
      rw [hroot, hleaf]
      exact ih (state.step site) index

theorem run_rotation_appended_leaf_at {n : ℕ}
    (state : OriginalSeriesState n) (sites : List (Fin n))
    (index : Fin sites.length) :
    (run sites state).input.val.rotation
      (runAppendedLeaf state sites index) =
    runAppendedRoot state sites index := by
  induction sites generalizing state with
  | nil => exact Fin.elim0 index
  | cons site rest ih =>
    cases index using Fin.cases with
    | zero =>
      have hroot :
          runAppendedRoot state (site :: rest) 0 =
            runExistingDart (state.step site) rest
              (pendantRootDart state.input.val) := by
        apply Fin.ext
        rfl
      have hleaf :
          runAppendedLeaf state (site :: rest) 0 =
            runExistingDart (state.step site) rest
              (pendantLeafDart state.input.val) := by
        apply Fin.ext
        rfl
      rw [hroot, hleaf]
      exact run_rotation_appended_leaf state site rest
    | succ index =>
      have hroot :
          runAppendedRoot state (site :: rest) index.succ =
            runAppendedRoot (state.step site) rest index := by
        apply Fin.ext
        simp only [runAppendedRoot_val, step_dartCount,
          Fin.val_succ]
        omega
      have hleaf :
          runAppendedLeaf state (site :: rest) index.succ =
            runAppendedLeaf (state.step site) rest index := by
        apply Fin.ext
        simp only [runAppendedLeaf_val, step_dartCount,
          Fin.val_succ]
        omega
      rw [hroot, hleaf]
      exact ih (state.step site) index

end OriginalSeriesState

/-- The writer's sorted representative count is exactly the number
of edge occurrences in its input. -/
theorem seriesSubdivisionSites_length_eq_edgeCount
    (input : PlanarPottsInput) (k : ℕ) :
    (seriesSubdivisionSites input k).length =
      input.val.edgeCount * k := by
  rw [seriesSubdivisionSites_length,
    planarPottsEdgeRepresentatives_card_eq_edgeCount
      input.val input.property.1]

/-- The public all-edge writer has precisely `k+1` output edge
occurrences per input edge occurrence. -/
theorem seriesSubdivideAll_edgeCount_mul
    (input : PlanarPottsInput) (k : ℕ) :
    (seriesSubdivideAllPlanarPottsInput input k).val.edgeCount =
      (k + 1) * input.val.edgeCount := by
  rw [seriesSubdivideAll_edgeCount,
    planarPottsEdgeRepresentatives_card_eq_edgeCount
      input.val input.property.1]
  ring

/-- Old numeric darts have exactly their original rotation successors
in the certified all-edge output map. -/
theorem seriesSubdivideAll_rotation_old
    (input : PlanarPottsInput) (k : ℕ)
    (dart : Fin input.val.dartCount) :
    (seriesSubdivideAllPlanarPottsInput input k).val.rotation
      ((seriesSubdivideAllState input k).oldDart dart) =
    (seriesSubdivideAllState input k).oldDart
      (input.val.rotation dart) := by
  have h := OriginalSeriesState.run_rotation_existing
    (OriginalSeriesState.initial input)
    (seriesSubdivisionSites input k) dart
  have hcast (point : Fin input.val.dartCount) :
      OriginalSeriesState.runExistingDart
        (OriginalSeriesState.initial input)
        (seriesSubdivisionSites input k) point =
      (seriesSubdivideAllState input k).oldDart point := by
    apply Fin.ext
    change point.val =
      ((seriesSubdivideAllState input k).oldDart point).val
    exact (seriesSubdivideAll_oldDart_val input k point).symm
  change (seriesSubdivideAllPlanarPottsInput input k).val.rotation
      (OriginalSeriesState.runExistingDart
        (OriginalSeriesState.initial input)
        (seriesSubdivisionSites input k) dart) =
    OriginalSeriesState.runExistingDart
      (OriginalSeriesState.initial input)
      (seriesSubdivisionSites input k) (input.val.rotation dart) at h
  rwa [hcast dart, hcast (input.val.rotation dart)] at h

end Undec.Core.Holant.Problem
