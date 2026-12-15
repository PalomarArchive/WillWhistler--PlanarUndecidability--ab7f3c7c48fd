module

public import Undec.Core.Holant.Problem.PlanarPottsSeriesSubdivideIter
public import Undec.Core.Holant.Problem.PlanarPottsPolynomial

/-!
# Finite all-edge series subdivision of public plane inputs

The state remembers the original numeric dart labels while the map
grows. A list of original edge-representative darts specifies the
subdivisions. The list is grouped by original occurrence, so all `k`
subdivisions of one original edge are consecutive.

This module proves the certified plane output and exact size counts.
Its selected-Potts quotient and encoded TM2 writer are separate.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source

/-- A growing public plane map with the original dart numbers retained. -/
structure OriginalSeriesState (n : ℕ) where
  input : PlanarPottsInput
  oldDart : Fin n → Fin input.val.dartCount
  oldDart_val : ∀ dart, (oldDart dart).val = dart.val

namespace OriginalSeriesState

/-- Begin with the identity copy of every original dart. -/
def initial (input : PlanarPottsInput) :
    OriginalSeriesState input.val.dartCount where
  input := input
  oldDart := id
  oldDart_val := by intro dart; rfl

/-- Subdivide the current edge incident to one original dart. -/
def step {n : ℕ} (state : OriginalSeriesState n)
    (site : Fin n) : OriginalSeriesState n where
  input := seriesSubdividePlanarPottsInput state.input (state.oldDart site)
  oldDart := fun dart => pendantOldDart state.input.val (state.oldDart dart)
  oldDart_val := by
    intro dart
    simpa [pendantOldDart] using state.oldDart_val dart

@[simp] theorem step_dartCount {n : ℕ}
    (state : OriginalSeriesState n) (site : Fin n) :
    (state.step site).input.val.dartCount =
      state.input.val.dartCount + 2 := rfl

@[simp] theorem step_vertexCount {n : ℕ}
    (state : OriginalSeriesState n) (site : Fin n) :
    (state.step site).input.val.vertexCount =
      state.input.val.vertexCount + 1 :=
  seriesSubdivideMapCode_vertexCount state.input.val
    state.input.property.1 (state.oldDart site)

@[simp] theorem step_edgeCount {n : ℕ}
    (state : OriginalSeriesState n) (site : Fin n) :
    (state.step site).input.val.edgeCount =
      state.input.val.edgeCount + 1 :=
  seriesSubdivideMapCode_edgeCount state.input.val (state.oldDart site)

@[simp] theorem step_faceCount {n : ℕ}
    (state : OriginalSeriesState n) (site : Fin n) :
    (state.step site).input.val.faceCount =
      state.input.val.faceCount :=
  seriesSubdivideMapCode_faceCount state.input.val
    state.input.property.1 (state.oldDart site)

/-- Process the original dart labels in their specified order. -/
def run {n : ℕ} : List (Fin n) →
    OriginalSeriesState n → OriginalSeriesState n
  | [], state => state
  | site :: rest, state => run rest (state.step site)

@[simp] theorem run_nil {n : ℕ} (state : OriginalSeriesState n) :
    run [] state = state := rfl

@[simp] theorem run_cons {n : ℕ} (state : OriginalSeriesState n)
    (site : Fin n) (rest : List (Fin n)) :
    run (site :: rest) state = run rest (state.step site) := rfl

theorem run_dartCount {n : ℕ} (state : OriginalSeriesState n)
    (sites : List (Fin n)) :
    (run sites state).input.val.dartCount =
      state.input.val.dartCount + 2 * sites.length := by
  induction sites generalizing state with
  | nil => simp
  | cons site rest ih =>
      rw [run_cons, ih, step_dartCount]
      simp only [List.length_cons]
      omega

theorem run_vertexCount {n : ℕ} (state : OriginalSeriesState n)
    (sites : List (Fin n)) :
    (run sites state).input.val.vertexCount =
      state.input.val.vertexCount + sites.length := by
  induction sites generalizing state with
  | nil => simp
  | cons site rest ih =>
      rw [run_cons, ih, step_vertexCount]
      simp only [List.length_cons]
      omega

theorem run_edgeCount {n : ℕ} (state : OriginalSeriesState n)
    (sites : List (Fin n)) :
    (run sites state).input.val.edgeCount =
      state.input.val.edgeCount + sites.length := by
  induction sites generalizing state with
  | nil => simp
  | cons site rest ih =>
      rw [run_cons, ih, step_edgeCount]
      simp only [List.length_cons]
      omega

theorem run_faceCount {n : ℕ} (state : OriginalSeriesState n)
    (sites : List (Fin n)) :
    (run sites state).input.val.faceCount =
      state.input.val.faceCount := by
  induction sites generalizing state with
  | nil => rfl
  | cons site rest ih =>
      rw [run_cons, ih, step_faceCount]

theorem run_isPlane {n : ℕ} (state : OriginalSeriesState n)
    (sites : List (Fin n)) :
    (run sites state).input.val.IsPlane :=
  (run sites state).input.property

end OriginalSeriesState

/-- Original smaller-dart representatives, repeated `k` times each.
The order is the public sorted representative order, grouped by edge. -/
def seriesSubdivisionSites (input : PlanarPottsInput) (k : ℕ) :
    List (Fin input.val.dartCount) :=
  ((planarPottsEdgeRepresentatives input.val).sort (· ≤ ·)).flatMap
    (fun dart => List.replicate k dart)

theorem seriesSubdivisionSites_length (input : PlanarPottsInput)
    (k : ℕ) :
    (seriesSubdivisionSites input k).length =
      (planarPottsEdgeRepresentatives input.val).card * k := by
  classical
  simp [seriesSubdivisionSites]

/-- The complete state retains the original numeric darts for later
selected-edge and public-code comparisons. -/
def seriesSubdivideAllState (input : PlanarPottsInput) (k : ℕ) :
    OriginalSeriesState input.val.dartCount :=
  OriginalSeriesState.run (seriesSubdivisionSites input k)
    (OriginalSeriesState.initial input)

/-- The official plane input after `k` subdivisions of every original
paired edge occurrence. -/
def seriesSubdivideAllPlanarPottsInput
    (input : PlanarPottsInput) (k : ℕ) : PlanarPottsInput :=
  (seriesSubdivideAllState input k).input

theorem seriesSubdivideAll_dartCount (input : PlanarPottsInput)
    (k : ℕ) :
    (seriesSubdivideAllPlanarPottsInput input k).val.dartCount =
      input.val.dartCount +
        2 * (planarPottsEdgeRepresentatives input.val).card * k := by
  rw [seriesSubdivideAllPlanarPottsInput, seriesSubdivideAllState,
    OriginalSeriesState.run_dartCount,
    seriesSubdivisionSites_length]
  change input.val.dartCount +
      2 * ((planarPottsEdgeRepresentatives input.val).card * k) =
    input.val.dartCount +
      2 * (planarPottsEdgeRepresentatives input.val).card * k
  ring

theorem seriesSubdivideAll_vertexCount (input : PlanarPottsInput)
    (k : ℕ) :
    (seriesSubdivideAllPlanarPottsInput input k).val.vertexCount =
      input.val.vertexCount +
        (planarPottsEdgeRepresentatives input.val).card * k := by
  rw [seriesSubdivideAllPlanarPottsInput, seriesSubdivideAllState,
    OriginalSeriesState.run_vertexCount,
    seriesSubdivisionSites_length]
  rfl

theorem seriesSubdivideAll_edgeCount (input : PlanarPottsInput)
    (k : ℕ) :
    (seriesSubdivideAllPlanarPottsInput input k).val.edgeCount =
      input.val.edgeCount +
        (planarPottsEdgeRepresentatives input.val).card * k := by
  rw [seriesSubdivideAllPlanarPottsInput, seriesSubdivideAllState,
    OriginalSeriesState.run_edgeCount,
    seriesSubdivisionSites_length]
  rfl

theorem seriesSubdivideAll_faceCount (input : PlanarPottsInput)
    (k : ℕ) :
    (seriesSubdivideAllPlanarPottsInput input k).val.faceCount =
      input.val.faceCount := by
  exact OriginalSeriesState.run_faceCount
    (OriginalSeriesState.initial input)
    (seriesSubdivisionSites input k)

theorem seriesSubdivideAll_isPlane (input : PlanarPottsInput)
    (k : ℕ) :
    (seriesSubdivideAllPlanarPottsInput input k).val.IsPlane :=
  (seriesSubdivideAllPlanarPottsInput input k).property

/-- Every original dart retains its old numeric label in the final map. -/
theorem seriesSubdivideAll_oldDart_val (input : PlanarPottsInput)
    (k : ℕ) (dart : Fin input.val.dartCount) :
    ((seriesSubdivideAllState input k).oldDart dart).val = dart.val :=
  (seriesSubdivideAllState input k).oldDart_val dart

end Undec.Core.Holant.Problem
