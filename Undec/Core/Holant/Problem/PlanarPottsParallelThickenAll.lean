module

public import Undec.Core.Holant.Problem.PlanarPottsParallelInsert
public import Undec.Core.Holant.Problem.PlanarPottsSeriesSubdivideAll

/-!
# Certified all-edge parallel thickening of public plane maps

The fold uses the same source-paid sorted representative schedule as
the public series writer. Each original representative is repeated
`k` times; every step appends one edge and leaves all original dart
pairings intact. Scalar semantics and numeric TM2 printing are
separate from this plane-map construction.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source

/-- A growing parallel-thickened map retaining the original numeric
darts and every original edge pairing. -/
structure OriginalParallelState (root : PlanarPottsInput) where
  input : PlanarPottsInput
  oldDart : Fin root.val.dartCount → Fin input.val.dartCount
  oldDart_val : ∀ dart, (oldDart dart).val = dart.val
  oldPairing : ∀ dart,
    input.val.pairing (oldDart dart) =
      oldDart (root.val.pairing dart)

namespace OriginalParallelState

def initial (root : PlanarPottsInput) : OriginalParallelState root where
  input := root
  oldDart := id
  oldDart_val := by intro; rfl
  oldPairing := by intro; rfl

noncomputable def step {root : PlanarPottsInput} (state : OriginalParallelState root)
    (site : Fin root.val.dartCount) : OriginalParallelState root where
  input := parallelInsertPlanarPottsInput state.input (state.oldDart site)
  oldDart := fun dart => pendantOldDart state.input.val (state.oldDart dart)
  oldDart_val := by
    intro dart
    simpa [pendantOldDart] using state.oldDart_val dart
  oldPairing := by
    intro dart
    rw [parallelInsert_oldPairing]
    exact congrArg (pendantOldDart state.input.val)
      (state.oldPairing dart)

@[simp] theorem step_dartCount {root : PlanarPottsInput}
    (state : OriginalParallelState root)
    (site : Fin root.val.dartCount) :
    (state.step site).input.val.dartCount =
      state.input.val.dartCount + 2 := rfl

@[simp] theorem step_vertexCount {root : PlanarPottsInput}
    (state : OriginalParallelState root)
    (site : Fin root.val.dartCount) :
    (state.step site).input.val.vertexCount =
      state.input.val.vertexCount :=
  parallelInsert_vertexCount state.input (state.oldDart site)

@[simp] theorem step_edgeCount {root : PlanarPottsInput}
    (state : OriginalParallelState root)
    (site : Fin root.val.dartCount) :
    (state.step site).input.val.edgeCount =
      state.input.val.edgeCount + 1 :=
  parallelInsert_edgeCount state.input (state.oldDart site)

@[simp] theorem step_faceCount {root : PlanarPottsInput}
    (state : OriginalParallelState root)
    (site : Fin root.val.dartCount) :
    (state.step site).input.val.faceCount =
      state.input.val.faceCount + 1 :=
  parallelInsert_faceCount state.input (state.oldDart site)

noncomputable def run {root : PlanarPottsInput} :
    List (Fin root.val.dartCount) →
      OriginalParallelState root → OriginalParallelState root
  | [], state => state
  | site :: rest, state => run rest (state.step site)

@[simp] theorem run_nil {root : PlanarPottsInput}
    (state : OriginalParallelState root) : run [] state = state := rfl

@[simp] theorem run_cons {root : PlanarPottsInput}
    (state : OriginalParallelState root)
    (site : Fin root.val.dartCount)
    (rest : List (Fin root.val.dartCount)) :
    run (site :: rest) state = run rest (state.step site) := rfl

theorem run_dartCount {root : PlanarPottsInput}
    (state : OriginalParallelState root)
    (sites : List (Fin root.val.dartCount)) :
    (run sites state).input.val.dartCount =
      state.input.val.dartCount + 2 * sites.length := by
  induction sites generalizing state with
  | nil => simp
  | cons site rest ih =>
      rw [run_cons, ih, step_dartCount]
      simp only [List.length_cons]
      omega

theorem run_vertexCount {root : PlanarPottsInput}
    (state : OriginalParallelState root)
    (sites : List (Fin root.val.dartCount)) :
    (run sites state).input.val.vertexCount =
      state.input.val.vertexCount := by
  induction sites generalizing state with
  | nil => rfl
  | cons site rest ih =>
      rw [run_cons, ih, step_vertexCount]

theorem run_edgeCount {root : PlanarPottsInput}
    (state : OriginalParallelState root)
    (sites : List (Fin root.val.dartCount)) :
    (run sites state).input.val.edgeCount =
      state.input.val.edgeCount + sites.length := by
  induction sites generalizing state with
  | nil => simp
  | cons site rest ih =>
      rw [run_cons, ih, step_edgeCount]
      simp only [List.length_cons]
      omega

theorem run_faceCount {root : PlanarPottsInput}
    (state : OriginalParallelState root)
    (sites : List (Fin root.val.dartCount)) :
    (run sites state).input.val.faceCount =
      state.input.val.faceCount + sites.length := by
  induction sites generalizing state with
  | nil => simp
  | cons site rest ih =>
      rw [run_cons, ih, step_faceCount]
      simp only [List.length_cons]
      omega

end OriginalParallelState

/-- Repeat one insertion at each original paired-edge representative
`k` times, grouped by original occurrence. -/
noncomputable def parallelThickenAllState
    (input : PlanarPottsInput) (k : ℕ) :
    OriginalParallelState input :=
  OriginalParallelState.run (seriesSubdivisionSites input k)
    (OriginalParallelState.initial input)

/-- Certified public plane output after each old edge receives
`k` additional parallel copies. -/
noncomputable def parallelThickenAllPlanarPottsInput
    (input : PlanarPottsInput) (k : ℕ) : PlanarPottsInput :=
  (parallelThickenAllState input k).input

theorem parallelThickenAll_dartCount
    (input : PlanarPottsInput) (k : ℕ) :
    (parallelThickenAllPlanarPottsInput input k).val.dartCount =
      input.val.dartCount +
        2 * (planarPottsEdgeRepresentatives input.val).card * k := by
  rw [parallelThickenAllPlanarPottsInput,
    parallelThickenAllState,
    OriginalParallelState.run_dartCount,
    seriesSubdivisionSites_length]
  simp only [OriginalParallelState.initial]
  ring

theorem parallelThickenAll_vertexCount
    (input : PlanarPottsInput) (k : ℕ) :
    (parallelThickenAllPlanarPottsInput input k).val.vertexCount =
      input.val.vertexCount := by
  rw [parallelThickenAllPlanarPottsInput,
    parallelThickenAllState,
    OriginalParallelState.run_vertexCount]
  rfl

theorem parallelThickenAll_edgeCount
    (input : PlanarPottsInput) (k : ℕ) :
    (parallelThickenAllPlanarPottsInput input k).val.edgeCount =
      input.val.edgeCount +
        (planarPottsEdgeRepresentatives input.val).card * k := by
  rw [parallelThickenAllPlanarPottsInput,
    parallelThickenAllState,
    OriginalParallelState.run_edgeCount,
    seriesSubdivisionSites_length]
  rfl

theorem parallelThickenAll_faceCount
    (input : PlanarPottsInput) (k : ℕ) :
    (parallelThickenAllPlanarPottsInput input k).val.faceCount =
      input.val.faceCount +
        (planarPottsEdgeRepresentatives input.val).card * k := by
  rw [parallelThickenAllPlanarPottsInput,
    parallelThickenAllState,
    OriginalParallelState.run_faceCount,
    seriesSubdivisionSites_length]
  rfl

/-- Every original paired edge is still paired at its old numeric
darts after the complete all-edge thickening schedule. -/
theorem parallelThickenAll_oldPairing
    (input : PlanarPottsInput) (k : ℕ)
    (dart : Fin input.val.dartCount) :
    (parallelThickenAllState input k).input.val.pairing
      ((parallelThickenAllState input k).oldDart dart) =
    (parallelThickenAllState input k).oldDart
      (input.val.pairing dart) :=
  (parallelThickenAllState input k).oldPairing dart

theorem parallelThickenAll_isPlane
    (input : PlanarPottsInput) (k : ℕ) :
    (parallelThickenAllPlanarPottsInput input k).val.IsPlane :=
  (parallelThickenAllPlanarPottsInput input k).property

end Undec.Core.Holant.Problem
