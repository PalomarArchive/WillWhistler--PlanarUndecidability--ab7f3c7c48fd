module

public import Undec.Core.Holant.Problem.PlanarPottsSeriesSubdivideOrbits

/-!
# Finite same-dart series subdivision

The state retains the distinguished old dart as the public numbered
map grows. Each step uses the proved one-edge plane constructor.
This is the reusable inner loop of the all-edge series writer; it
does not yet serialize the public code or compare Potts values.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source

/-- A certified plane input with a dart retained for subsequent
subdivisions of its current paired edge. -/
structure MarkedSeriesInput where
  input : PlanarPottsInput
  site : Fin input.val.dartCount

namespace MarkedSeriesInput

/-- Subdivide at the retained old dart and retain its numeric copy. -/
def step (state : MarkedSeriesInput) : MarkedSeriesInput where
  input := seriesSubdividePlanarPottsInput state.input state.site
  site := pendantOldDart state.input.val state.site

@[simp] theorem step_dartCount (state : MarkedSeriesInput) :
    state.step.input.val.dartCount =
      state.input.val.dartCount + 2 := rfl

@[simp] theorem step_site_val (state : MarkedSeriesInput) :
    state.step.site.val = state.site.val := by
  simp [step, pendantOldDart]

@[simp] theorem step_vertexCount (state : MarkedSeriesInput) :
    state.step.input.val.vertexCount =
      state.input.val.vertexCount + 1 := by
  exact seriesSubdivideMapCode_vertexCount state.input.val
    state.input.property.1 state.site

@[simp] theorem step_edgeCount (state : MarkedSeriesInput) :
    state.step.input.val.edgeCount =
      state.input.val.edgeCount + 1 := by
  exact seriesSubdivideMapCode_edgeCount state.input.val state.site

@[simp] theorem step_faceCount (state : MarkedSeriesInput) :
    state.step.input.val.faceCount =
      state.input.val.faceCount := by
  exact seriesSubdivideMapCode_faceCount state.input.val
    state.input.property.1 state.site

/-- Apply the one-edge plane constructor a concrete finite number of
times to the same retained old dart. -/
def iterate : ℕ → MarkedSeriesInput → MarkedSeriesInput
  | 0, state => state
  | k + 1, state => (iterate k state).step

@[simp] theorem iterate_zero (state : MarkedSeriesInput) :
    iterate 0 state = state := rfl

@[simp] theorem iterate_succ (state : MarkedSeriesInput) (k : ℕ) :
    iterate (k + 1) state = (iterate k state).step := rfl

/-- The retained site keeps its original numeric dart label. -/
theorem iterate_site_val (state : MarkedSeriesInput) (k : ℕ) :
    (iterate k state).site.val = state.site.val := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [iterate_succ, step_site_val, ih]

theorem iterate_dartCount (state : MarkedSeriesInput) (k : ℕ) :
    (iterate k state).input.val.dartCount =
      state.input.val.dartCount + 2 * k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [iterate_succ, step_dartCount, ih]
      omega

theorem iterate_vertexCount (state : MarkedSeriesInput) (k : ℕ) :
    (iterate k state).input.val.vertexCount =
      state.input.val.vertexCount + k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [iterate_succ, step_vertexCount, ih]
      omega

theorem iterate_edgeCount (state : MarkedSeriesInput) (k : ℕ) :
    (iterate k state).input.val.edgeCount =
      state.input.val.edgeCount + k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [iterate_succ, step_edgeCount, ih]
      omega

theorem iterate_faceCount (state : MarkedSeriesInput) (k : ℕ) :
    (iterate k state).input.val.faceCount =
      state.input.val.faceCount := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [iterate_succ, step_faceCount, ih]

theorem iterate_isPlane (state : MarkedSeriesInput) (k : ℕ) :
    (iterate k state).input.val.IsPlane :=
  (iterate k state).input.property

end MarkedSeriesInput

/-- The official plane input after `k` subdivisions of one old dart. -/
def seriesSubdivideSameDart (input : PlanarPottsInput)
    (site : Fin input.val.dartCount) (k : ℕ) : PlanarPottsInput :=
  (MarkedSeriesInput.iterate k ⟨input, site⟩).input

theorem seriesSubdivideSameDart_dartCount (input : PlanarPottsInput)
    (site : Fin input.val.dartCount) (k : ℕ) :
    (seriesSubdivideSameDart input site k).val.dartCount =
      input.val.dartCount + 2 * k :=
  MarkedSeriesInput.iterate_dartCount ⟨input, site⟩ k

theorem seriesSubdivideSameDart_vertexCount (input : PlanarPottsInput)
    (site : Fin input.val.dartCount) (k : ℕ) :
    (seriesSubdivideSameDart input site k).val.vertexCount =
      input.val.vertexCount + k :=
  MarkedSeriesInput.iterate_vertexCount ⟨input, site⟩ k

theorem seriesSubdivideSameDart_edgeCount (input : PlanarPottsInput)
    (site : Fin input.val.dartCount) (k : ℕ) :
    (seriesSubdivideSameDart input site k).val.edgeCount =
      input.val.edgeCount + k :=
  MarkedSeriesInput.iterate_edgeCount ⟨input, site⟩ k

theorem seriesSubdivideSameDart_faceCount (input : PlanarPottsInput)
    (site : Fin input.val.dartCount) (k : ℕ) :
    (seriesSubdivideSameDart input site k).val.faceCount =
      input.val.faceCount :=
  MarkedSeriesInput.iterate_faceCount ⟨input, site⟩ k

theorem seriesSubdivideSameDart_isPlane (input : PlanarPottsInput)
    (site : Fin input.val.dartCount) (k : ℕ) :
    (seriesSubdivideSameDart input site k).val.IsPlane :=
  (seriesSubdivideSameDart input site k).property

end Undec.Core.Holant.Problem
