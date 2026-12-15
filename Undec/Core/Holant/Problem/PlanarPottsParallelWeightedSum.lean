module

public import Undec.Core.Holant.Problem.PlanarPottsParallelCanonicalValue

/-!
# Weighted sum transport across a parallel insertion

This reindexing keeps an arbitrary factor that depends on all dart
colours. It is needed to carry previously inserted parallel edges
through the all-edge schedule.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open scoped Classical BigOperators

/-- Reindex a rotation-compatible sum across a raw two-corner
insertion. The new colours are uniquely determined by the old ones. -/
theorem parallelCompatibleSum
    (K : Type*) [CommRing K] (q : ℕ)
    (code : MapCode) (hwell : code.WellFormed)
    (first second : Fin code.dartCount)
    (F : (Fin (code.dartCount + 2) → Fin q) → K) :
    (∑ colour : Fin (code.dartCount + 2) → Fin q,
      if ∀ dart,
          colour ((twoCornerEdgeMapCode code first second).rotation dart) =
            colour dart then F colour else 0) =
      ∑ old : Fin code.dartCount → Fin q,
        if ∀ dart, old (code.rotation dart) = old dart then
          F (extendParallelColour code first second old) else 0 := by
  classical
  let p : (Fin code.dartCount → Fin q) → Prop :=
    fun old => ∀ dart, old (code.rotation dart) = old dart
  let f : (Fin code.dartCount → Fin q) → K :=
    fun old => F (extendParallelColour code first second old)
  calc
    (∑ colour : Fin (code.dartCount + 2) → Fin q,
      if ∀ dart,
          colour ((twoCornerEdgeMapCode code first second).rotation dart) =
            colour dart then F colour else 0) =
      ∑ data : (Fin code.dartCount → Fin q) × Fin q × Fin q,
        if p data.1 ∧ data.2.1 = data.1 first ∧
            data.2.2 = data.1 second
          then f data.1 else 0 := by
            apply Fintype.sum_equiv (parallelFunctionEquiv code q)
            intro colour
            have hcond :
                (∀ dart, colour
                  ((twoCornerEdgeMapCode code first second).rotation dart) =
                    colour dart) ↔
                p ((parallelFunctionEquiv code q) colour).1 ∧
                  ((parallelFunctionEquiv code q) colour).2.1 =
                    ((parallelFunctionEquiv code q) colour).1 first ∧
                  ((parallelFunctionEquiv code q) colour).2.2 =
                    ((parallelFunctionEquiv code q) colour).1 second := by
              simpa only [p, parallelFunctionEquiv, Equiv.coe_fn_mk,
                restrictParallelColour]
                using (parallelColour_compatible_iff code hwell
                  first second colour)
            by_cases hnew : ∀ dart, colour
                ((twoCornerEdgeMapCode code first second).rotation dart) =
                  colour dart
            · have hdata := hcond.mp hnew
              rw [ite_eq_left hnew, ite_eq_left hdata]
              let old := restrictParallelColour code colour
              have hcolour :
                  extendParallelColour code first second old =
                    colour := by
                funext dart
                rcases pendantDart_cases code dart with
                  ⟨prior, rfl⟩ | rfl | rfl
                · simp [old, restrictParallelColour]
                · simpa [old, restrictParallelColour,
                    parallelFunctionEquiv] using hdata.2.1.symm
                · simpa [old, restrictParallelColour,
                    parallelFunctionEquiv] using hdata.2.2.symm
              simp only [f, parallelFunctionEquiv, Equiv.coe_fn_mk]
              exact congrArg F hcolour.symm
            · have hdata : ¬ (p ((parallelFunctionEquiv code q) colour).1 ∧
                  ((parallelFunctionEquiv code q) colour).2.1 =
                    ((parallelFunctionEquiv code q) colour).1 first ∧
                  ((parallelFunctionEquiv code q) colour).2.2 =
                    ((parallelFunctionEquiv code q) colour).1 second) :=
                fun h => hnew (hcond.mpr h)
              rw [ite_eq_right hnew, ite_eq_right hdata]
    _ = ∑ old : Fin code.dartCount → Fin q,
          if p old then f old else 0 :=
      sum_two_fixed p f (fun old => old first) (fun old => old second)
    _ = _ := rfl

end Undec.Core.Holant.Problem
