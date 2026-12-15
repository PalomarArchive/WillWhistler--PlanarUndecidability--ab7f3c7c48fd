module

public import Undec.Core.Holant.Problem.PlanarPottsSeriesSubdivideAll

/-!
# Original edges untouched by selected series subdivisions

The original dart labels remain available while the map grows. If
neither end of a paired original edge is selected as a subdivision
site, its pairing remains literal in the certified output map.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source

/-- Retained original darts have distinct numeric labels. -/
theorem OriginalSeriesState.oldDart_injective {n : ℕ}
    (state : OriginalSeriesState n) :
    Function.Injective state.oldDart := by
  intro a b hab
  apply Fin.ext
  have hval := congrArg Fin.val hab
  simpa only [state.oldDart_val] using hval

/-- Series subdivision does not change the rotation among retained
original darts. -/
theorem OriginalSeriesState.run_rotation_old {n : ℕ}
    (state : OriginalSeriesState n) (a b : Fin n)
    (sites : List (Fin n))
    (hrot : state.input.val.rotation (state.oldDart a) =
      state.oldDart b) :
    (state.run sites).input.val.rotation
        ((state.run sites).oldDart a) =
      (state.run sites).oldDart b := by
  induction sites generalizing state with
  | nil => exact hrot
  | cons site rest ih =>
      rw [OriginalSeriesState.run_cons]
      apply ih (state.step site)
      change seriesSubdivideRotation state.input.val
          (pendantOldDart state.input.val (state.oldDart a)) =
        pendantOldDart state.input.val (state.oldDart b)
      rw [seriesSubdivideRotation_old, hrot]

/-- One selected subdivision leaves another paired original edge
unchanged when its two original darts differ from the site. -/
theorem OriginalSeriesState.step_pairing_of_untouched {n : ℕ}
    (state : OriginalSeriesState n)
    (a b site : Fin n)
    (hpair : state.input.val.pairing (state.oldDart a) =
      state.oldDart b)
    (ha : site ≠ a) (hb : site ≠ b) :
    (state.step site).input.val.pairing
        ((state.step site).oldDart a) =
      (state.step site).oldDart b := by
  have hsite : state.oldDart a ≠ state.oldDart site := by
    intro heq
    exact ha ((state.oldDart_injective heq).symm)
  have hpartner : state.oldDart a ≠
      state.input.val.pairing (state.oldDart site) := by
    intro heq
    have h := congrArg state.input.val.pairing heq
    rw [hpair, state.input.property.1.2.1] at h
    exact hb ((state.oldDart_injective h).symm)
  change seriesSubdividePairing state.input.val
    (state.oldDart site)
      (pendantOldDart state.input.val (state.oldDart a)) =
    pendantOldDart state.input.val (state.oldDart b)
  rw [seriesSubdividePairing_old_other state.input.val
    state.input.property.1 (state.oldDart site)
    (state.oldDart a) hsite hpartner, hpair]

/-- A selected list disjoint from both darts preserves their original
pairing in the final certified map. -/
theorem OriginalSeriesState.run_pairing_of_untouched {n : ℕ}
    (state : OriginalSeriesState n)
    (a b : Fin n) (sites : List (Fin n))
    (hpair : state.input.val.pairing (state.oldDart a) =
      state.oldDart b)
    (havoid : ∀ site ∈ sites, site ≠ a ∧ site ≠ b) :
    (state.run sites).input.val.pairing
        ((state.run sites).oldDart a) =
      (state.run sites).oldDart b := by
  induction sites generalizing state with
  | nil => exact hpair
  | cons site rest ih =>
      have hs := havoid site (by simp)
      have hrest : ∀ x ∈ rest, x ≠ a ∧ x ≠ b := by
        intro x hx
        exact havoid x (by simp [hx])
      rw [OriginalSeriesState.run_cons]
      exact ih (state.step site)
        (state.step_pairing_of_untouched a b site hpair hs.1 hs.2)
        hrest

/-- Original unselected paired darts have the same pairing after all
selected subdivisions. -/
theorem seriesSubdivideSelected_pairing_of_untouched
    (input : PlanarPottsInput)
    (a : Fin input.val.dartCount)
    (sites : List (Fin input.val.dartCount))
    (havoid : ∀ site ∈ sites,
      site ≠ a ∧ site ≠ input.val.pairing a) :
    (OriginalSeriesState.run sites
      (OriginalSeriesState.initial input)).input.val.pairing
        ((OriginalSeriesState.run sites
          (OriginalSeriesState.initial input)).oldDart a) =
      (OriginalSeriesState.run sites
        (OriginalSeriesState.initial input)).oldDart
          (input.val.pairing a) := by
  exact OriginalSeriesState.run_pairing_of_untouched
    (OriginalSeriesState.initial input) a
    (input.val.pairing a) sites rfl havoid

end Undec.Core.Holant.Problem
