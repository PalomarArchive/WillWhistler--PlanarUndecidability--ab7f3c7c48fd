module

public import Undec.Core.Holant.Problem.PlanarPottsMixedPortJoin

/-!
# Finite mixed joins on a componentwise planar carrier

This trace permits cross-component bridge joins and same-face joins in
one schedule.  The final connectedness certificate is separate: before
all components have been bridged, there is no connected plane Potts input.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source

structure MixedPortJoinSequence (darts steps : ℕ) where
  stage : ℕ → FixedPlanarPottsForestInput darts
  first : ℕ → Fin darts
  second : ℕ → Fin darts
  resource : ∀ i, i < steps →
    (stage i).JoinResource (first i) (second i)
  next : ∀ i, (hi : i < steps) →
    stage (i + 1) =
      (stage i).join (first i) (second i) (resource i hi)

namespace MixedPortJoinSequence

private theorem all_lt_succ_iff {P : ℕ → Prop} (i : ℕ) :
    (∀ j, j < i + 1 → P j) ↔
      (∀ j, j < i → P j) ∧ P i := by
  constructor
  · intro h
    constructor
    · intro j hj
      exact h j (Nat.lt_trans hj (Nat.lt_succ_self i))
    · exact h i (Nat.lt_succ_self i)
  · rintro ⟨h, hi⟩ j hj
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | heq
    · exact h j hlt
    · simpa [heq] using hi

private theorem properThreeColouring_congr {darts : ℕ}
    (first second : FixedPlanarPottsForestInput darts)
    (h : first = second) (colour : Fin darts → Fin 3) :
    ProperThreeColouring first.toCode colour ↔
      ProperThreeColouring second.toCode colour := by
  cases h
  rfl

/-- At every prefix the original proper colourings satisfying exactly
the joins already performed are the current proper colourings. -/
theorem properThreeColouring_stage_iff
    {darts steps : ℕ} (trace : MixedPortJoinSequence darts steps)
    (colour : Fin darts → Fin 3)
    (i : ℕ) (hi : i ≤ steps) :
    ProperThreeColouring (trace.stage i).toCode colour ↔
      ProperThreeColouring (trace.stage 0).toCode colour ∧
        ∀ j, j < i →
          colour (trace.first j) = colour (trace.second j) := by
  induction i with
  | zero => simp
  | succ i ih =>
      have hstep : i < steps := Nat.lt_of_succ_le hi
      have hprev : i ≤ steps := Nat.le_of_lt hstep
      have hjoin :=
        FixedPlanarPottsForestInput.properThreeColouring_join_iff
          (trace.stage i) (trace.first i) (trace.second i)
          (trace.resource i hstep) colour
      have hprefix := all_lt_succ_iff
        (P := fun j =>
          colour (trace.first j) = colour (trace.second j)) i
      calc
        ProperThreeColouring (trace.stage (i + 1)).toCode colour ↔
            ProperThreeColouring
              ((trace.stage i).join (trace.first i) (trace.second i)
                (trace.resource i hstep)).toCode colour :=
          properThreeColouring_congr _ _ (trace.next i hstep) colour
        _ ↔ ProperThreeColouring (trace.stage i).toCode colour ∧
            colour (trace.first i) = colour (trace.second i) := hjoin
        _ ↔ ProperThreeColouring (trace.stage 0).toCode colour ∧
            (∀ j, j < i + 1 →
              colour (trace.first j) = colour (trace.second j)) := by
          rw [ih hprev, hprefix]
          tauto

noncomputable def countWithPortEqualities
    {darts steps : ℕ} (trace : MixedPortJoinSequence darts steps) : ℕ := by
  classical
  exact ∑ colour : Fin darts → Fin 3,
    if ProperThreeColouring (trace.stage 0).toCode colour ∧
        (∀ j : Fin steps,
          colour (trace.first j.val) = colour (trace.second j.val))
    then 1 else 0

/-- Once the last stage is connected, the official planar Potts count
has no multiplicity beyond the displayed port equalities. -/
theorem planarThreeColouringCount_final
    {darts steps : ℕ} (trace : MixedPortJoinSequence darts steps)
    (hconnected : (trace.stage steps).toCode.Connected)
    (hpositive : 0 < darts) :
    planarThreeColouringCount
        ((trace.stage steps).toPlaneInput hconnected hpositive) =
      trace.countWithPortEqualities := by
  classical
  unfold planarThreeColouringCount countWithPortEqualities
  change (∑ colour : Fin darts → Fin 3,
      @ite ℕ (ProperThreeColouring (trace.stage steps).toCode colour)
        (instDecidableProperThreeColouring
          (trace.stage steps).toCode colour)
        (1 : ℕ) 0) =
    ∑ colour : Fin darts → Fin 3,
      if ProperThreeColouring (trace.stage 0).toCode colour ∧
          (∀ j : Fin steps,
            colour (trace.first j.val) =
              colour (trace.second j.val))
      then 1 else 0
  apply Finset.sum_congr rfl
  intro colour _
  have hfin :
      (∀ j, j < steps →
        colour (trace.first j) = colour (trace.second j)) ↔
      (∀ j : Fin steps,
        colour (trace.first j.val) =
          colour (trace.second j.val)) := by
    constructor
    · intro h j
      exact h j.val j.isLt
    · intro h j hj
      exact h ⟨j, hj⟩
  have hiff :
      ProperThreeColouring (trace.stage steps).toCode colour ↔
        ProperThreeColouring (trace.stage 0).toCode colour ∧
          (∀ j : Fin steps,
            colour (trace.first j.val) =
              colour (trace.second j.val)) := by
    rw [properThreeColouring_stage_iff trace colour steps le_rfl, hfin]
  by_cases hp : ProperThreeColouring
      (trace.stage steps).toCode colour
  · have hq := hiff.mp hp
    simp [hp, hq]
  · have hq : ¬(ProperThreeColouring
        (trace.stage 0).toCode colour ∧
          ∀ j : Fin steps,
            colour (trace.first j.val) =
              colour (trace.second j.val)) :=
      fun q => hp (hiff.mpr q)
    simp [hp, hq]

end MixedPortJoinSequence
end Undec.Core.Holant.Problem
