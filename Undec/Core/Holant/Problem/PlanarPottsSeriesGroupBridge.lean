module

public import Undec.Core.Holant.Problem.PlanarPottsSeriesOutputPairing

/-!
# Grouped all-edge writer and same-site iteration

The public all-edge writer processes `k` copies of one original edge
representative before moving to the next representative. This module
identifies each such list segment with the checked same-site iterator.
The bridge makes the final same-site pairing table available to the
all-edge fold without equating different edge groups.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

namespace OriginalSeriesState

/-- Mark the current numeric copy of an original dart as the active
site for a same-dart series run. -/
def marked {n : ℕ} (state : OriginalSeriesState n)
    (site : Fin n) : MarkedSeriesInput :=
  ⟨state.input, state.oldDart site⟩

@[simp] theorem step_marked {n : ℕ}
    (state : OriginalSeriesState n) (site : Fin n) :
    (state.step site).marked site = (state.marked site).step := rfl

/-- The public list writer executes the first site list before the
second. -/
theorem run_append {n : ℕ} (state : OriginalSeriesState n)
    (first second : List (Fin n)) :
    run (first ++ second) state =
      run second (run first state) := by
  induction first generalizing state with
  | nil => rfl
  | cons site rest ih =>
    simpa only [List.cons_append, run_cons] using
      ih (state.step site)

/-- Repeating one original site in the public list fold has exactly
the same plane input as the same-site iterator. -/
theorem run_replicate_input {n : ℕ}
    (state : OriginalSeriesState n) (site : Fin n) (k : ℕ) :
    (run (List.replicate k site) state).input =
      (MarkedSeriesInput.iterate k (state.marked site)).input := by
  induction k generalizing state with
  | zero => rfl
  | succ k ih =>
    have hiter :
        MarkedSeriesInput.iterate k ((state.marked site).step) =
        MarkedSeriesInput.iterate (k + 1) (state.marked site) := by
      have h := MarkedSeriesInput.iterate_add
        (state.marked site) 1 k
      simpa only [Nat.add_comm, MarkedSeriesInput.iterate_succ,
        MarkedSeriesInput.iterate_zero] using h.symm
    rw [List.replicate_succ, run_cons]
    calc
      (run (List.replicate k site) (state.step site)).input =
          (MarkedSeriesInput.iterate k
            ((state.step site).marked site)).input :=
        ih (state.step site)
      _ = (MarkedSeriesInput.iterate k
          ((state.marked site).step)).input := by rw [step_marked]
      _ = (MarkedSeriesInput.iterate (k + 1)
          (state.marked site)).input := congrArg MarkedSeriesInput.input hiter

private theorem input_pairing_transport
    {left right : PlanarPottsInput} (h : left = right)
    (first second : Fin left.val.dartCount)
    (hpair : left.val.pairing first = second) :
    right.val.pairing (h ▸ first) = h ▸ second := by
  cases h
  exact hpair

private theorem input_dart_val_transport
    {left right : PlanarPottsInput} (h : left = right)
    (dart : Fin left.val.dartCount) :
    (h ▸ dart).val = dart.val := by
  cases h
  rfl

theorem input_pairing_val_transport
    {left right : PlanarPottsInput} (h : left = right)
    (dart : Fin left.val.dartCount) :
    (right.val.pairing (h ▸ dart)).val =
      (left.val.pairing dart).val := by
  cases h
  rfl

/-- A whole group of `k` subdivisions at one original site preserves
the pairing of any dart outside that site's current edge. -/
theorem run_replicate_pairing_other {n : ℕ}
    (state : OriginalSeriesState n) (site : Fin n) (k : ℕ)
    (dart : Fin state.input.val.dartCount)
    (hsite : dart ≠ state.oldDart site)
    (hpartner :
      dart ≠ state.input.val.pairing (state.oldDart site)) :
    (run (List.replicate k site) state).input.val.pairing
      (runExistingDart state (List.replicate k site) dart) =
    runExistingDart state (List.replicate k site)
      (state.input.val.pairing dart) := by
  let marked := state.marked site
  have hmarked := MarkedSeriesInput.iterate_pairing_other
    marked k dart hsite hpartner
  have hinput := (run_replicate_input state site k).symm
  have htransport := input_pairing_transport hinput _ _ hmarked
  have hcast (point : Fin state.input.val.dartCount) :
      (hinput ▸ MarkedSeriesInput.iterateOldDart marked k point) =
      runExistingDart state (List.replicate k site) point := by
    apply Fin.ext
    rw [input_dart_val_transport]
    rfl
  have hcastPair :
      (hinput ▸ MarkedSeriesInput.iterateOldDart marked k
        (marked.input.val.pairing dart)) =
      runExistingDart state (List.replicate k site)
        (state.input.val.pairing dart) := by
    apply Fin.ext
    rw [input_dart_val_transport]
    rfl
  rw [hcast dart, hcastPair] at htransport
  exact htransport

/-- The retained copy of an original dart is injectively numbered. -/
theorem oldDart_injective {n : ℕ}
    (state : OriginalSeriesState n) :
    Function.Injective state.oldDart := by
  intro first second heq
  apply Fin.ext
  have hval := congrArg Fin.val heq
  simpa only [state.oldDart_val] using hval

/-- The state's retained original dart is exactly the numeric old-dart
inclusion through a later site-list suffix. -/
theorem run_oldDart_eq_existing {n : ℕ}
    (state : OriginalSeriesState n)
    (sites : List (Fin n)) (dart : Fin n) :
    (run sites state).oldDart dart =
      runExistingDart state sites (state.oldDart dart) := by
  apply Fin.ext
  rw [(run sites state).oldDart_val,
    runExistingDart_val, state.oldDart_val]

theorem runExistingDart_injective {n : ℕ}
    (state : OriginalSeriesState n) (sites : List (Fin n)) :
    Function.Injective (runExistingDart state sites) := by
  intro first second heq
  apply Fin.ext
  have hval := congrArg Fin.val heq
  simpa only [runExistingDart_val] using hval

/-- Transporting a dart along equality of writer states preserves its
public numeric label. -/
theorem state_dart_val_transport {n : ℕ}
    {first second : OriginalSeriesState n} (h : first = second)
    (dart : Fin first.input.val.dartCount) :
    (h ▸ dart).val = dart.val := by
  cases h
  rfl

/-- Pairing equations transport along equality of writer states. -/
theorem state_pairing_transport {n : ℕ}
    {first second : OriginalSeriesState n} (h : first = second)
    (a b : Fin first.input.val.dartCount)
    (hpair : first.input.val.pairing a = b) :
    second.input.val.pairing (h ▸ a) = h ▸ b := by
  cases h
  exact hpair

theorem state_pairing_val_transport {n : ℕ}
    {first second : OriginalSeriesState n}
    (h : first = second)
    (dart : Fin first.input.val.dartCount) :
    (second.input.val.pairing (h ▸ dart)).val =
      (first.input.val.pairing dart).val := by
  cases h
  rfl

/-- Numeric inclusion through an appended site-list suffix composes
after transporting along the `run_append` state equality. -/
theorem runExistingDart_append {n : ℕ}
    (state : OriginalSeriesState n)
    (first second : List (Fin n))
    (dart : Fin state.input.val.dartCount) :
    ((run_append state first second) ▸
      runExistingDart state (first ++ second) dart) =
    runExistingDart (run first state) second
      (runExistingDart state first dart) := by
  apply Fin.ext
  rw [state_dart_val_transport]
  rfl

/-- If two original edges are disjoint and still have their original
partners, subdividing one edge leaves the other's pairing intact. -/
theorem run_replicate_preserves_other_original_pair {n : ℕ}
    (state : OriginalSeriesState n)
    (active activePartner other otherPartner : Fin n)
    (k : ℕ)
    (hactive : state.input.val.pairing (state.oldDart active) =
      state.oldDart activePartner)
    (hother : state.input.val.pairing (state.oldDart other) =
      state.oldDart otherPartner)
    (hneActive : other ≠ active)
    (hnePartner : other ≠ activePartner) :
    (run (List.replicate k active) state).input.val.pairing
      ((run (List.replicate k active) state).oldDart other) =
    (run (List.replicate k active) state).oldDart otherPartner := by
  have hsite : state.oldDart other ≠ state.oldDart active :=
    fun heq => hneActive (state.oldDart_injective heq)
  have hpartner :
      state.oldDart other ≠
        state.input.val.pairing (state.oldDart active) := by
    rw [hactive]
    exact fun heq => hnePartner (state.oldDart_injective heq)
  have hpreserve := run_replicate_pairing_other state active k
    (state.oldDart other) hsite hpartner
  rw [hother] at hpreserve
  simpa only [run_oldDart_eq_existing] using hpreserve

/-- At the end of a nonempty group, the active original dart pairs
to the last low dart added by that group, with exact numeric label. -/
theorem run_replicate_pairing_active_val {n : ℕ}
    (state : OriginalSeriesState n) (site : Fin n)
    (k : ℕ) :
    ((run (List.replicate (k + 1) site) state).input.val.pairing
      ((run (List.replicate (k + 1) site) state).oldDart site)).val =
      state.input.val.dartCount + 2 * k := by
  let marked := state.marked site
  let output := run (List.replicate (k + 1) site) state
  have hinput : output.input =
      (MarkedSeriesInput.iterate (k + 1) marked).input :=
    run_replicate_input state site (k + 1)
  have hsite :
      (hinput ▸ output.oldDart site) =
        (MarkedSeriesInput.iterate (k + 1) marked).site := by
    apply Fin.ext
    rw [input_dart_val_transport,
      output.oldDart_val,
      MarkedSeriesInput.iterate_site_val,
      ← state.oldDart_val site]
    rfl
  have hpair := input_pairing_val_transport hinput
    (output.oldDart site)
  rw [hsite] at hpair
  have hmarked := MarkedSeriesInput.iterate_succ_pairing_site_val
    marked k
  rw [hmarked] at hpair
  exact hpair.symm

/-- The original opposite dart remains attached to the first high
dart of a nonempty group. The statement uses the current partner, so
it applies at an arbitrary intermediate writer state. -/
theorem run_replicate_pairing_original_partner_val {n : ℕ}
    (state : OriginalSeriesState n) (site : Fin n)
    (k : ℕ) :
    ((run (List.replicate (k + 1) site) state).input.val.pairing
      (runExistingDart state (List.replicate (k + 1) site)
        (state.input.val.pairing (state.oldDart site)))).val =
      state.input.val.dartCount + 1 := by
  let marked := state.marked site
  let output := run (List.replicate (k + 1) site) state
  let partner := state.input.val.pairing (state.oldDart site)
  have hinput : output.input =
      (MarkedSeriesInput.iterate (k + 1) marked).input :=
    run_replicate_input state site (k + 1)
  have hpartner :
      (hinput ▸ runExistingDart state
        (List.replicate (k + 1) site) partner) =
      MarkedSeriesInput.iterateOldDart marked (k + 1) partner := by
    apply Fin.ext
    rw [input_dart_val_transport]
    rfl
  have hpair := input_pairing_val_transport hinput
    (runExistingDart state (List.replicate (k + 1) site) partner)
  rw [hpartner] at hpair
  have hmarked := MarkedSeriesInput.iterate_pairing_original_partner
    marked k
  change (MarkedSeriesInput.iterate (k + 1) marked).input.val.pairing
      (MarkedSeriesInput.iterateOldDart marked (k + 1) partner) =
    MarkedSeriesInput.iterateFirstLeaf marked k at hmarked
  rw [hmarked] at hpair
  simpa [marked, OriginalSeriesState.marked, output] using hpair.symm

/-- Every completed interior edge in one group has the exact numeric
partner predicted by the reverse block order. -/
theorem run_replicate_pairing_interior_val {n : ℕ}
    (state : OriginalSeriesState n) (site : Fin n)
    (k : ℕ) (index : Fin k)
    (hnext : index.val + 1 < k) :
    ((run (List.replicate k site) state).input.val.pairing
      (runAppendedRoot state (List.replicate k site)
        (index.cast (by simp)))).val =
      state.input.val.dartCount + 2 * (index.val + 1) + 1 := by
  let marked := state.marked site
  let output := run (List.replicate k site) state
  let root := runAppendedRoot state (List.replicate k site)
    (index.cast (by simp))
  have hinput : output.input =
      (MarkedSeriesInput.iterate k marked).input :=
    run_replicate_input state site k
  have hroot : (hinput ▸ root) =
      MarkedSeriesInput.iterateBlockRoot marked k index := by
    apply Fin.ext
    rw [input_dart_val_transport]
    simp [root, marked, OriginalSeriesState.marked,
      runAppendedRoot_val, MarkedSeriesInput.iterateBlockRoot_val]
  have hpair := input_pairing_val_transport hinput root
  rw [hroot] at hpair
  have hmarked := MarkedSeriesInput.iterate_pairing_interior
    marked k index hnext
  rw [hmarked] at hpair
  simpa [marked, OriginalSeriesState.marked, output]
    using hpair.symm

end OriginalSeriesState

end Undec.Core.Holant.Problem
