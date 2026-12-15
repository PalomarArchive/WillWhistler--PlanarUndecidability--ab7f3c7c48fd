module

public import Undec.Core.Holant.Problem.PlanarPottsRepresentativeDisjoint

/-!
# Pairing invariant for unprocessed original edge groups

The public writer groups `k` copies of each original representative.
For pairwise disjoint active original edges, processing any processed
leaves every other original paired edge unchanged. This is the
non-interference invariant required before identifying the final
output pairing table.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source

namespace OriginalSeriesState

/-- The site list obtained by processing each original occurrence in
one consecutive group of `k` subdivisions. -/
def groupedSites {n : ℕ} (sites : List (Fin n)) (k : ℕ) :
    List (Fin n) :=
  sites.flatMap (fun site => List.replicate k site)

theorem run_groupedSites_preserves_other_original_pair {n : ℕ}
    (state : OriginalSeriesState n) (k : ℕ)
    (sites : List (Fin n)) (partner : Fin n → Fin n)
    (other otherPartner : Fin n)
    (hnodup : sites.Nodup)
    (hfree : ∀ site ∈ sites,
      state.input.val.pairing (state.oldDart site) =
        state.oldDart (partner site))
    (hseparate : ∀ site ∈ sites, ∀ next ∈ sites,
      site ≠ next → next ≠ partner site)
    (hother : state.input.val.pairing (state.oldDart other) =
      state.oldDart otherPartner)
    (hnot : other ∉ sites)
    (hotherSeparate : ∀ site ∈ sites, other ≠ partner site) :
    (run (groupedSites sites k) state).input.val.pairing
      ((run (groupedSites sites k) state).oldDart other) =
    (run (groupedSites sites k) state).oldDart otherPartner := by
  induction sites generalizing state with
  | nil => exact hother
  | cons site rest ih =>
    have hhead : site ∈ site :: rest := by simp
    have hactive := hfree site hhead
    have hotherNe : other ≠ site := by
      intro heq
      exact hnot (heq ▸ hhead)
    have hotherAfter := run_replicate_preserves_other_original_pair
      state site (partner site) other otherPartner k
      hactive hother hotherNe
      (hotherSeparate site hhead)
    let nextState := run (List.replicate k site) state
    have hfreeRest : ∀ next ∈ rest,
        nextState.input.val.pairing (nextState.oldDart next) =
          nextState.oldDart (partner next) := by
      intro next hnext
      have hnextNe : next ≠ site := by
        intro heq
        exact (List.nodup_cons.mp hnodup).1
          (heq.symm ▸ hnext)
      exact run_replicate_preserves_other_original_pair
        state site (partner site) next (partner next) k
        hactive (hfree next (by simp [hnext])) hnextNe
        (hseparate site hhead next (by simp [hnext])
          hnextNe.symm)
    have hseparateRest : ∀ first ∈ rest, ∀ second ∈ rest,
        first ≠ second → second ≠ partner first := by
      intro first hfirst second hsecond hne
      exact hseparate first (by simp [hfirst])
        second (by simp [hsecond]) hne
    have hnotRest : other ∉ rest := by
      intro hmem
      exact hnot (by simp [hmem])
    have hotherSeparateRest : ∀ first ∈ rest,
        other ≠ partner first := by
      intro first hfirst
      exact hotherSeparate first (by simp [hfirst])
    have htail := ih nextState
      (List.nodup_cons.mp hnodup).2 hfreeRest
      hseparateRest hotherAfter hnotRest hotherSeparateRest
    have hstate :
        run (groupedSites (site :: rest) k) state =
        run (groupedSites rest k) nextState := by
      simp [groupedSites, nextState, run_append]
    rw [hstate]
    exact htail

/-- A pairing whose dart avoids every active original edge survives
the entire grouped writer. The protected dart may be an appended dart
from a previously completed group, so this theorem is stronger than
the original-dart invariant above. -/
theorem run_groupedSites_preserves_other_dart {n : ℕ}
    (state : OriginalSeriesState n) (k : ℕ)
    (sites : List (Fin n)) (partner : Fin n → Fin n)
    (dart : Fin state.input.val.dartCount)
    (hnodup : sites.Nodup)
    (hfree : ∀ site ∈ sites,
      state.input.val.pairing (state.oldDart site) =
        state.oldDart (partner site))
    (hseparate : ∀ site ∈ sites, ∀ next ∈ sites,
      site ≠ next → next ≠ partner site)
    (havoid : ∀ site ∈ sites,
      dart ≠ state.oldDart site ∧
        dart ≠ state.oldDart (partner site)) :
    (run (groupedSites sites k) state).input.val.pairing
      (runExistingDart state (groupedSites sites k) dart) =
    runExistingDart state (groupedSites sites k)
      (state.input.val.pairing dart) := by
  induction sites generalizing state dart with
  | nil => rfl
  | cons site rest ih =>
    have hhead : site ∈ site :: rest := by simp
    have hactive := hfree site hhead
    let group := List.replicate k site
    let nextState := run group state
    let nextDart := runExistingDart state group dart
    have hgroup :
        nextState.input.val.pairing nextDart =
        runExistingDart state group
          (state.input.val.pairing dart) := by
      exact run_replicate_pairing_other state site k dart
        (havoid site hhead).1
        (by rw [hactive]; exact (havoid site hhead).2)
    have hfreeRest : ∀ next ∈ rest,
        nextState.input.val.pairing (nextState.oldDart next) =
          nextState.oldDart (partner next) := by
      intro next hnext
      have hnextNe : next ≠ site := by
        intro heq
        exact (List.nodup_cons.mp hnodup).1
          (heq.symm ▸ hnext)
      exact run_replicate_preserves_other_original_pair
        state site (partner site) next (partner next) k
        hactive (hfree next (by simp [hnext])) hnextNe
        (hseparate site hhead next (by simp [hnext])
          hnextNe.symm)
    have hseparateRest : ∀ first ∈ rest, ∀ second ∈ rest,
        first ≠ second → second ≠ partner first := by
      intro first hfirst second hsecond hne
      exact hseparate first (by simp [hfirst])
        second (by simp [hsecond]) hne
    have havoidRest : ∀ next ∈ rest,
        nextDart ≠ nextState.oldDart next ∧
          nextDart ≠ nextState.oldDart (partner next) := by
      intro next hnext
      have hbefore := havoid next (by simp [hnext])
      constructor
      · rw [run_oldDart_eq_existing]
        exact fun heq => hbefore.1
          (runExistingDart_injective state group heq)
      · rw [run_oldDart_eq_existing]
        exact fun heq => hbefore.2
          (runExistingDart_injective state group heq)
    have htail := ih nextState nextDart
      (List.nodup_cons.mp hnodup).2 hfreeRest
      hseparateRest havoidRest
    rw [hgroup] at htail
    have hstate :
        run (groupedSites (site :: rest) k) state =
        run (groupedSites rest k) nextState := by
      simp [groupedSites, group, nextState, run_append]
    have hback := state_pairing_transport hstate.symm
      _ _ htail
    have hfirstBack :
        (hstate.symm ▸ runExistingDart nextState
          (groupedSites rest k) nextDart) =
        runExistingDart state
          (groupedSites (site :: rest) k) dart := by
      apply Fin.ext
      rw [state_dart_val_transport]
      rfl
    have hsecondBack :
        (hstate.symm ▸ runExistingDart nextState
          (groupedSites rest k)
          (runExistingDart state group
            (state.input.val.pairing dart))) =
        runExistingDart state
          (groupedSites (site :: rest) k)
          (state.input.val.pairing dart) := by
      apply Fin.ext
      rw [state_dart_val_transport]
      rfl
    simpa only [hfirstBack, hsecondBack] using hback

/-- Any dart appended before the listed groups is numerically above
all original sites and their original partners, hence its pairing is
preserved throughout these later groups. -/
theorem run_groupedSites_preserves_new_dart {n : ℕ}
    (state : OriginalSeriesState n) (k : ℕ)
    (sites : List (Fin n)) (partner : Fin n → Fin n)
    (dart : Fin state.input.val.dartCount)
    (hnew : n ≤ dart.val)
    (hnodup : sites.Nodup)
    (hfree : ∀ site ∈ sites,
      state.input.val.pairing (state.oldDart site) =
        state.oldDart (partner site))
    (hseparate : ∀ site ∈ sites, ∀ next ∈ sites,
      site ≠ next → next ≠ partner site) :
    (run (groupedSites sites k) state).input.val.pairing
      (runExistingDart state (groupedSites sites k) dart) =
    runExistingDart state (groupedSites sites k)
      (state.input.val.pairing dart) := by
  apply run_groupedSites_preserves_other_dart state k sites partner
    dart hnodup hfree hseparate
  intro site _
  constructor
  · intro heq
    have hval := congrArg Fin.val heq
    rw [state.oldDart_val] at hval
    exact (Nat.not_lt_of_ge hnew) (hval.trans_lt site.isLt)
  · intro heq
    have hval := congrArg Fin.val heq
    rw [state.oldDart_val] at hval
    exact (Nat.not_lt_of_ge hnew)
      (hval.trans_lt (partner site).isLt)

/-- An original dart on an edge disjoint from all the listed active
edges also retains its pairing through those groups. -/
theorem run_groupedSites_preserves_disjoint_original_dart {n : ℕ}
    (state : OriginalSeriesState n) (k : ℕ)
    (sites : List (Fin n)) (partner : Fin n → Fin n)
    (dart : Fin n)
    (hnodup : sites.Nodup)
    (hfree : ∀ site ∈ sites,
      state.input.val.pairing (state.oldDart site) =
        state.oldDart (partner site))
    (hseparate : ∀ site ∈ sites, ∀ next ∈ sites,
      site ≠ next → next ≠ partner site)
    (havoid : ∀ site ∈ sites,
      dart ≠ site ∧ dart ≠ partner site) :
    (run (groupedSites sites k) state).input.val.pairing
      (runExistingDart state (groupedSites sites k)
        (state.oldDart dart)) =
    runExistingDart state (groupedSites sites k)
      (state.input.val.pairing (state.oldDart dart)) := by
  apply run_groupedSites_preserves_other_dart state k sites partner
    (state.oldDart dart) hnodup hfree hseparate
  intro site hsite
  obtain ⟨hfirst, hsecond⟩ := havoid site hsite
  exact ⟨fun heq => hfirst (state.oldDart_injective heq),
    fun heq => hsecond (state.oldDart_injective heq)⟩

end OriginalSeriesState

/-- Any original representative outside a processed processed still has
its original paired dart. The processed may be any duplicate-free list
of public representatives, including one ending before a loop or a
parallel occurrence. -/
theorem seriesProcessedPrefix_preserves_remaining
    (input : PlanarPottsInput) (k : ℕ)
    (processed : List (Fin input.val.dartCount))
    (other : Fin input.val.dartCount)
    (hnodup : processed.Nodup)
    (hprocessed : ∀ site ∈ processed,
      site ∈ planarPottsEdgeRepresentatives input.val)
    (hother : other ∈ planarPottsEdgeRepresentatives input.val)
    (hnot : other ∉ processed) :
    let state := OriginalSeriesState.run
      (OriginalSeriesState.groupedSites processed k)
      (OriginalSeriesState.initial input)
    state.input.val.pairing (state.oldDart other) =
      state.oldDart (input.val.pairing other) := by
  have hseparate : ∀ site ∈ processed, ∀ next ∈ processed,
      site ≠ next → next ≠ input.val.pairing site := by
    intro site hsite next hnext _
    exact planarPottsRepresentative_ne_partner input next site
      (hprocessed next hnext) (hprocessed site hsite)
  have hotherSeparate : ∀ site ∈ processed,
      other ≠ input.val.pairing site := by
    intro site hsite
    exact planarPottsRepresentative_ne_partner input other site
      hother (hprocessed site hsite)
  exact OriginalSeriesState.run_groupedSites_preserves_other_original_pair
    (OriginalSeriesState.initial input) k processed input.val.pairing
    other (input.val.pairing other) hnodup
    (by intros; rfl) hseparate rfl hnot hotherSeparate

end Undec.Core.Holant.Problem
