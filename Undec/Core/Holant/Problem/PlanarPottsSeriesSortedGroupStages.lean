module

public import Undec.Core.Holant.Problem.PlanarPottsSeriesGroupInvariant

/-!
# A selected sorted edge group and its later groups

Splitting the computable sorted representative list as
`processed ++ site :: later` gives exact intermediate writer states.
At the start of `site` its original edge is still paired, and after
processing it every edge in `later` is still paired. These facts let
the same-site final table and the protected-dart suffix theorem meet.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source

private theorem sorted_member_of_decomposition
    (input : PlanarPottsInput)
    (processed later : List (Fin input.val.dartCount))
    (site dart : Fin input.val.dartCount)
    (hdecomp : planarPottsSortedEdgeRepresentatives input.val =
      processed ++ site :: later)
    (hmem : dart ∈ processed ++ site :: later) :
    dart ∈ planarPottsEdgeRepresentatives input.val := by
  have hsorted :
      dart ∈ planarPottsSortedEdgeRepresentatives input.val := by
    rw [hdecomp]
    exact hmem
  exact (Finset.mem_sort (· ≤ ·)).mp hsorted

/-- Before processing a chosen sorted occurrence, its two original
darts still pair in the intermediate public map. -/
theorem seriesSortedGroup_active_pair
    (input : PlanarPottsInput) (k : ℕ)
    (processed later : List (Fin input.val.dartCount))
    (site : Fin input.val.dartCount)
    (hdecomp : planarPottsSortedEdgeRepresentatives input.val =
      processed ++ site :: later) :
    let state := OriginalSeriesState.run
      (OriginalSeriesState.groupedSites processed k)
      (OriginalSeriesState.initial input)
    state.input.val.pairing (state.oldDart site) =
      state.oldDart (input.val.pairing site) := by
  have hnodup : (processed ++ site :: later).Nodup := by
    rw [← hdecomp]
    exact planarPottsSortedRepresentatives_nodup input
  have hprocessedNodup :=
    List.Nodup.of_append_left hnodup
  have hcross := (List.nodup_append.mp hnodup).2.2
  have hnot : site ∉ processed := by
    intro hmem
    exact hcross site hmem site (by simp) rfl
  apply seriesProcessedPrefix_preserves_remaining input k
    processed site hprocessedNodup
  · intro dart hmem
    exact sorted_member_of_decomposition input processed later
      site dart hdecomp (by simp [hmem])
  · exact sorted_member_of_decomposition input processed later
      site site hdecomp (by simp)
  · exact hnot

/-- After processing a chosen sorted occurrence, each later original
edge still pairs its two original darts. -/
theorem seriesSortedGroup_later_pair
    (input : PlanarPottsInput) (k : ℕ)
    (processed later : List (Fin input.val.dartCount))
    (site next : Fin input.val.dartCount)
    (hdecomp : planarPottsSortedEdgeRepresentatives input.val =
      processed ++ site :: later)
    (hnext : next ∈ later) :
    let before := OriginalSeriesState.run
      (OriginalSeriesState.groupedSites processed k)
      (OriginalSeriesState.initial input)
    let after := OriginalSeriesState.run
      (List.replicate k site) before
    after.input.val.pairing (after.oldDart next) =
      after.oldDart (input.val.pairing next) := by
  have hnodup : ((processed ++ [site]) ++ later).Nodup := by
    have hsorted := planarPottsSortedRepresentatives_nodup input
    rw [hdecomp] at hsorted
    simpa only [List.append_assoc, List.singleton_append] using hsorted
  have hprocessedNodup :=
    List.Nodup.of_append_left hnodup
  have hcross := (List.nodup_append.mp hnodup).2.2
  have hnot : next ∉ processed ++ [site] := by
    intro hmem
    exact hcross next hmem next hnext rfl
  have hpair := seriesProcessedPrefix_preserves_remaining
    input k (processed ++ [site]) next hprocessedNodup
    (by
      intro dart hmem
      exact sorted_member_of_decomposition input processed later
        site dart hdecomp (by
          simp only [List.mem_append, List.mem_cons] at hmem ⊢
          aesop))
    (sorted_member_of_decomposition input processed later
      site next hdecomp (by simp [hnext])) hnot
  have hstate :
      OriginalSeriesState.run
        (OriginalSeriesState.groupedSites (processed ++ [site]) k)
        (OriginalSeriesState.initial input) =
      OriginalSeriesState.run (List.replicate k site)
        (OriginalSeriesState.run
          (OriginalSeriesState.groupedSites processed k)
          (OriginalSeriesState.initial input)) := by
    simp [OriginalSeriesState.groupedSites,
      OriginalSeriesState.run_append]
  rw [hstate] at hpair
  exact hpair

/-- The later groups meet the exact resource hypotheses of the
protected-dart pairing theorem once a chosen sorted group has run. -/
theorem seriesSortedGroup_later_resources
    (input : PlanarPottsInput) (k : ℕ)
    (processed later : List (Fin input.val.dartCount))
    (site : Fin input.val.dartCount)
    (hdecomp : planarPottsSortedEdgeRepresentatives input.val =
      processed ++ site :: later) :
    let before := OriginalSeriesState.run
      (OriginalSeriesState.groupedSites processed k)
      (OriginalSeriesState.initial input)
    let after := OriginalSeriesState.run
      (List.replicate k site) before
    later.Nodup ∧
      (∀ next ∈ later,
        after.input.val.pairing (after.oldDart next) =
          after.oldDart (input.val.pairing next)) ∧
      (∀ first ∈ later, ∀ second ∈ later,
        first ≠ second → second ≠ input.val.pairing first) := by
  have hnodup : ((processed ++ [site]) ++ later).Nodup := by
    have h := planarPottsSortedRepresentatives_nodup input
    rw [hdecomp] at h
    simpa only [List.append_assoc, List.singleton_append] using h
  refine ⟨List.Nodup.of_append_right hnodup, ?_, ?_⟩
  · intro next hnext
    exact seriesSortedGroup_later_pair input k processed later
      site next hdecomp hnext
  · intro first hfirst second hsecond _
    exact planarPottsRepresentative_ne_partner input second first
      (sorted_member_of_decomposition input processed later
        site second hdecomp (by simp [hsecond]))
      (sorted_member_of_decomposition input processed later
        site first hdecomp (by simp [hfirst]))

/-- The three-stage decomposition of the sorted writer is exactly the
official all-edge writer state, including the retained original dart
labels. -/
theorem seriesSortedGroup_final_state
    (input : PlanarPottsInput) (k : ℕ)
    (processed later : List (Fin input.val.dartCount))
    (site : Fin input.val.dartCount)
    (hdecomp : planarPottsSortedEdgeRepresentatives input.val =
      processed ++ site :: later) :
    OriginalSeriesState.run
      (OriginalSeriesState.groupedSites later k)
      (OriginalSeriesState.run (List.replicate k site)
        (OriginalSeriesState.run
          (OriginalSeriesState.groupedSites processed k)
          (OriginalSeriesState.initial input))) =
    seriesSubdivideAllState input k := by
  unfold seriesSubdivideAllState seriesSubdivisionSites
  change _ =
    OriginalSeriesState.run
      (OriginalSeriesState.groupedSites
        (planarPottsSortedEdgeRepresentatives input.val) k)
      (OriginalSeriesState.initial input)
  rw [hdecomp]
  simp [OriginalSeriesState.groupedSites,
    OriginalSeriesState.run_append]

/-- The stage equality specializes to the official output plane
input. -/
theorem seriesSortedGroup_final_input
    (input : PlanarPottsInput) (k : ℕ)
    (processed later : List (Fin input.val.dartCount))
    (site : Fin input.val.dartCount)
    (hdecomp : planarPottsSortedEdgeRepresentatives input.val =
      processed ++ site :: later) :
    (OriginalSeriesState.run
      (OriginalSeriesState.groupedSites later k)
      (OriginalSeriesState.run (List.replicate k site)
        (OriginalSeriesState.run
          (OriginalSeriesState.groupedSites processed k)
          (OriginalSeriesState.initial input)))).input =
    seriesSubdivideAllPlanarPottsInput input k := by
  exact congrArg OriginalSeriesState.input
    (seriesSortedGroup_final_state input k processed later site hdecomp)

/-- Exact numeric size before one sorted edge group begins. -/
theorem seriesSortedGroup_before_dartCount
    (input : PlanarPottsInput) (k : ℕ)
    (processed : List (Fin input.val.dartCount)) :
    (OriginalSeriesState.run
      (OriginalSeriesState.groupedSites processed k)
      (OriginalSeriesState.initial input)).input.val.dartCount =
      input.val.dartCount + 2 * (processed.length * k) := by
  rw [OriginalSeriesState.run_dartCount]
  simp [OriginalSeriesState.groupedSites,
    OriginalSeriesState.initial]

/-- The low dart of one block in a chosen sorted edge group, viewed in
the official final all-edge output. -/
def seriesSortedGroup_outputRoot
    (input : PlanarPottsInput) (k : ℕ)
    (processed later : List (Fin input.val.dartCount))
    (site : Fin input.val.dartCount)
    (hdecomp : planarPottsSortedEdgeRepresentatives input.val =
      processed ++ site :: later)
    (index : Fin k) :
    Fin (seriesSubdivideAllPlanarPottsInput input k).val.dartCount :=
  let before := OriginalSeriesState.run
    (OriginalSeriesState.groupedSites processed k)
    (OriginalSeriesState.initial input)
  let after := OriginalSeriesState.run (List.replicate k site) before
  let root := OriginalSeriesState.runAppendedRoot before
    (List.replicate k site) (index.cast (by simp))
  show Fin (seriesSubdivideAllState input k).input.val.dartCount from
    seriesSortedGroup_final_state input k processed later site hdecomp ▸
      OriginalSeriesState.runExistingDart after
        (OriginalSeriesState.groupedSites later k) root

theorem seriesSortedGroup_outputRoot_val
    (input : PlanarPottsInput) (k : ℕ)
    (processed later : List (Fin input.val.dartCount))
    (site : Fin input.val.dartCount)
    (hdecomp : planarPottsSortedEdgeRepresentatives input.val =
      processed ++ site :: later)
    (index : Fin k) :
    (seriesSortedGroup_outputRoot input k processed later
      site hdecomp index).val =
    input.val.dartCount + 2 * (processed.length * k + index.val) := by
  have hcount :
      (OriginalSeriesState.run
        (OriginalSeriesState.groupedSites processed k)
        (OriginalSeriesState.initial input)).input.val.dartCount =
      input.val.dartCount + 2 * (processed.length * k) := by
    exact seriesSortedGroup_before_dartCount input k processed
  simp only [seriesSortedGroup_outputRoot,
    OriginalSeriesState.state_dart_val_transport,
    OriginalSeriesState.runExistingDart_val,
    OriginalSeriesState.runAppendedRoot_val, Fin.val_cast]
  rw [hcount]
  omega

/-- In the official all-edge output, the chosen original
representative pairs to the newest low dart of its own group. The
number is stated relative to the exact size of the earlier groups. -/
theorem seriesSortedGroup_final_pairing_site_val
    (input : PlanarPottsInput) (k : ℕ)
    (processed later : List (Fin input.val.dartCount))
    (site : Fin input.val.dartCount)
    (hdecomp : planarPottsSortedEdgeRepresentatives input.val =
      processed ++ site :: later) :
    let before := OriginalSeriesState.run
      (OriginalSeriesState.groupedSites processed (k + 1))
      (OriginalSeriesState.initial input)
    ((seriesSubdivideAllPlanarPottsInput input (k + 1)).val.pairing
      ((seriesSubdivideAllState input (k + 1)).oldDart site)).val =
      before.input.val.dartCount + 2 * k := by
  let before := OriginalSeriesState.run
    (OriginalSeriesState.groupedSites processed (k + 1))
    (OriginalSeriesState.initial input)
  let after := OriginalSeriesState.run
    (List.replicate (k + 1) site) before
  let finalState := OriginalSeriesState.run
    (OriginalSeriesState.groupedSites later (k + 1)) after
  have hgroup := OriginalSeriesState.run_replicate_pairing_active_val
    before site k
  have hsorted : ((processed ++ [site]) ++ later).Nodup := by
    have h := planarPottsSortedRepresentatives_nodup input
    rw [hdecomp] at h
    simpa only [List.append_assoc, List.singleton_append] using h
  have hlaterNodup := List.Nodup.of_append_right hsorted
  have hcross := (List.nodup_append.mp hsorted).2.2
  have hsiteMem : site ∈ planarPottsEdgeRepresentatives input.val :=
    sorted_member_of_decomposition input processed later
      site site hdecomp (by simp)
  have hfree : ∀ next ∈ later,
      after.input.val.pairing (after.oldDart next) =
        after.oldDart (input.val.pairing next) := by
    intro next hnext
    exact seriesSortedGroup_later_pair
      input (k + 1) processed later site next hdecomp hnext
  have hsep : ∀ first ∈ later, ∀ second ∈ later,
      first ≠ second → second ≠ input.val.pairing first := by
    intro first hfirst second hsecond _
    exact planarPottsRepresentative_ne_partner input second first
      (sorted_member_of_decomposition input processed later
        site second hdecomp (by simp [hsecond]))
      (sorted_member_of_decomposition input processed later
        site first hdecomp (by simp [hfirst]))
  have havoid : ∀ next ∈ later,
      site ≠ next ∧ site ≠ input.val.pairing next := by
    intro next hnext
    constructor
    · exact hcross site (by simp) next hnext
    · exact planarPottsRepresentative_ne_partner input site next
        hsiteMem
        (sorted_member_of_decomposition input processed later
          site next hdecomp (by simp [hnext]))
  have hsuffix :=
    OriginalSeriesState.run_groupedSites_preserves_disjoint_original_dart
      after (k + 1) later input.val.pairing site
      hlaterNodup hfree hsep havoid
  have hval := congrArg Fin.val hsuffix
  rw [← OriginalSeriesState.run_oldDart_eq_existing] at hval
  simp only [OriginalSeriesState.runExistingDart_val] at hval
  have hfinal : finalState =
      seriesSubdivideAllState input (k + 1) :=
    seriesSortedGroup_final_state input (k + 1)
      processed later site hdecomp
  change (finalState.input.val.pairing
      (finalState.oldDart site)).val =
    (after.input.val.pairing (after.oldDart site)).val at hval
  rw [hgroup] at hval
  rw [hfinal] at hval
  exact hval

/-- In a nonempty group, the original opposite dart pairs to the
first high dart after all later groups have been processed. -/
theorem seriesSortedGroup_final_pairing_original_partner_val
    (input : PlanarPottsInput) (k : ℕ)
    (processed later : List (Fin input.val.dartCount))
    (site : Fin input.val.dartCount)
    (hdecomp : planarPottsSortedEdgeRepresentatives input.val =
      processed ++ site :: later) :
    let before := OriginalSeriesState.run
      (OriginalSeriesState.groupedSites processed (k + 1))
      (OriginalSeriesState.initial input)
    ((seriesSubdivideAllPlanarPottsInput input (k + 1)).val.pairing
      ((seriesSubdivideAllState input (k + 1)).oldDart
        (input.val.pairing site))).val =
      before.input.val.dartCount + 1 := by
  let before := OriginalSeriesState.run
    (OriginalSeriesState.groupedSites processed (k + 1))
    (OriginalSeriesState.initial input)
  let after := OriginalSeriesState.run
    (List.replicate (k + 1) site) before
  let finalState := OriginalSeriesState.run
    (OriginalSeriesState.groupedSites later (k + 1)) after
  have hactive := seriesSortedGroup_active_pair
    input (k + 1) processed later site hdecomp
  have hgroup :=
    OriginalSeriesState.run_replicate_pairing_original_partner_val
      before site k
  rw [hactive,
    ← OriginalSeriesState.run_oldDart_eq_existing] at hgroup
  obtain ⟨hlaterNodup, hfree, hsep⟩ :=
    seriesSortedGroup_later_resources input (k + 1)
      processed later site hdecomp
  have hsorted : ((processed ++ [site]) ++ later).Nodup := by
    have h := planarPottsSortedRepresentatives_nodup input
    rw [hdecomp] at h
    simpa only [List.append_assoc, List.singleton_append] using h
  have hcross := (List.nodup_append.mp hsorted).2.2
  have havoid : ∀ next ∈ later,
      input.val.pairing site ≠ next ∧
        input.val.pairing site ≠ input.val.pairing next := by
    intro next hnext
    have hsiteNe : site ≠ next :=
      hcross site (by simp) next hnext
    constructor
    · intro heq
      exact (planarPottsRepresentative_ne_partner input next site
        (sorted_member_of_decomposition input processed later
          site next hdecomp (by simp [hnext]))
        (sorted_member_of_decomposition input processed later
          site site hdecomp (by simp))) heq.symm
    · exact planarPottsPartners_ne_of_representatives_ne
        input site next hsiteNe
  have hsuffix :=
    OriginalSeriesState.run_groupedSites_preserves_disjoint_original_dart
      after (k + 1) later input.val.pairing
      (input.val.pairing site) hlaterNodup hfree hsep havoid
  have hval := congrArg Fin.val hsuffix
  rw [← OriginalSeriesState.run_oldDart_eq_existing] at hval
  simp only [OriginalSeriesState.runExistingDart_val] at hval
  change (finalState.input.val.pairing
      (finalState.oldDart (input.val.pairing site))).val =
    (after.input.val.pairing
      (after.oldDart (input.val.pairing site))).val at hval
  rw [hgroup] at hval
  have hfinal : finalState =
      seriesSubdivideAllState input (k + 1) :=
    seriesSortedGroup_final_state input (k + 1)
      processed later site hdecomp
  rw [hfinal] at hval
  exact hval

/-- Interior edge pairings survive every later sorted group. The low
dart at block index `t` pairs to the high dart at block `t+1` in the
official all-edge output. -/
theorem seriesSortedGroup_final_pairing_interior_val
    (input : PlanarPottsInput) (k : ℕ)
    (processed later : List (Fin input.val.dartCount))
    (site : Fin input.val.dartCount)
    (hdecomp : planarPottsSortedEdgeRepresentatives input.val =
      processed ++ site :: later)
    (index : Fin (k + 1))
    (hnext : index.val + 1 < k + 1) :
    let before := OriginalSeriesState.run
      (OriginalSeriesState.groupedSites processed (k + 1))
      (OriginalSeriesState.initial input)
    ((seriesSubdivideAllPlanarPottsInput input (k + 1)).val.pairing
      (seriesSortedGroup_outputRoot input (k + 1)
        processed later site hdecomp index)).val =
      before.input.val.dartCount + 2 * (index.val + 1) + 1 := by
  let before := OriginalSeriesState.run
    (OriginalSeriesState.groupedSites processed (k + 1))
    (OriginalSeriesState.initial input)
  let after := OriginalSeriesState.run
    (List.replicate (k + 1) site) before
  let root := OriginalSeriesState.runAppendedRoot before
    (List.replicate (k + 1) site) (index.cast (by simp))
  let finalState := OriginalSeriesState.run
    (OriginalSeriesState.groupedSites later (k + 1)) after
  have hgroup := OriginalSeriesState.run_replicate_pairing_interior_val
    before site (k + 1) index hnext
  have hnew : input.val.dartCount ≤ root.val := by
    have hcount := OriginalSeriesState.run_dartCount
      (OriginalSeriesState.initial input)
      (OriginalSeriesState.groupedSites processed (k + 1))
    have hbound : input.val.dartCount ≤ before.input.val.dartCount := by
      have hcount' : before.input.val.dartCount =
          input.val.dartCount +
            2 * (OriginalSeriesState.groupedSites
              processed (k + 1)).length := by
        simpa only [before, OriginalSeriesState.initial] using hcount
      omega
    simp only [root, OriginalSeriesState.runAppendedRoot_val]
    omega
  obtain ⟨hlaterNodup, hfree, hsep⟩ :=
    seriesSortedGroup_later_resources input (k + 1)
      processed later site hdecomp
  have hsuffix := OriginalSeriesState.run_groupedSites_preserves_new_dart
    after (k + 1) later input.val.pairing root hnew
    hlaterNodup hfree hsep
  have hval := congrArg Fin.val hsuffix
  simp only [OriginalSeriesState.runExistingDart_val] at hval
  have hfinal : finalState =
      seriesSubdivideAllState input (k + 1) :=
    seriesSortedGroup_final_state input (k + 1)
      processed later site hdecomp
  have htrans := OriginalSeriesState.state_pairing_val_transport
    hfinal
    (OriginalSeriesState.runExistingDart after
      (OriginalSeriesState.groupedSites later (k + 1)) root)
  change ((seriesSubdivideAllPlanarPottsInput input (k + 1)).val.pairing
      (seriesSortedGroup_outputRoot input (k + 1)
        processed later site hdecomp index)).val =
    (finalState.input.val.pairing
      (OriginalSeriesState.runExistingDart after
        (OriginalSeriesState.groupedSites later (k + 1)) root)).val at htrans
  rw [hval, hgroup] at htrans
  exact htrans

end Undec.Core.Holant.Problem
