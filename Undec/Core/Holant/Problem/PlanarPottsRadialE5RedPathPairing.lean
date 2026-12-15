module

public import Undec.Core.Holant.Problem.PlanarPottsRadialE5RedPathBlocks
public import Undec.Core.Holant.Problem.PlanarPottsSeriesGroupInvariant
public import Mathlib.Tactic

/-!
# Pairing entries on the actual E5 red paths

The E5 red-only writer groups its subdivisions by an explicit list of
red-edge sites. Distinct entries of that list lie on distinct compact
edges. Consequently a completed group does not alter a later group's
active original edge, and later groups do not alter an appended dart.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source

private theorem radialE5RedGroup_preserves_remaining
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (extra : ℕ)
    (processed : List
      (Fin (radialSourceJoinedMap source.val source.property.1 k hk).dartCount))
    (remaining : Fin
      (radialSourceJoinedMap source.val source.property.1 k hk).dartCount)
    (hprocessedNodup : processed.Nodup)
    (hprocessed : ∀ site ∈ processed,
      site ∈ radialSourceJoinedExplicitRedEdgeSites source.val
        source.property.1 k hk)
    (hremaining : remaining ∈ radialSourceJoinedExplicitRedEdgeSites
      source.val source.property.1 k hk)
    (hnot : remaining ∉ processed) :
    let compact := radialE5CompactInput source k hk
    let state := OriginalSeriesState.run
      (OriginalSeriesState.groupedSites processed extra)
      (OriginalSeriesState.initial compact)
    state.input.val.pairing (state.oldDart remaining) =
      state.oldDart (compact.val.pairing remaining) := by
  let compact := radialE5CompactInput source k hk
  have hsep : ∀ first ∈ processed, ∀ second ∈ processed,
      first ≠ second →
        second ≠ compact.val.pairing first := by
    intro first hfirst second hsecond _
    exact (radialSourceJoinedExplicitRedEdgeSites_pairing_ne
      source.val source.property.1 k hk first second
      (hprocessed first hfirst) (hprocessed second hsecond)).symm
  have hremainingSep : ∀ first ∈ processed,
      remaining ≠ compact.val.pairing first := by
    intro first hfirst
    exact (radialSourceJoinedExplicitRedEdgeSites_pairing_ne
      source.val source.property.1 k hk first remaining
      (hprocessed first hfirst) hremaining).symm
  exact OriginalSeriesState.run_groupedSites_preserves_other_original_pair
    (OriginalSeriesState.initial compact) extra processed
    compact.val.pairing remaining (compact.val.pairing remaining)
    hprocessedNodup (by intro site _; rfl) hsep rfl hnot hremainingSep

/-- Before the group for `site`, its compact red edge remains intact.
This applies to source loops and parallel edges. -/
theorem radialE5RedGroup_active_pair
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (extra : ℕ)
    (processed later : List
      (Fin (radialSourceJoinedMap source.val source.property.1 k hk).dartCount))
    (site : Fin
      (radialSourceJoinedMap source.val source.property.1 k hk).dartCount)
    (hdecomp : radialSourceJoinedExplicitRedEdgeSites source.val
      source.property.1 k hk = processed ++ site :: later) :
    let compact := radialE5CompactInput source k hk
    let before := OriginalSeriesState.run
      (OriginalSeriesState.groupedSites processed extra)
      (OriginalSeriesState.initial compact)
    before.input.val.pairing (before.oldDart site) =
      before.oldDart (compact.val.pairing site) := by
  have hnodup : (processed ++ site :: later).Nodup := by
    rw [← hdecomp]
    exact radialSourceJoinedExplicitRedEdgeSites_nodup
      source.val source.property.1 k hk
  have hnot : site ∉ processed := by
    intro hmem
    exact (List.nodup_append.mp hnodup).2.2 site hmem site
      (by simp) rfl
  exact radialE5RedGroup_preserves_remaining source k hk extra
    processed site (List.Nodup.of_append_left hnodup)
    (by
      intro first hfirst
      rw [hdecomp]
      simp [hfirst])
    (by rw [hdecomp]; simp) hnot

/-- Once one red group has run, each later compact red edge remains
intact at its two original darts. -/
theorem radialE5RedGroup_later_pair
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (extra : ℕ)
    (processed later : List
      (Fin (radialSourceJoinedMap source.val source.property.1 k hk).dartCount))
    (site next : Fin
      (radialSourceJoinedMap source.val source.property.1 k hk).dartCount)
    (hdecomp : radialSourceJoinedExplicitRedEdgeSites source.val
      source.property.1 k hk = processed ++ site :: later)
    (hnext : next ∈ later) :
    let compact := radialE5CompactInput source k hk
    let after := OriginalSeriesState.run (List.replicate extra site)
      (OriginalSeriesState.run
        (OriginalSeriesState.groupedSites processed extra)
        (OriginalSeriesState.initial compact))
    after.input.val.pairing (after.oldDart next) =
      after.oldDart (compact.val.pairing next) := by
  have hnodup : ((processed ++ [site]) ++ later).Nodup := by
    have h := radialSourceJoinedExplicitRedEdgeSites_nodup
      source.val source.property.1 k hk
    rw [hdecomp] at h
    simpa only [List.append_assoc, List.singleton_append] using h
  have hnot : next ∉ processed ++ [site] := by
    intro hmem
    exact (List.nodup_append.mp hnodup).2.2 next hmem next hnext rfl
  have hpair := radialE5RedGroup_preserves_remaining source k hk
    extra (processed ++ [site]) next
    (List.Nodup.of_append_left hnodup)
    (by
      intro first hfirst
      rw [hdecomp]
      have hmem : first ∈ processed ∨ first = site := by
        simpa only [List.mem_append, List.mem_singleton] using hfirst
      rcases hmem with hp | hs
      · simp [hp]
      · simp [hs])
    (by rw [hdecomp]; simp [hnext]) hnot
  have hstate :
      OriginalSeriesState.run
        (OriginalSeriesState.groupedSites (processed ++ [site]) extra)
        (OriginalSeriesState.initial (radialE5CompactInput source k hk)) =
      OriginalSeriesState.run (List.replicate extra site)
        (OriginalSeriesState.run
          (OriginalSeriesState.groupedSites processed extra)
          (OriginalSeriesState.initial (radialE5CompactInput source k hk))) := by
    simp only [OriginalSeriesState.groupedSites, List.flatMap_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact OriginalSeriesState.run_append _ _ _
  dsimp only at hpair ⊢
  rw [hstate] at hpair
  exact hpair

/-- The later red groups satisfy the protected-dart preservation
theorem after the chosen group runs. -/
theorem radialE5RedGroup_later_resources
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (extra : ℕ)
    (processed later : List
      (Fin (radialSourceJoinedMap source.val source.property.1 k hk).dartCount))
    (site : Fin
      (radialSourceJoinedMap source.val source.property.1 k hk).dartCount)
    (hdecomp : radialSourceJoinedExplicitRedEdgeSites source.val
      source.property.1 k hk = processed ++ site :: later) :
    let compact := radialE5CompactInput source k hk
    let after := OriginalSeriesState.run (List.replicate extra site)
      (OriginalSeriesState.run
        (OriginalSeriesState.groupedSites processed extra)
        (OriginalSeriesState.initial compact))
    later.Nodup ∧
      (∀ next ∈ later,
        after.input.val.pairing (after.oldDart next) =
          after.oldDart (compact.val.pairing next)) ∧
      (∀ first ∈ later, ∀ second ∈ later,
        first ≠ second → second ≠ compact.val.pairing first) := by
  have hnodup : ((processed ++ [site]) ++ later).Nodup := by
    have h := radialSourceJoinedExplicitRedEdgeSites_nodup
      source.val source.property.1 k hk
    rw [hdecomp] at h
    simpa only [List.append_assoc, List.singleton_append] using h
  refine ⟨List.Nodup.of_append_right hnodup, ?_, ?_⟩
  · intro next hnext
    exact radialE5RedGroup_later_pair source k hk extra
      processed later site next hdecomp hnext
  · intro first hfirst second hsecond _
    exact (radialSourceJoinedExplicitRedEdgeSites_pairing_ne
      source.val source.property.1 k hk first second
      (by rw [hdecomp]; simp [hfirst])
      (by rw [hdecomp]; simp [hsecond])).symm

/-- Split the exact red-only writer into completed, current, and
later groups. -/
theorem radialE5RedGroup_final_state
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (extra : ℕ)
    (processed later : List
      (Fin (radialSourceJoinedMap source.val source.property.1 k hk).dartCount))
    (site : Fin
      (radialSourceJoinedMap source.val source.property.1 k hk).dartCount)
    (hdecomp : radialSourceJoinedExplicitRedEdgeSites source.val
      source.property.1 k hk = processed ++ site :: later) :
    OriginalSeriesState.run
      (OriginalSeriesState.groupedSites later extra)
      (OriginalSeriesState.run (List.replicate extra site)
        (OriginalSeriesState.run
          (OriginalSeriesState.groupedSites processed extra)
          (OriginalSeriesState.initial (radialE5CompactInput source k hk)))) =
    radialSourceJoinedRedSubdivisionState source.val source.property.1
      k hk (radialSourceJoinedMap_isPlane_of_source
        source.val source.property k hk) extra := by
  unfold radialSourceJoinedRedSubdivisionState
    radialSourceJoinedRedSubdivisionSites
    radialE5CompactInput
  rw [hdecomp]
  simp only [OriginalSeriesState.groupedSites, List.flatMap_append,
    List.flatMap_cons]
  rw [OriginalSeriesState.run_append, OriginalSeriesState.run_append]

/-- The low dart of one block, viewed in the final red-only output.
Its numeric value is independent of the later groups. -/
noncomputable def radialE5RedGroup_outputRoot
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (extra : ℕ)
    (processed later : List
      (Fin (radialSourceJoinedMap source.val source.property.1 k hk).dartCount))
    (site : Fin
      (radialSourceJoinedMap source.val source.property.1 k hk).dartCount)
    (hdecomp : radialSourceJoinedExplicitRedEdgeSites source.val
      source.property.1 k hk = processed ++ site :: later)
    (index : Fin extra) :
    Fin (radialSourceJoinedRedSubdivisionInput source.val
      source.property.1 k hk
      (radialSourceJoinedMap_isPlane_of_source
        source.val source.property k hk) extra).val.dartCount :=
  let before := OriginalSeriesState.run
    (OriginalSeriesState.groupedSites processed extra)
    (OriginalSeriesState.initial (radialE5CompactInput source k hk))
  let after := OriginalSeriesState.run (List.replicate extra site) before
  let root := OriginalSeriesState.runAppendedRoot before
    (List.replicate extra site) (index.cast (by simp))
  show Fin (radialSourceJoinedRedSubdivisionState source.val
    source.property.1 k hk (radialSourceJoinedMap_isPlane_of_source
      source.val source.property k hk) extra).input.val.dartCount from
    radialE5RedGroup_final_state source k hk extra
      processed later site hdecomp ▸
        OriginalSeriesState.runExistingDart after
          (OriginalSeriesState.groupedSites later extra) root

@[simp] theorem radialE5RedGroup_outputRoot_val
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (extra : ℕ)
    (processed later : List
      (Fin (radialSourceJoinedMap source.val source.property.1 k hk).dartCount))
    (site : Fin
      (radialSourceJoinedMap source.val source.property.1 k hk).dartCount)
    (hdecomp : radialSourceJoinedExplicitRedEdgeSites source.val
      source.property.1 k hk = processed ++ site :: later)
    (index : Fin extra) :
    (radialE5RedGroup_outputRoot source k hk extra
      processed later site hdecomp index).val =
      (radialSourceJoinedMap source.val source.property.1 k hk).dartCount +
        2 * (processed.length * extra + index.val) := by
  have hcount := OriginalSeriesState.run_dartCount
    (OriginalSeriesState.initial (radialE5CompactInput source k hk))
    (OriginalSeriesState.groupedSites processed extra)
  simp only [radialE5RedGroup_outputRoot,
    OriginalSeriesState.state_dart_val_transport,
    OriginalSeriesState.runExistingDart_val,
    OriginalSeriesState.runAppendedRoot_val, Fin.val_cast]
  simp [OriginalSeriesState.groupedSites,
    OriginalSeriesState.initial, radialE5CompactInput] at hcount ⊢
  omega

/-- An interior low dart of a completed red group pairs to the high
dart in the next block. Later red groups preserve this pairing. -/
theorem radialE5RedGroup_final_pairing_interior_val
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (extra : ℕ)
    (processed later : List
      (Fin (radialSourceJoinedMap source.val source.property.1 k hk).dartCount))
    (site : Fin
      (radialSourceJoinedMap source.val source.property.1 k hk).dartCount)
    (hdecomp : radialSourceJoinedExplicitRedEdgeSites source.val
      source.property.1 k hk = processed ++ site :: later)
    (index : Fin extra) (hnext : index.val + 1 < extra) :
    let before := OriginalSeriesState.run
      (OriginalSeriesState.groupedSites processed extra)
      (OriginalSeriesState.initial (radialE5CompactInput source k hk))
    ((radialSourceJoinedRedSubdivisionInput source.val source.property.1
      k hk (radialSourceJoinedMap_isPlane_of_source
        source.val source.property k hk) extra).val.pairing
      (radialE5RedGroup_outputRoot source k hk extra
        processed later site hdecomp index)).val =
      before.input.val.dartCount + 2 * (index.val + 1) + 1 := by
  let before := OriginalSeriesState.run
    (OriginalSeriesState.groupedSites processed extra)
    (OriginalSeriesState.initial (radialE5CompactInput source k hk))
  let after := OriginalSeriesState.run (List.replicate extra site) before
  let root := OriginalSeriesState.runAppendedRoot before
    (List.replicate extra site) (index.cast (by simp))
  let finalState := OriginalSeriesState.run
    (OriginalSeriesState.groupedSites later extra) after
  have hgroup := OriginalSeriesState.run_replicate_pairing_interior_val
    before site extra index hnext
  have hnew : (radialSourceJoinedMap source.val source.property.1
      k hk).dartCount ≤ root.val := by
    have hcount := OriginalSeriesState.run_dartCount
      (OriginalSeriesState.initial (radialE5CompactInput source k hk))
      (OriginalSeriesState.groupedSites processed extra)
    have hbound :
        (radialSourceJoinedMap source.val source.property.1
          k hk).dartCount ≤ before.input.val.dartCount := by
      have hcount' : before.input.val.dartCount =
          (radialSourceJoinedMap source.val source.property.1
            k hk).dartCount +
            2 * (OriginalSeriesState.groupedSites processed extra).length := by
        simpa only [before, OriginalSeriesState.initial,
          radialE5CompactInput] using hcount
      omega
    simp only [root, OriginalSeriesState.runAppendedRoot_val]
    omega
  obtain ⟨hlaterNodup, hfree, hsep⟩ :=
    radialE5RedGroup_later_resources source k hk extra
      processed later site hdecomp
  have hsuffix := OriginalSeriesState.run_groupedSites_preserves_new_dart
    after extra later
    (radialE5CompactInput source k hk).val.pairing root hnew
    hlaterNodup hfree hsep
  have hval := congrArg Fin.val hsuffix
  simp only [OriginalSeriesState.runExistingDart_val] at hval
  have hfinal : finalState =
      radialSourceJoinedRedSubdivisionState source.val source.property.1
        k hk (radialSourceJoinedMap_isPlane_of_source
          source.val source.property k hk) extra :=
    radialE5RedGroup_final_state source k hk extra
      processed later site hdecomp
  have htrans := OriginalSeriesState.state_pairing_val_transport
    hfinal
    (OriginalSeriesState.runExistingDart after
      (OriginalSeriesState.groupedSites later extra) root)
  change ((radialSourceJoinedRedSubdivisionInput source.val
      source.property.1 k hk
      (radialSourceJoinedMap_isPlane_of_source
        source.val source.property k hk) extra).val.pairing
      (radialE5RedGroup_outputRoot source k hk extra
        processed later site hdecomp index)).val =
    (finalState.input.val.pairing
      (OriginalSeriesState.runExistingDart after
        (OriginalSeriesState.groupedSites later extra) root)).val at htrans
  rw [hval, hgroup] at htrans
  exact htrans

/-- The decomposition's group dart is the numbered physical E5 block
whenever its prefix has the stated number of red sites. -/
theorem radialE5RedBlockRoot_eq_group_outputRoot
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (processed later : List
      (Fin (radialSourceJoinedMap source.val source.property.1 k hk).dartCount))
    (site : Fin
      (radialSourceJoinedMap source.val source.property.1 k hk).dartCount)
    (hdecomp : radialSourceJoinedExplicitRedEdgeSites source.val
      source.property.1 k hk = processed ++ site :: later)
    (redSite : Fin (source.val.edgeCount * (2 * k * (k + 1))))
    (hnumber : processed.length = redSite.val)
    (step : Fin (pottsE5RedPathLength k source.val.edgeCount - 1)) :
    radialE5RedBlockRoot source k hk redSite step =
      radialE5RedGroup_outputRoot source k hk
        (pottsE5RedPathLength k source.val.edgeCount - 1)
        processed later site hdecomp step := by
  apply Fin.ext
  rw [radialE5RedBlockRoot_val,
    radialE5RedGroup_outputRoot_val, hnumber]

/-- In the official E5 input, consecutive blocks on one named red
path meet along a paired edge. The decomposition and index hypotheses
expose the precise list-site correspondence used here. -/
theorem radialE5RedBlockRoot_pairing_nextLeaf_of_decomposition
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (processed later : List
      (Fin (radialSourceJoinedMap source.val source.property.1 k hk).dartCount))
    (site : Fin
      (radialSourceJoinedMap source.val source.property.1 k hk).dartCount)
    (hdecomp : radialSourceJoinedExplicitRedEdgeSites source.val
      source.property.1 k hk = processed ++ site :: later)
    (redSite : Fin (source.val.edgeCount * (2 * k * (k + 1))))
    (hnumber : processed.length = redSite.val)
    (step : Fin (pottsE5RedPathLength k source.val.edgeCount - 1))
    (hnext : step.val + 1 <
      pottsE5RedPathLength k source.val.edgeCount - 1) :
    (radialSourceE5Input source k hk).val.pairing
      (radialE5RedBlockRoot source k hk redSite step) =
        radialE5RedBlockLeaf source k hk redSite
          ⟨step.val + 1, hnext⟩ := by
  let extra := pottsE5RedPathLength k source.val.edgeCount - 1
  have hcount := OriginalSeriesState.run_dartCount
    (OriginalSeriesState.initial (radialE5CompactInput source k hk))
    (OriginalSeriesState.groupedSites processed extra)
  have hcount' :
      (OriginalSeriesState.run
        (OriginalSeriesState.groupedSites processed extra)
        (OriginalSeriesState.initial (radialE5CompactInput source k hk))).input.val.dartCount =
      (radialSourceJoinedMap source.val source.property.1 k hk).dartCount +
        2 * (processed.length * extra) := by
    simpa [OriginalSeriesState.groupedSites,
      OriginalSeriesState.initial, radialE5CompactInput] using hcount
  apply Fin.ext
  change ((radialSourceJoinedRedSubdivisionInput source.val
      source.property.1 k hk
      (radialSourceJoinedMap_isPlane_of_source
        source.val source.property k hk) extra).val.pairing
      (radialE5RedBlockRoot source k hk redSite step)).val = _
  rw [radialE5RedBlockRoot_eq_group_outputRoot source k hk
    processed later site hdecomp redSite hnumber step]
  rw [radialE5RedGroup_final_pairing_interior_val source k hk extra
    processed later site hdecomp step hnext]
  rw [radialE5RedBlockLeaf_val]
  rw [hcount', hnumber]
  change
    (radialSourceJoinedMap source.val source.property.1 k hk).dartCount +
        2 * (redSite.val * extra) + 2 * (step.val + 1) + 1 =
      (radialSourceJoinedMap source.val source.property.1 k hk).dartCount +
        2 * (redSite.val * extra + (step.val + 1)) + 1
  ring

/-- Every interior pair of consecutive blocks on any physical red
path is connected by an actual paired edge of the official E5 input. -/
theorem radialE5RedBlockRoot_pairing_nextLeaf
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (redSite : Fin (source.val.edgeCount * (2 * k * (k + 1))))
    (step : Fin (pottsE5RedPathLength k source.val.edgeCount - 1))
    (hnext : step.val + 1 <
      pottsE5RedPathLength k source.val.edgeCount - 1) :
    (radialSourceE5Input source k hk).val.pairing
      (radialE5RedBlockRoot source k hk redSite step) =
        radialE5RedBlockLeaf source k hk redSite
          ⟨step.val + 1, hnext⟩ := by
  let sites := radialSourceJoinedExplicitRedEdgeSites
    source.val source.property.1 k hk
  let red : Fin sites.length :=
    Fin.cast (radialSourceJoinedExplicitRedEdgeSites_length
      source.val source.property.1 k hk).symm redSite
  let processed := sites.take red.val
  let later := sites.drop (red.val + 1)
  let site := sites[red]
  have hdecomp : radialSourceJoinedExplicitRedEdgeSites
      source.val source.property.1 k hk =
      processed ++ site :: later := by
    change sites = sites.take red.val ++
      sites.get red :: sites.drop (red.val + 1)
    rw [List.cons_get_drop_succ]
    exact (List.take_append_drop red.val sites).symm
  have hnumber : processed.length = redSite.val := by
    have hredval : red.val = redSite.val := rfl
    have htake : processed.length = red.val := by
      simp [processed, red.isLt.le]
    exact htake.trans hredval
  exact radialE5RedBlockRoot_pairing_nextLeaf_of_decomposition
    source k hk processed later site hdecomp redSite hnumber step hnext

end Undec.Core.Holant.Problem
