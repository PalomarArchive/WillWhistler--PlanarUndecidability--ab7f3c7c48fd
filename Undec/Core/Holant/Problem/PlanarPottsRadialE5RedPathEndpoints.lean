module

public import Undec.Core.Holant.Problem.PlanarPottsRadialE5SelectedPath
public import Mathlib.Tactic

/-!
# Endpoint pairings of the red-only E5 paths

The original site dart pairs to the last appended low dart; the
original opposite dart pairs to the first appended high dart. The
same-site iteration proves each equation at one red group, and the
disjoint-site invariant preserves it through all later groups.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source

/-- The original active dart remains paired with the newest low dart
after every later red group. -/
theorem radialE5RedGroup_final_pairing_site_val
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (steps : ℕ)
    (processed later : List
      (Fin (radialSourceJoinedMap source.val source.property.1 k hk).dartCount))
    (site : Fin
      (radialSourceJoinedMap source.val source.property.1 k hk).dartCount)
    (hdecomp : radialSourceJoinedExplicitRedEdgeSites source.val
      source.property.1 k hk = processed ++ site :: later) :
    let compact := radialE5CompactInput source k hk
    let before := OriginalSeriesState.run
      (OriginalSeriesState.groupedSites processed (steps + 1))
      (OriginalSeriesState.initial compact)
    ((radialSourceJoinedRedSubdivisionInput source.val source.property.1
      k hk (radialSourceJoinedMap_isPlane_of_source
        source.val source.property k hk) (steps + 1)).val.pairing
      ((radialSourceJoinedRedSubdivisionState source.val source.property.1
        k hk (radialSourceJoinedMap_isPlane_of_source
          source.val source.property k hk) (steps + 1)).oldDart site)).val =
      before.input.val.dartCount + 2 * steps := by
  let compact := radialE5CompactInput source k hk
  let before := OriginalSeriesState.run
    (OriginalSeriesState.groupedSites processed (steps + 1))
    (OriginalSeriesState.initial compact)
  let after := OriginalSeriesState.run
    (List.replicate (steps + 1) site) before
  let finalState := OriginalSeriesState.run
    (OriginalSeriesState.groupedSites later (steps + 1)) after
  have hgroup := OriginalSeriesState.run_replicate_pairing_active_val
    before site steps
  have hnodup : ((processed ++ [site]) ++ later).Nodup := by
    have h := radialSourceJoinedExplicitRedEdgeSites_nodup
      source.val source.property.1 k hk
    rw [hdecomp] at h
    simpa only [List.append_assoc, List.singleton_append] using h
  have hcross := (List.nodup_append.mp hnodup).2.2
  obtain ⟨hlaterNodup, hfree, hsep⟩ :=
    radialE5RedGroup_later_resources source k hk (steps + 1)
      processed later site hdecomp
  have havoid : ∀ next ∈ later,
      site ≠ next ∧ site ≠ compact.val.pairing next := by
    intro next hnext
    constructor
    · exact hcross site (by simp) next hnext
    · exact (radialSourceJoinedExplicitRedEdgeSites_pairing_ne
        source.val source.property.1 k hk next site
        (by rw [hdecomp]; simp [hnext])
        (by rw [hdecomp]; simp)).symm
  have hsuffix :=
    OriginalSeriesState.run_groupedSites_preserves_disjoint_original_dart
      after (steps + 1) later compact.val.pairing site
      hlaterNodup hfree hsep havoid
  have hval := congrArg Fin.val hsuffix
  rw [← OriginalSeriesState.run_oldDart_eq_existing] at hval
  simp only [OriginalSeriesState.runExistingDart_val] at hval
  have hfinal : finalState =
      radialSourceJoinedRedSubdivisionState source.val source.property.1
        k hk (radialSourceJoinedMap_isPlane_of_source
          source.val source.property k hk) (steps + 1) :=
    radialE5RedGroup_final_state source k hk (steps + 1)
      processed later site hdecomp
  change (finalState.input.val.pairing
      (finalState.oldDart site)).val =
    (after.input.val.pairing (after.oldDart site)).val at hval
  rw [hgroup] at hval
  rw [hfinal] at hval
  exact hval

/-- The original opposite dart remains paired with the first high
dart after every later red group. -/
theorem radialE5RedGroup_final_pairing_original_partner_val
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (steps : ℕ)
    (processed later : List
      (Fin (radialSourceJoinedMap source.val source.property.1 k hk).dartCount))
    (site : Fin
      (radialSourceJoinedMap source.val source.property.1 k hk).dartCount)
    (hdecomp : radialSourceJoinedExplicitRedEdgeSites source.val
      source.property.1 k hk = processed ++ site :: later) :
    let compact := radialE5CompactInput source k hk
    let before := OriginalSeriesState.run
      (OriginalSeriesState.groupedSites processed (steps + 1))
      (OriginalSeriesState.initial compact)
    ((radialSourceJoinedRedSubdivisionInput source.val source.property.1
      k hk (radialSourceJoinedMap_isPlane_of_source
        source.val source.property k hk) (steps + 1)).val.pairing
      ((radialSourceJoinedRedSubdivisionState source.val source.property.1
        k hk (radialSourceJoinedMap_isPlane_of_source
          source.val source.property k hk) (steps + 1)).oldDart
        (compact.val.pairing site))).val =
      before.input.val.dartCount + 1 := by
  let compact := radialE5CompactInput source k hk
  let before := OriginalSeriesState.run
    (OriginalSeriesState.groupedSites processed (steps + 1))
    (OriginalSeriesState.initial compact)
  let after := OriginalSeriesState.run
    (List.replicate (steps + 1) site) before
  let finalState := OriginalSeriesState.run
    (OriginalSeriesState.groupedSites later (steps + 1)) after
  have hactive := radialE5RedGroup_active_pair source k hk
    (steps + 1) processed later site hdecomp
  have hgroup :=
    OriginalSeriesState.run_replicate_pairing_original_partner_val
      before site steps
  rw [hactive] at hgroup
  change (after.input.val.pairing
      (OriginalSeriesState.runExistingDart before
        (List.replicate (steps + 1) site)
        (before.oldDart (compact.val.pairing site)))).val =
      before.input.val.dartCount + 1 at hgroup
  have hsame :
      OriginalSeriesState.runExistingDart before
        (List.replicate (steps + 1) site)
        (before.oldDart (compact.val.pairing site)) =
      after.oldDart (compact.val.pairing site) :=
    (OriginalSeriesState.run_oldDart_eq_existing before
      (List.replicate (steps + 1) site)
      (compact.val.pairing site)).symm
  rw [hsame] at hgroup
  have hnodup : ((processed ++ [site]) ++ later).Nodup := by
    have h := radialSourceJoinedExplicitRedEdgeSites_nodup
      source.val source.property.1 k hk
    rw [hdecomp] at h
    simpa only [List.append_assoc, List.singleton_append] using h
  have hcross := (List.nodup_append.mp hnodup).2.2
  obtain ⟨hlaterNodup, hfree, hsep⟩ :=
    radialE5RedGroup_later_resources source k hk (steps + 1)
      processed later site hdecomp
  have havoid : ∀ next ∈ later,
      compact.val.pairing site ≠ next ∧
        compact.val.pairing site ≠ compact.val.pairing next := by
    intro next hnext
    have hsiteNe : site ≠ next := hcross site (by simp) next hnext
    constructor
    · exact radialSourceJoinedExplicitRedEdgeSites_pairing_ne
        source.val source.property.1 k hk site next
        (by rw [hdecomp]; simp)
        (by rw [hdecomp]; simp [hnext])
    · intro heq
      apply hsiteNe
      have h := congrArg compact.val.pairing heq
      rw [compact.property.1.2.1 site,
        compact.property.1.2.1 next] at h
      exact h
  have hsuffix :=
    OriginalSeriesState.run_groupedSites_preserves_disjoint_original_dart
      after (steps + 1) later compact.val.pairing
      (compact.val.pairing site) hlaterNodup hfree hsep havoid
  have hval := congrArg Fin.val hsuffix
  have hsameFinal :
      OriginalSeriesState.runExistingDart after
        (OriginalSeriesState.groupedSites later (steps + 1))
        (after.oldDart (compact.val.pairing site)) =
      finalState.oldDart (compact.val.pairing site) :=
    (OriginalSeriesState.run_oldDart_eq_existing after
      (OriginalSeriesState.groupedSites later (steps + 1))
      (compact.val.pairing site)).symm
  rw [hsameFinal] at hval
  simp only [OriginalSeriesState.runExistingDart_val] at hval
  change (finalState.input.val.pairing
      (finalState.oldDart (compact.val.pairing site))).val =
    (after.input.val.pairing
      (after.oldDart (compact.val.pairing site))).val at hval
  rw [hgroup] at hval
  have hfinal : finalState =
      radialSourceJoinedRedSubdivisionState source.val source.property.1
        k hk (radialSourceJoinedMap_isPlane_of_source
          source.val source.property k hk) (steps + 1) :=
    radialE5RedGroup_final_state source k hk (steps + 1)
      processed later site hdecomp
  rw [hfinal] at hval
  exact hval

/-- The compact red-edge dart at a numbered explicit site. -/
noncomputable def radialE5RedSiteAt
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (redSite : Fin (source.val.edgeCount * (2 * k * (k + 1)))) :
    Fin (radialSourceJoinedMap source.val source.property.1 k hk).dartCount :=
  (radialSourceJoinedExplicitRedEdgeSites source.val
    source.property.1 k hk)[Fin.cast
      (radialSourceJoinedExplicitRedEdgeSites_length
        source.val source.property.1 k hk).symm redSite]

/-- Retain one compact numeric dart in the official red-subdivided
input. -/
noncomputable def radialE5OldDart
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (dart : Fin
      (radialSourceJoinedMap source.val source.property.1 k hk).dartCount) :
    Fin (radialSourceE5Input source k hk).val.dartCount :=
  (radialSourceJoinedRedSubdivisionState source.val source.property.1
    k hk (radialSourceJoinedMap_isPlane_of_source
      source.val source.property k hk)
    (pottsE5RedPathLength k source.val.edgeCount - 1)).oldDart dart

@[simp] theorem radialE5OldDart_val
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (dart : Fin
      (radialSourceJoinedMap source.val source.property.1 k hk).dartCount) :
    (radialE5OldDart source k hk dart).val = dart.val := by
  exact OriginalSeriesState.oldDart_val _ dart

theorem radialE5RedSiteAt_decomposition
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (redSite : Fin (source.val.edgeCount * (2 * k * (k + 1)))) :
    ∃ processed later : List
        (Fin (radialSourceJoinedMap source.val source.property.1 k hk).dartCount),
      radialSourceJoinedExplicitRedEdgeSites source.val
          source.property.1 k hk =
        processed ++ radialE5RedSiteAt source k hk redSite :: later ∧
      processed.length = redSite.val := by
  let sites := radialSourceJoinedExplicitRedEdgeSites
    source.val source.property.1 k hk
  let red : Fin sites.length :=
    Fin.cast (radialSourceJoinedExplicitRedEdgeSites_length
      source.val source.property.1 k hk).symm redSite
  refine ⟨sites.take red.val, sites.drop (red.val + 1), ?_, ?_⟩
  · change sites = sites.take red.val ++
      sites.get red :: sites.drop (red.val + 1)
    rw [List.cons_get_drop_succ]
    exact (List.take_append_drop red.val sites).symm
  · have htake : (sites.take red.val).length = red.val := by
      simp [red.isLt.le]
    exact htake.trans rfl

/-- In the official E5 input, the original red site pairs to the
last low dart appended along its path. -/
theorem radialE5RedSiteAt_pairing_lastRoot
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (redSite : Fin (source.val.edgeCount * (2 * k * (k + 1)))) :
    (radialSourceE5Input source k hk).val.pairing
      (radialE5OldDart source k hk
        (radialE5RedSiteAt source k hk redSite)) =
      radialE5RedBlockRoot source k hk redSite
        ⟨pottsE5RedPathLength k source.val.edgeCount - 1 - 1,
          by have hp := radialE5RedExtra_pos source k hk; omega⟩ := by
  let extra := pottsE5RedPathLength k source.val.edgeCount - 1
  let steps := extra - 1
  have hextra : 0 < extra := radialE5RedExtra_pos source k hk
  have hsteps : steps + 1 = extra := Nat.sub_add_cancel
    (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hextra))
  obtain ⟨processed, later, hdecomp, hnumber⟩ :=
    radialE5RedSiteAt_decomposition source k hk redSite
  have hgen := radialE5RedGroup_final_pairing_site_val source k hk
    steps processed later (radialE5RedSiteAt source k hk redSite) hdecomp
  rw [hsteps] at hgen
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
  rw [radialE5RedBlockRoot_val]
  change ((radialSourceE5Input source k hk).val.pairing
      (radialE5OldDart source k hk
        (radialE5RedSiteAt source k hk redSite))).val =
    (radialSourceJoinedMap source.val source.property.1 k hk).dartCount +
      2 * (redSite.val * extra + (extra - 1))
  change ((radialSourceE5Input source k hk).val.pairing
      (radialE5OldDart source k hk
        (radialE5RedSiteAt source k hk redSite))).val =
    (OriginalSeriesState.run
      (OriginalSeriesState.groupedSites processed extra)
      (OriginalSeriesState.initial (radialE5CompactInput source k hk))).input.val.dartCount +
      2 * steps at hgen
  rw [hcount', hnumber] at hgen
  omega

/-- In the official E5 input, the original opposite red dart pairs
to the first high dart appended along its path. -/
theorem radialE5RedMate_pairing_firstLeaf
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (redSite : Fin (source.val.edgeCount * (2 * k * (k + 1)))) :
    (radialSourceE5Input source k hk).val.pairing
      (radialE5OldDart source k hk
        ((radialE5CompactInput source k hk).val.pairing
          (radialE5RedSiteAt source k hk redSite))) =
      radialE5RedBlockLeaf source k hk redSite
        ⟨0, radialE5RedExtra_pos source k hk⟩ := by
  let extra := pottsE5RedPathLength k source.val.edgeCount - 1
  let steps := extra - 1
  have hextra : 0 < extra := radialE5RedExtra_pos source k hk
  have hsteps : steps + 1 = extra := Nat.sub_add_cancel
    (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hextra))
  obtain ⟨processed, later, hdecomp, hnumber⟩ :=
    radialE5RedSiteAt_decomposition source k hk redSite
  have hgen := radialE5RedGroup_final_pairing_original_partner_val
    source k hk steps processed later
    (radialE5RedSiteAt source k hk redSite) hdecomp
  rw [hsteps] at hgen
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
  rw [radialE5RedBlockLeaf_val]
  change ((radialSourceE5Input source k hk).val.pairing
      (radialE5OldDart source k hk
        ((radialE5CompactInput source k hk).val.pairing
          (radialE5RedSiteAt source k hk redSite)))).val =
    (radialSourceJoinedMap source.val source.property.1 k hk).dartCount +
      2 * (redSite.val * extra) + 1
  change ((radialSourceE5Input source k hk).val.pairing
      (radialE5OldDart source k hk
        ((radialE5CompactInput source k hk).val.pairing
          (radialE5RedSiteAt source k hk redSite)))).val =
    (OriginalSeriesState.run
      (OriginalSeriesState.groupedSites processed extra)
      (OriginalSeriesState.initial (radialE5CompactInput source k hk))).input.val.dartCount +
      1 at hgen
  rw [hcount', hnumber] at hgen
  exact hgen

/-- The first named path edge has the old opposite dart as its
canonical output representative. -/
theorem radialE5RedPathEdgeRepresentative_first
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (redSite : Fin (source.val.edgeCount * (2 * k * (k + 1)))) :
    radialE5RedPathEdgeRepresentative source k hk redSite
      ((⟨0, radialE5RedExtra_pos source k hk⟩ : Fin
        (pottsE5RedPathLength k source.val.edgeCount - 1)).castSucc) =
    radialE5OldDart source k hk
      ((radialSourceJoinedMap source.val source.property.1 k hk).pairing
        (radialE5RedSiteAt source k hk redSite)) := by
  let output := radialSourceE5Input source k hk
  let mate := radialE5OldDart source k hk
    ((radialSourceJoinedMap source.val source.property.1 k hk).pairing
      (radialE5RedSiteAt source k hk redSite))
  let leaf := radialE5RedBlockLeaf source k hk redSite
    ⟨0, radialE5RedExtra_pos source k hk⟩
  have hpair : output.val.pairing leaf = mate := by
    have h := congrArg output.val.pairing
      (radialE5RedMate_pairing_firstLeaf source k hk redSite)
    rw [output.property.1.2.1] at h
    exact h.symm
  have hlt : mate < leaf := by
    apply Fin.lt_def.mpr
    change (radialE5OldDart source k hk
      ((radialSourceJoinedMap source.val source.property.1 k hk).pairing
        (radialE5RedSiteAt source k hk redSite))).val <
      (radialE5RedBlockLeaf source k hk redSite
        ⟨0, radialE5RedExtra_pos source k hk⟩).val
    rw [radialE5OldDart_val, radialE5RedBlockLeaf_val]
    have hmLt := ((radialSourceJoinedMap source.val source.property.1 k hk).pairing
      (radialE5RedSiteAt source k hk redSite)).isLt
    omega
  unfold radialE5RedPathEdgeRepresentative
  dsimp only
  rw [radialE5RedPathEdgeDart_beforeLast]
  change min leaf (output.val.pairing leaf) = mate
  rw [hpair]
  exact min_eq_right hlt.le

/-- The final named path edge has the original site dart as its
canonical output representative. -/
theorem radialE5RedPathEdgeRepresentative_last
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (redSite : Fin (source.val.edgeCount * (2 * k * (k + 1)))) :
    radialE5RedPathEdgeRepresentative source k hk redSite
      (Fin.last (pottsE5RedPathLength k source.val.edgeCount - 1)) =
    radialE5OldDart source k hk
      (radialE5RedSiteAt source k hk redSite) := by
  let output := radialSourceE5Input source k hk
  let site := radialE5OldDart source k hk
    (radialE5RedSiteAt source k hk redSite)
  let root := radialE5RedBlockRoot source k hk redSite
    ⟨pottsE5RedPathLength k source.val.edgeCount - 1 - 1,
      by have hp := radialE5RedExtra_pos source k hk; omega⟩
  have hpair : output.val.pairing root = site := by
    have h := congrArg output.val.pairing
      (radialE5RedSiteAt_pairing_lastRoot source k hk redSite)
    rw [output.property.1.2.1] at h
    exact h.symm
  have hlt : site < root := by
    apply Fin.lt_def.mpr
    change (radialE5OldDart source k hk
      (radialE5RedSiteAt source k hk redSite)).val <
      (radialE5RedBlockRoot source k hk redSite
        ⟨pottsE5RedPathLength k source.val.edgeCount - 1 - 1,
          by have hp := radialE5RedExtra_pos source k hk; omega⟩).val
    rw [radialE5OldDart_val, radialE5RedBlockRoot_val]
    have hsLt := (radialE5RedSiteAt source k hk redSite).isLt
    omega
  unfold radialE5RedPathEdgeRepresentative
  dsimp only
  rw [radialE5RedPathEdgeDart_last]
  change min root (output.val.pairing root) = site
  rw [hpair]
  exact min_eq_right hlt.le

/-- Each interior named path edge has the low dart of the preceding
block as its canonical output representative. -/
theorem radialE5RedPathEdgeRepresentative_interior
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (redSite : Fin (source.val.edgeCount * (2 * k * (k + 1))))
    (step : Fin (pottsE5RedPathLength k source.val.edgeCount - 1))
    (hnext : step.val + 1 <
      pottsE5RedPathLength k source.val.edgeCount - 1) :
    radialE5RedPathEdgeRepresentative source k hk redSite step.succ =
      radialE5RedBlockRoot source k hk redSite step := by
  let output := radialSourceE5Input source k hk
  let root := radialE5RedBlockRoot source k hk redSite step
  let leaf := radialE5RedBlockLeaf source k hk redSite
    ⟨step.val + 1, hnext⟩
  have hdart : radialE5RedPathEdgeDart source k hk redSite
      step.succ = leaf := by
    unfold radialE5RedPathEdgeDart
    simp only [Fin.val_succ, dite_eq_left hnext]
    apply Fin.ext
    rfl
  have hpair : output.val.pairing leaf = root := by
    have h := congrArg output.val.pairing
      (radialE5RedBlockRoot_pairing_nextLeaf source k hk
        redSite step hnext)
    rw [output.property.1.2.1] at h
    exact h.symm
  have hlt : root < leaf := by
    apply Fin.lt_def.mpr
    change (radialE5RedBlockRoot source k hk redSite step).val <
      (radialE5RedBlockLeaf source k hk redSite
        ⟨step.val + 1, hnext⟩).val
    rw [radialE5RedBlockRoot_val, radialE5RedBlockLeaf_val]
    change (radialSourceJoinedMap source.val source.property.1 k hk).dartCount +
        2 * (redSite.val *
          (pottsE5RedPathLength k source.val.edgeCount - 1) + step.val) <
      (radialSourceJoinedMap source.val source.property.1 k hk).dartCount +
        2 * (redSite.val *
          (pottsE5RedPathLength k source.val.edgeCount - 1) +
          (step.val + 1)) + 1
    omega
  unfold radialE5RedPathEdgeRepresentative
  dsimp only
  rw [hdart, hpair]
  exact min_eq_right hlt.le

theorem radialE5RedSiteAt_mem
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (redSite : Fin (source.val.edgeCount * (2 * k * (k + 1)))) :
    radialE5RedSiteAt source k hk redSite ∈
      radialSourceJoinedExplicitRedEdgeSites source.val
        source.property.1 k hk := by
  unfold radialE5RedSiteAt
  exact List.getElem_mem _

theorem radialE5RedSiteAt_injective
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k) :
    Function.Injective (radialE5RedSiteAt source k hk) := by
  intro first second heq
  have hlist := radialSourceJoinedExplicitRedEdgeSites_nodup
    source.val source.property.1 k hk
  have hindex := hlist.injective_get heq
  have hval := congrArg Fin.val hindex
  apply Fin.ext
  exact hval

theorem radialE5OldDart_ne_blockRoot
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (dart : Fin
      (radialSourceJoinedMap source.val source.property.1 k hk).dartCount)
    (redSite : Fin (source.val.edgeCount * (2 * k * (k + 1))))
    (step : Fin (pottsE5RedPathLength k source.val.edgeCount - 1)) :
    radialE5OldDart source k hk dart ≠
      radialE5RedBlockRoot source k hk redSite step := by
  intro heq
  have hval := congrArg Fin.val heq
  rw [radialE5OldDart_val,
    radialE5RedBlockRoot_val] at hval
  exact (Nat.not_lt_of_ge (by omega :
    (radialSourceJoinedMap source.val source.property.1 k hk).dartCount ≤
      dart.val)) dart.isLt

theorem radialE5RedBlockRoot_injective
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k) :
    Function.Injective (fun pair :
      Fin (source.val.edgeCount * (2 * k * (k + 1))) ×
        Fin (pottsE5RedPathLength k source.val.edgeCount - 1) =>
      radialE5RedBlockRoot source k hk pair.1 pair.2) := by
  intro first second heq
  have hblock : radialE5RedBlockIndex source k hk
      first.1 first.2 =
      radialE5RedBlockIndex source k hk second.1 second.2 := by
    apply Fin.ext
    have hval := congrArg Fin.val heq
    rw [radialE5RedBlockRoot_val,
      radialE5RedBlockRoot_val] at hval
    rw [radialE5RedBlockIndex_val,
      radialE5RedBlockIndex_val]
    omega
  apply finProdFinEquiv.injective
  exact Fin.cast_injective _ hblock

/-- Every named path edge representative is one of its two old endpoint
darts or an interior appended low dart. -/
theorem radialE5RedPathEdgeRepresentative_cases
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (redSite : Fin (source.val.edgeCount * (2 * k * (k + 1))))
    (position : Fin (pottsE5RedPathLength k source.val.edgeCount - 1 + 1)) :
    (position.val = 0 ∧
      radialE5RedPathEdgeRepresentative source k hk redSite position =
        radialE5OldDart source k hk
          ((radialSourceJoinedMap source.val source.property.1 k hk).pairing
            (radialE5RedSiteAt source k hk redSite))) ∨
    (position.val = pottsE5RedPathLength k source.val.edgeCount - 1 ∧
      radialE5RedPathEdgeRepresentative source k hk redSite position =
        radialE5OldDart source k hk
          (radialE5RedSiteAt source k hk redSite)) ∨
    (∃ step : Fin (pottsE5RedPathLength k source.val.edgeCount - 1),
      step.val + 1 = position.val ∧
      step.val + 1 < pottsE5RedPathLength k source.val.edgeCount - 1 ∧
      radialE5RedPathEdgeRepresentative source k hk redSite position =
        radialE5RedBlockRoot source k hk redSite step) := by
  let extra := pottsE5RedPathLength k source.val.edgeCount - 1
  by_cases hfirst : position.val = 0
  · left
    refine ⟨hfirst, ?_⟩
    have hp : position =
        ((⟨0, radialE5RedExtra_pos source k hk⟩ : Fin extra).castSucc) :=
      Fin.ext hfirst
    rw [hp]
    exact radialE5RedPathEdgeRepresentative_first source k hk redSite
  · by_cases hlast : position.val = extra
    · right; left
      refine ⟨hlast, ?_⟩
      have hp : position = Fin.last extra := Fin.ext hlast
      rw [hp]
      exact radialE5RedPathEdgeRepresentative_last source k hk redSite
    · right; right
      have hmiddle : position.val < extra := by
        have hlt := position.isLt
        omega
      let step : Fin extra := ⟨position.val - 1, by omega⟩
      have hnext : step.val + 1 < extra := by
        dsimp only [step]
        omega
      refine ⟨step, ?_, hnext, ?_⟩
      · dsimp only [step]
        omega
      · have hp : position = step.succ := by
          apply Fin.ext
          change position.val = position.val - 1 + 1
          omega
        rw [hp]
        exact radialE5RedPathEdgeRepresentative_interior
          source k hk redSite step hnext

private theorem radialE5RedOldSite_injective
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k) :
    Function.Injective (fun redSite : Fin
      (source.val.edgeCount * (2 * k * (k + 1))) =>
      radialE5OldDart source k hk
        (radialE5RedSiteAt source k hk redSite)) := by
  intro first second heq
  apply radialE5RedSiteAt_injective source k hk
  apply Fin.ext
  have hval := congrArg Fin.val heq
  simpa only [radialE5OldDart_val] using hval

private theorem radialE5RedOldMate_injective
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k) :
    Function.Injective (fun redSite : Fin
      (source.val.edgeCount * (2 * k * (k + 1))) =>
      radialE5OldDart source k hk
        ((radialSourceJoinedMap source.val source.property.1 k hk).pairing
          (radialE5RedSiteAt source k hk redSite))) := by
  intro first second heq
  apply radialE5RedSiteAt_injective source k hk
  have hval := congrArg Fin.val heq
  rw [radialE5OldDart_val, radialE5OldDart_val] at hval
  have hpaired :
      (radialSourceJoinedMap source.val source.property.1 k hk).pairing
          (radialE5RedSiteAt source k hk first) =
        (radialSourceJoinedMap source.val source.property.1 k hk).pairing
          (radialE5RedSiteAt source k hk second) := Fin.ext hval
  have h := congrArg
    (radialSourceJoinedMap source.val source.property.1 k hk).pairing
    hpaired
  have hwell :
      (radialSourceJoinedMap source.val source.property.1 k hk).WellFormed :=
    (radialSourceJoinedMap_isPlane_of_source
      source.val source.property k hk).1
  rw [hwell.2.1 (radialE5RedSiteAt source k hk first),
    hwell.2.1 (radialE5RedSiteAt source k hk second)] at h
  exact h

private theorem radialE5RedOldMate_ne_oldSite
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (first second : Fin
      (source.val.edgeCount * (2 * k * (k + 1)))) :
    radialE5OldDart source k hk
        ((radialSourceJoinedMap source.val source.property.1 k hk).pairing
          (radialE5RedSiteAt source k hk first)) ≠
      radialE5OldDart source k hk
        (radialE5RedSiteAt source k hk second) := by
  intro heq
  have hval := congrArg Fin.val heq
  rw [radialE5OldDart_val, radialE5OldDart_val] at hval
  have hpaired :
      (radialSourceJoinedMap source.val source.property.1 k hk).pairing
          (radialE5RedSiteAt source k hk first) =
        radialE5RedSiteAt source k hk second := Fin.ext hval
  exact (radialSourceJoinedExplicitRedEdgeSites_pairing_ne
    source.val source.property.1 k hk
    (radialE5RedSiteAt source k hk first)
    (radialE5RedSiteAt source k hk second)
    (radialE5RedSiteAt_mem source k hk first)
    (radialE5RedSiteAt_mem source k hk second)) hpaired

/-- The named red-path positions are distinct actual public edge
occurrences, across all red sites including loops and parallel edges. -/
theorem radialE5RedPathEdgeRepresentative_injective
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k) :
    Function.Injective (fun occurrence :
      Fin (source.val.edgeCount * (2 * k * (k + 1))) ×
        Fin (pottsE5RedPathLength k source.val.edgeCount - 1 + 1) =>
      radialE5RedPathEdgeRepresentative source k hk
        occurrence.1 occurrence.2) := by
  rintro ⟨firstSite, firstPosition⟩ ⟨secondSite, secondPosition⟩ heq
  have hfinish (hsite : firstSite = secondSite)
      (hposition : firstPosition.val = secondPosition.val) :
      (firstSite, firstPosition) = (secondSite, secondPosition) :=
    Prod.ext hsite (Fin.ext hposition)
  rcases radialE5RedPathEdgeRepresentative_cases
      source k hk firstSite firstPosition with
    ⟨hfirstZero, hfirstRep⟩ |
    ⟨hfirstLast, hfirstRep⟩ |
    ⟨firstStep, hfirstMiddle, _, hfirstRep⟩
  · rcases radialE5RedPathEdgeRepresentative_cases
        source k hk secondSite secondPosition with
      ⟨hsecondZero, hsecondRep⟩ |
      ⟨_, hsecondRep⟩ |
      ⟨secondStep, _, _, hsecondRep⟩
    · have hsite := radialE5RedOldMate_injective source k hk
        (hfirstRep.symm.trans (heq.trans hsecondRep))
      exact hfinish hsite (hfirstZero.trans hsecondZero.symm)
    · exact False.elim ((radialE5RedOldMate_ne_oldSite
        source k hk firstSite secondSite)
          (hfirstRep.symm.trans (heq.trans hsecondRep)))
    · exact False.elim ((radialE5OldDart_ne_blockRoot
        source k hk
        ((radialSourceJoinedMap source.val source.property.1 k hk).pairing
          (radialE5RedSiteAt source k hk firstSite))
        secondSite secondStep)
          (hfirstRep.symm.trans (heq.trans hsecondRep)))
  · rcases radialE5RedPathEdgeRepresentative_cases
        source k hk secondSite secondPosition with
      ⟨_, hsecondRep⟩ |
      ⟨hsecondLast, hsecondRep⟩ |
      ⟨secondStep, _, _, hsecondRep⟩
    · exact False.elim ((radialE5RedOldMate_ne_oldSite
        source k hk secondSite firstSite)
          (hsecondRep.symm.trans (heq.symm.trans hfirstRep)))
    · have hsite := radialE5RedOldSite_injective source k hk
        (hfirstRep.symm.trans (heq.trans hsecondRep))
      exact hfinish hsite (hfirstLast.trans hsecondLast.symm)
    · exact False.elim ((radialE5OldDart_ne_blockRoot
        source k hk (radialE5RedSiteAt source k hk firstSite)
        secondSite secondStep)
          (hfirstRep.symm.trans (heq.trans hsecondRep)))
  · rcases radialE5RedPathEdgeRepresentative_cases
        source k hk secondSite secondPosition with
      ⟨_, hsecondRep⟩ |
      ⟨_, hsecondRep⟩ |
      ⟨secondStep, hsecondMiddle, _, hsecondRep⟩
    · exact False.elim ((radialE5OldDart_ne_blockRoot
        source k hk
        ((radialSourceJoinedMap source.val source.property.1 k hk).pairing
          (radialE5RedSiteAt source k hk secondSite))
        firstSite firstStep)
          (hsecondRep.symm.trans (heq.symm.trans hfirstRep)))
    · exact False.elim ((radialE5OldDart_ne_blockRoot
        source k hk (radialE5RedSiteAt source k hk secondSite)
        firstSite firstStep)
          (hsecondRep.symm.trans (heq.symm.trans hfirstRep)))
    · have hblocks : (firstSite, firstStep) =
          (secondSite, secondStep) :=
        (radialE5RedBlockRoot_injective source k hk)
          (hfirstRep.symm.trans (heq.trans hsecondRep))
      have hsite : firstSite = secondSite := congrArg Prod.fst hblocks
      have hsteps : firstStep = secondStep := congrArg Prod.snd hblocks
      have hstepVal := congrArg Fin.val hsteps
      have hposition : firstPosition.val = secondPosition.val := by
        omega
      exact hfinish hsite hposition

/-- Distinct named red-path positions occupy distinct indices in the
official sorted edge-occurrence list. -/
theorem radialE5RedPathEdgeIndex_injective
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k) :
    Function.Injective (fun occurrence :
      Fin (source.val.edgeCount * (2 * k * (k + 1))) ×
        Fin (pottsE5RedPathLength k source.val.edgeCount - 1 + 1) =>
      radialE5RedPathEdgeIndex source k hk
        occurrence.1 occurrence.2) := by
  intro first second heq
  apply radialE5RedPathEdgeRepresentative_injective source k hk
  have hget := congrArg
    (fun index => (planarPottsSortedEdgeRepresentatives
      (radialSourceE5Input source k hk).val)[index]) heq
  simpa only [radialE5RedPathEdgeIndex_get] using hget

/-- The complete red-path image contains exactly one public edge
occurrence per red-site and path-position pair. -/
theorem radialE5RedPathEdgeIndices_card
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k) :
    ((Finset.univ : Finset
      (Fin (source.val.edgeCount * (2 * k * (k + 1))) ×
        Fin (pottsE5RedPathLength k source.val.edgeCount - 1 + 1))).image
      (fun occurrence => radialE5RedPathEdgeIndex source k hk
        occurrence.1 occurrence.2)).card =
      (source.val.edgeCount * (2 * k * (k + 1))) *
        (pottsE5RedPathLength k source.val.edgeCount - 1 + 1) := by
  rw [Finset.card_image_of_injective _
    (radialE5RedPathEdgeIndex_injective source k hk)]
  simp

end Undec.Core.Holant.Problem
