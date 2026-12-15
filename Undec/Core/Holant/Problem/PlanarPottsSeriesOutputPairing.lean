module

public import Undec.Core.Holant.Problem.PlanarPottsSeriesOutputRotation

/-!
# Pairing at the active end of a series-subdivided edge

The site retained by a same-dart subdivision is always paired to the
low dart of the newest appended block. These equations are the first
part of the final all-edge pairing table; statements for the other
path edges need the non-interference proof for later site groups.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source

namespace MarkedSeriesInput

/-- Numeric inclusion of a dart from the initial map through a
same-site iteration. -/
def iterateOldDart (state : MarkedSeriesInput) (k : ℕ)
    (dart : Fin state.input.val.dartCount) :
    Fin (iterate k state).input.val.dartCount :=
  ⟨dart.val, by rw [iterate_dartCount]; omega⟩

@[simp] theorem iterateOldDart_val (state : MarkedSeriesInput)
    (k : ℕ) (dart : Fin state.input.val.dartCount) :
    (iterateOldDart state k dart).val = dart.val := rfl

/-- The first high dart, retained through all later same-site
subdivisions. -/
def iterateFirstLeaf (state : MarkedSeriesInput) (k : ℕ) :
    Fin (iterate (k + 1) state).input.val.dartCount :=
  ⟨state.input.val.dartCount + 1, by
    rw [iterate_dartCount]
    omega⟩

@[simp] theorem iterateFirstLeaf_val (state : MarkedSeriesInput)
    (k : ℕ) :
    (iterateFirstLeaf state k).val =
      state.input.val.dartCount + 1 := rfl

/-- At a successor stage, the retained old site pairs to the new low
dart, even after an arbitrary number of earlier subdivisions of that
same edge. -/
theorem iterate_succ_pairing_site (state : MarkedSeriesInput)
    (k : ℕ) :
    (iterate (k + 1) state).input.val.pairing
      (iterate (k + 1) state).site =
    pendantRootDart (iterate k state).input.val := by
  exact seriesSubdividePairing_site
    (iterate k state).input.val
    (iterate k state).input.property.1
    (iterate k state).site

/-- The appended low dart is paired back to the retained old site. -/
theorem iterate_succ_pairing_root (state : MarkedSeriesInput)
    (k : ℕ) :
    (iterate (k + 1) state).input.val.pairing
      (pendantRootDart (iterate k state).input.val) =
    (iterate (k + 1) state).site := by
  exact seriesSubdividePairing_root
    (iterate k state).input.val
    (iterate k state).input.property.1
    (iterate k state).site

/-- The newest low dart has the expected original-offset label. -/
theorem iterate_succ_pairing_site_val (state : MarkedSeriesInput)
    (k : ℕ) :
    ((iterate (k + 1) state).input.val.pairing
      (iterate (k + 1) state).site).val =
    state.input.val.dartCount + 2 * k := by
  rw [iterate_succ_pairing_site]
  simp [pendantRootDart, iterate_dartCount]

/-- The paired high dart at each new block points to the partner of
the site immediately before that subdivision. This is the recurrence
that produces the reverse-ordered interior chain. -/
theorem iterate_succ_pairing_leaf (state : MarkedSeriesInput)
    (k : ℕ) :
    (iterate (k + 1) state).input.val.pairing
      (pendantLeafDart (iterate k state).input.val) =
    pendantOldDart (iterate k state).input.val
      ((iterate k state).input.val.pairing
        (iterate k state).site) := by
  exact seriesSubdividePairing_leaf
    (iterate k state).input.val (iterate k state).site

/-- The initial partner of the retained site stays attached to the
first high dart, regardless of how often the site is subdivided. -/
theorem iterate_pairing_original_partner (state : MarkedSeriesInput)
    (k : ℕ) :
    (iterate (k + 1) state).input.val.pairing
      (iterateOldDart state (k + 1)
        (state.input.val.pairing state.site)) =
    iterateFirstLeaf state k := by
  induction k with
  | zero =>
    have h := seriesSubdividePairing_partner
      state.input.val state.site
    have hpartner :
        iterateOldDart state 1
          (state.input.val.pairing state.site) =
        pendantOldDart state.input.val
          (state.input.val.pairing state.site) := by
      apply Fin.ext
      rfl
    have hleaf : iterateFirstLeaf state 0 =
        pendantLeafDart state.input.val := by
      apply Fin.ext
      rfl
    simpa only [iterate_succ, iterate_zero, hpartner, hleaf,
      MarkedSeriesInput.step, seriesSubdividePlanarPottsInput,
      seriesSubdivideMapCode] using h
  | succ k ih =>
    let current := iterate (k + 1) state
    let oldPartner := iterateOldDart state (k + 1)
      (state.input.val.pairing state.site)
    have hsite : oldPartner ≠ current.site := by
      intro heq
      have hval := congrArg Fin.val heq
      simp only [oldPartner, iterateOldDart_val,
        current, iterate_site_val] at hval
      exact state.input.property.1.2.2 state.site (Fin.ext hval)
    have hnotPartner :
        oldPartner ≠ current.input.val.pairing current.site := by
      intro heq
      have hpair := congrArg current.input.val.pairing heq
      rw [current.input.property.1.2.1 current.site] at hpair
      have hfirst :
          current.input.val.pairing oldPartner =
            iterateFirstLeaf state k := ih
      rw [hfirst] at hpair
      have hval := congrArg Fin.val hpair
      simp only [iterateFirstLeaf_val, current,
        iterate_site_val] at hval
      have hbound := state.site.isLt
      omega
    have hstep := seriesSubdividePairing_old_other
      current.input.val current.input.property.1 current.site
      oldPartner hsite hnotPartner
    have hpartner :
        iterateOldDart state (k + 2)
          (state.input.val.pairing state.site) =
        pendantOldDart current.input.val oldPartner := by
      apply Fin.ext
      rfl
    have hleaf : iterateFirstLeaf state (k + 1) =
        pendantOldDart current.input.val
          (iterateFirstLeaf state k) := by
      apply Fin.ext
      rfl
    rw [ih] at hstep
    simpa only [iterate_succ, hpartner, hleaf, current,
      MarkedSeriesInput.step, seriesSubdividePlanarPottsInput,
      seriesSubdivideMapCode] using hstep

/-- The newest subdivision joins the previous low dart to its new
high dart. This is the local recurrence for every interior path edge
in the final table. -/
theorem iterate_pairing_new_interior (state : MarkedSeriesInput)
    (k : ℕ) :
    (iterate (k + 2) state).input.val.pairing
      (pendantOldDart (iterate (k + 1) state).input.val
        (pendantRootDart (iterate k state).input.val)) =
    pendantLeafDart (iterate (k + 1) state).input.val := by
  have hprev := iterate_succ_pairing_site state k
  have hleaf := iterate_succ_pairing_leaf state (k + 1)
  rw [hprev] at hleaf
  have hinv := (iterate (k + 2) state).input.property.1.2.1
    (pendantLeafDart (iterate (k + 1) state).input.val)
  rw [hleaf] at hinv
  exact hinv

/-- A dart outside the active edge retains its partner through every
later subdivision at the same marked site. The two avoidance
hypotheses refer only to the starting map; after the first step the
marked site's partner is a newly appended dart. -/
theorem iterate_pairing_other (state : MarkedSeriesInput)
    (k : ℕ) (dart : Fin state.input.val.dartCount)
    (hsite : dart ≠ state.site)
    (hpartner : dart ≠ state.input.val.pairing state.site) :
    (iterate k state).input.val.pairing
      (iterateOldDart state k dart) =
    iterateOldDart state k (state.input.val.pairing dart) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let current := iterate k state
    let oldDart := iterateOldDart state k dart
    have hsiteCurrent : oldDart ≠ current.site := by
      intro heq
      have hval := congrArg Fin.val heq
      simp only [oldDart, iterateOldDart_val,
        current, iterate_site_val] at hval
      exact hsite (Fin.ext hval)
    have hpartnerCurrent :
        oldDart ≠ current.input.val.pairing current.site := by
      cases k with
      | zero =>
        exact hpartner
      | succ j =>
        intro heq
        have hval := congrArg Fin.val heq
        rw [iterate_succ_pairing_site_val state j] at hval
        simp only [oldDart, iterateOldDart_val] at hval
        have hbound := dart.isLt
        omega
    have hstep := seriesSubdividePairing_old_other
      current.input.val current.input.property.1 current.site
      oldDart hsiteCurrent hpartnerCurrent
    rw [ih] at hstep
    have hlift (point : Fin state.input.val.dartCount) :
        iterateOldDart state (k + 1) point =
        pendantOldDart current.input.val
          (iterateOldDart state k point) := by
      apply Fin.ext
      rfl
    simpa only [iterate_succ, current,
      MarkedSeriesInput.step, seriesSubdividePlanarPottsInput,
      seriesSubdivideMapCode, hlift] using hstep

/-- Iterating first `first` and then `last` subdivisions is the same
same-site writer run as iterating their sum. -/
theorem iterate_add (state : MarkedSeriesInput)
    (first last : ℕ) :
    iterate (first + last) state =
      iterate last (iterate first state) := by
  induction last with
  | zero => simp
  | succ last ih =>
    rw [Nat.add_succ, iterate_succ, ih, iterate_succ]

/-- The low dart of block `index` in a same-site series run. -/
def iterateBlockRoot (state : MarkedSeriesInput)
    (k : ℕ) (index : Fin k) :
    Fin (iterate k state).input.val.dartCount :=
  ⟨state.input.val.dartCount + 2 * index.val, by
    rw [iterate_dartCount]
    have := index.isLt
    omega⟩

/-- The high dart of block `index` in a same-site series run. -/
def iterateBlockLeaf (state : MarkedSeriesInput)
    (k : ℕ) (index : Fin k) :
    Fin (iterate k state).input.val.dartCount :=
  ⟨state.input.val.dartCount + 2 * index.val + 1, by
    rw [iterate_dartCount]
    have := index.isLt
    omega⟩

@[simp] theorem iterateBlockRoot_val (state : MarkedSeriesInput)
    (k : ℕ) (index : Fin k) :
    (iterateBlockRoot state k index).val =
      state.input.val.dartCount + 2 * index.val := rfl

@[simp] theorem iterateBlockLeaf_val (state : MarkedSeriesInput)
    (k : ℕ) (index : Fin k) :
    (iterateBlockLeaf state k index).val =
      state.input.val.dartCount + 2 * index.val + 1 := rfl

private theorem pairing_transport {left right : MarkedSeriesInput}
    (h : left = right)
    (first second : Fin left.input.val.dartCount)
    (hpair : left.input.val.pairing first = second) :
    right.input.val.pairing (h ▸ first) = h ▸ second := by
  cases h
  exact hpair

private theorem dart_val_transport {left right : MarkedSeriesInput}
    (h : left = right)
    (dart : Fin left.input.val.dartCount) :
    (h ▸ dart).val = dart.val := by
  cases h
  rfl

/-- The full same-dart pairing table on interior edges: block `t`'s
low dart pairs to block `t+1`'s high dart. The proof creates this edge
at subdivision `t+2` and uses the avoidance lemma to preserve it
through every later subdivision. -/
theorem iterate_pairing_interior (state : MarkedSeriesInput)
    (k : ℕ) (index : Fin k) (hnext : index.val + 1 < k) :
    (iterate k state).input.val.pairing
      (iterateBlockRoot state k index) =
    iterateBlockLeaf state k ⟨index.val + 1, hnext⟩ := by
  let t := index.val
  let rest := k - (t + 2)
  have hdecomp : t + 2 + rest = k := by
    dsimp [t, rest]
    omega
  let stage := iterate (t + 2) state
  let rootAtStage : Fin stage.input.val.dartCount :=
    iterateBlockRoot state (t + 2) ⟨t, by omega⟩
  let leafAtStage : Fin stage.input.val.dartCount :=
    iterateBlockLeaf state (t + 2) ⟨t + 1, by omega⟩
  have hroot : rootAtStage =
      pendantOldDart (iterate (t + 1) state).input.val
        (pendantRootDart (iterate t state).input.val) := by
    apply Fin.ext
    simp [rootAtStage, iterateBlockRoot, pendantOldDart,
      pendantRootDart, iterate_dartCount]
  have hleaf : leafAtStage =
      pendantLeafDart (iterate (t + 1) state).input.val := by
    apply Fin.ext
    simp [leafAtStage, iterateBlockLeaf, pendantLeafDart,
      iterate_dartCount]
    omega
  have hbase : stage.input.val.pairing rootAtStage = leafAtStage := by
    rw [hroot, hleaf]
    exact iterate_pairing_new_interior state t
  have hsite : rootAtStage ≠ stage.site := by
    intro heq
    have hval := congrArg Fin.val heq
    simp only [rootAtStage, iterateBlockRoot_val,
      stage, iterate_site_val] at hval
    have hbound := state.site.isLt
    omega
  have hpartner :
      rootAtStage ≠ stage.input.val.pairing stage.site := by
    intro heq
    have hval := congrArg Fin.val heq
    have hsitePartner :
        (stage.input.val.pairing stage.site).val =
        state.input.val.dartCount + 2 * (t + 1) := by
      simpa only [stage, show t + 2 = t + 1 + 1 by omega] using
        iterate_succ_pairing_site_val state (t + 1)
    rw [hsitePartner] at hval
    simp only [rootAtStage, iterateBlockRoot_val,
      stage] at hval
    omega
  have hsave := iterate_pairing_other stage rest rootAtStage
    hsite hpartner
  rw [hbase] at hsave
  have hiter : iterate rest stage = iterate k state := by
    calc
      iterate rest stage = iterate (t + 2 + rest) state := by
        exact (iterate_add state (t + 2) rest).symm
      _ = iterate k state := by rw [hdecomp]
  have hsave' :
      (iterate k state).input.val.pairing
        (hiter ▸ iterateOldDart stage rest rootAtStage) =
      (hiter ▸ iterateOldDart stage rest leafAtStage) := by
    exact pairing_transport hiter _ _ hsave
  have hvalTransport
      (dart : Fin (iterate rest stage).input.val.dartCount) :
      (hiter ▸ dart).val = dart.val := by
    exact dart_val_transport hiter dart
  have hrootFinal :
      (hiter ▸ iterateOldDart stage rest rootAtStage) =
        iterateBlockRoot state k index := by
    apply Fin.ext
    rw [hvalTransport]
    simp only [iterateOldDart_val, rootAtStage,
      iterateBlockRoot_val, t]
  have hleafFinal :
      (hiter ▸ iterateOldDart stage rest leafAtStage) =
        iterateBlockLeaf state k ⟨index.val + 1, hnext⟩ := by
    apply Fin.ext
    rw [hvalTransport]
    simp only [iterateOldDart_val, leafAtStage,
      iterateBlockLeaf_val, t]
  simpa only [hrootFinal, hleafFinal] using hsave'

end MarkedSeriesInput

end Undec.Core.Holant.Problem
