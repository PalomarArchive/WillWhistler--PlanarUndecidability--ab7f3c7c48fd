module

public import Undec.Core.Holant.Problem.PlanarPottsSeriesSortedGroupStages

/-!
# Candidate edge representatives in the all-edge series output

Each original sorted edge occurrence contributes `k+1` output path
edges. For `k>0`, their smaller-dart representatives are the original
site, the original opposite dart, and the low darts of the interior
blocks in reverse append order. The `k=0` case uses the original site.
The exact numeric formula here is the bridge to the public Potts subset
index set.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source

def seriesSortedProcessed
    (input : PlanarPottsInput)
    (edge : Fin (planarPottsSortedEdgeRepresentatives input.val).length) :
    List (Fin input.val.dartCount) :=
  (planarPottsSortedEdgeRepresentatives input.val).take edge.val

def seriesSortedLater
    (input : PlanarPottsInput)
    (edge : Fin (planarPottsSortedEdgeRepresentatives input.val).length) :
    List (Fin input.val.dartCount) :=
  (planarPottsSortedEdgeRepresentatives input.val).drop (edge.val + 1)

theorem seriesSorted_decomposition
    (input : PlanarPottsInput)
    (edge : Fin (planarPottsSortedEdgeRepresentatives input.val).length) :
    planarPottsSortedEdgeRepresentatives input.val =
      seriesSortedProcessed input edge ++
        (planarPottsSortedEdgeRepresentatives input.val).get edge ::
          seriesSortedLater input edge := by
  unfold seriesSortedProcessed seriesSortedLater
  calc
    planarPottsSortedEdgeRepresentatives input.val =
        (planarPottsSortedEdgeRepresentatives input.val).take edge.val ++
          (planarPottsSortedEdgeRepresentatives input.val).drop edge.val :=
      (List.take_append_drop _ _).symm
    _ = (planarPottsSortedEdgeRepresentatives input.val).take edge.val ++
          (planarPottsSortedEdgeRepresentatives input.val).get edge ::
            (planarPottsSortedEdgeRepresentatives input.val).drop
              (edge.val + 1) := by
        exact
          congrArg (fun suffix =>
            (planarPottsSortedEdgeRepresentatives input.val).take edge.val ++
              suffix)
            (List.cons_get_drop_succ (l :=
              planarPottsSortedEdgeRepresentatives input.val)
              (n := edge)).symm

theorem seriesSortedProcessed_length
    (input : PlanarPottsInput)
    (edge : Fin (planarPottsSortedEdgeRepresentatives input.val).length) :
    (seriesSortedProcessed input edge).length = edge.val := by
  simp [seriesSortedProcessed, List.length_take]

/-- The smaller-dart candidate for a path edge. The first and last
positions use the two original darts. Interior positions use the low
dart in the corresponding appended block. -/
def seriesOutputRepresentative
    (input : PlanarPottsInput) (k : ℕ)
    (edge : Fin (planarPottsSortedEdgeRepresentatives input.val).length)
    (position : Fin (k + 1)) :
    Fin (seriesSubdivideAllPlanarPottsInput input k).val.dartCount :=
  if hfirst : position.val = 0 then
    (seriesSubdivideAllState input k).oldDart
      ((planarPottsSortedEdgeRepresentatives input.val).get edge)
  else if hlast : position.val = k then
    (seriesSubdivideAllState input k).oldDart
      (input.val.pairing
        ((planarPottsSortedEdgeRepresentatives input.val).get edge))
  else
    seriesSortedGroup_outputRoot input k
      (seriesSortedProcessed input edge)
      (seriesSortedLater input edge)
      ((planarPottsSortedEdgeRepresentatives input.val).get edge)
      (seriesSorted_decomposition input edge)
      ⟨k - position.val - 1, by omega⟩

/-- Exact public numeric label of each candidate representative. -/
theorem seriesOutputRepresentative_val
    (input : PlanarPottsInput) (k : ℕ)
    (edge : Fin (planarPottsSortedEdgeRepresentatives input.val).length)
    (position : Fin (k + 1)) :
    (seriesOutputRepresentative input k edge position).val =
      if position.val = 0 then
        ((planarPottsSortedEdgeRepresentatives input.val).get edge).val
      else if position.val = k then
        (input.val.pairing
          ((planarPottsSortedEdgeRepresentatives input.val).get edge)).val
      else
        input.val.dartCount +
          2 * (edge.val * k + (k - position.val - 1)) := by
  by_cases hfirst : position.val = 0
  · simp [seriesOutputRepresentative, hfirst,
      seriesSubdivideAll_oldDart_val]
  · by_cases hlast : position.val = k
    · have hk : k ≠ 0 := by omega
      simp [seriesOutputRepresentative, hlast, hk,
        seriesSubdivideAll_oldDart_val]
    · simp [seriesOutputRepresentative, hfirst, hlast,
        seriesSortedGroup_outputRoot_val,
        seriesSortedProcessed_length]

/-- Every candidate in a nonempty series stretch is the numerically
smaller dart of one output paired edge. -/
theorem seriesOutputRepresentative_mem_succ
    (input : PlanarPottsInput) (k : ℕ)
    (edge : Fin (planarPottsSortedEdgeRepresentatives input.val).length)
    (position : Fin (k + 2)) :
    seriesOutputRepresentative input (k + 1) edge position ∈
      planarPottsEdgeRepresentatives
        (seriesSubdivideAllPlanarPottsInput input (k + 1)).val := by
  let site := (planarPottsSortedEdgeRepresentatives input.val).get edge
  let processed := seriesSortedProcessed input edge
  let later := seriesSortedLater input edge
  have hsplit : planarPottsSortedEdgeRepresentatives input.val =
      processed ++ site :: later :=
    seriesSorted_decomposition input edge
  have hcount := seriesSortedGroup_before_dartCount
    input (k + 1) processed
  have hlen := seriesSortedProcessed_length input edge
  let candidate := seriesOutputRepresentative input (k + 1)
    edge position
  simp only [planarPottsEdgeRepresentatives,
    Finset.mem_filter, Finset.mem_univ, true_and]
  change candidate.val <
    ((seriesSubdivideAllPlanarPottsInput input (k + 1)).val.pairing
      candidate).val
  by_cases hfirst : position.val = 0
  · have hcandidate : candidate =
        (seriesSubdivideAllState input (k + 1)).oldDart site := by
      apply Fin.ext
      simpa [candidate, site, seriesOutputRepresentative_val,
        hfirst] using
        (seriesSubdivideAll_oldDart_val input (k + 1) site).symm
    have hpair := seriesSortedGroup_final_pairing_site_val
      input k processed later site hsplit
    rw [hcandidate]
    rw [seriesSubdivideAll_oldDart_val]
    dsimp only at hpair
    rw [hcount] at hpair
    rw [hpair]
    have hbound := site.isLt
    omega
  · by_cases hlast : position.val = k + 1
    · have hcandidate : candidate =
          (seriesSubdivideAllState input (k + 1)).oldDart
            (input.val.pairing site) := by
        apply Fin.ext
        simpa [candidate, site, seriesOutputRepresentative_val,
          hfirst, hlast] using
          (seriesSubdivideAll_oldDart_val input (k + 1)
            (input.val.pairing site)).symm
      have hpair :=
        seriesSortedGroup_final_pairing_original_partner_val
          input k processed later site hsplit
      rw [hcandidate]
      rw [seriesSubdivideAll_oldDart_val]
      dsimp only at hpair
      rw [hcount] at hpair
      rw [hpair]
      have hbound := (input.val.pairing site).isLt
      omega
    · let block : Fin (k + 1) :=
        ⟨k + 1 - position.val - 1, by omega⟩
      have hnext : block.val + 1 < k + 1 := by
        dsimp [block]
        omega
      have hcandidate : candidate =
          seriesSortedGroup_outputRoot input (k + 1)
            processed later site hsplit block := by
        apply Fin.ext
        rw [seriesOutputRepresentative_val,
          seriesSortedGroup_outputRoot_val,
          seriesSortedProcessed_length]
        simp only [ite_eq_right hfirst, ite_eq_right hlast]
        rfl
      have hpair := seriesSortedGroup_final_pairing_interior_val
        input k processed later site hsplit block hnext
      have hroot := seriesSortedGroup_outputRoot_val
        input (k + 1) processed later site hsplit block
      rw [hcandidate, hroot]
      dsimp only at hpair
      rw [hcount] at hpair
      rw [hpair]
      omega

/-- The zero-stretch writer is the identity, so the sole path edge is
represented by its original smaller dart. -/
theorem seriesOutputRepresentative_mem_zero
    (input : PlanarPottsInput)
    (edge : Fin (planarPottsSortedEdgeRepresentatives input.val).length)
    (position : Fin 1) :
    seriesOutputRepresentative input 0 edge position ∈
      planarPottsEdgeRepresentatives
        (seriesSubdivideAllPlanarPottsInput input 0).val := by
  have hmem :
      (planarPottsSortedEdgeRepresentatives input.val).get edge ∈
        planarPottsEdgeRepresentatives input.val :=
    (Finset.mem_sort (· ≤ ·)).mp (List.get_mem _ _)
  have hsites : seriesSubdivisionSites input 0 = [] := by
    unfold seriesSubdivisionSites
    exact List.flatMap_eq_nil_iff.mpr (by intros; rfl)
  have hstate : seriesSubdivideAllState input 0 =
      OriginalSeriesState.initial input := by
    simp [seriesSubdivideAllState, hsites]
  have hrep : seriesOutputRepresentative input 0 edge position =
      (seriesSubdivideAllState input 0).oldDart
        ((planarPottsSortedEdgeRepresentatives input.val).get edge) := by
    apply Fin.ext
    rw [seriesOutputRepresentative_val]
    simp [seriesSubdivideAll_oldDart_val]
  rw [hrep]
  change (seriesSubdivideAllState input 0).oldDart
      ((planarPottsSortedEdgeRepresentatives input.val).get edge) ∈
    planarPottsEdgeRepresentatives
      (seriesSubdivideAllState input 0).input.val
  rw [hstate]
  exact hmem

theorem seriesOutputRepresentative_mem
    (input : PlanarPottsInput) (k : ℕ)
    (edge : Fin (planarPottsSortedEdgeRepresentatives input.val).length)
    (position : Fin (k + 1)) :
    seriesOutputRepresentative input k edge position ∈
      planarPottsEdgeRepresentatives
        (seriesSubdivideAllPlanarPottsInput input k).val := by
  cases k with
  | zero => exact seriesOutputRepresentative_mem_zero input edge position
  | succ k => exact seriesOutputRepresentative_mem_succ input k edge position

/-- Different original edge/path-position pairs yield different
output representative darts. -/
theorem seriesOutputRepresentative_injective
    (input : PlanarPottsInput) (k : ℕ) :
    Function.Injective
      (fun pair :
        Fin (planarPottsSortedEdgeRepresentatives input.val).length ×
          Fin (k + 1) =>
        seriesOutputRepresentative input k pair.1 pair.2) := by
  intro first second heq
  have hget : Function.Injective
      (fun edge : Fin (planarPottsSortedEdgeRepresentatives input.val).length =>
        (planarPottsSortedEdgeRepresentatives input.val).get edge) :=
    (planarPottsSortedRepresentatives_nodup input).injective_get
  have hmem (edge : Fin
      (planarPottsSortedEdgeRepresentatives input.val).length) :
      (planarPottsSortedEdgeRepresentatives input.val).get edge ∈
        planarPottsEdgeRepresentatives input.val :=
    (Finset.mem_sort (· ≤ ·)).mp (List.get_mem _ _)
  have hv := congrArg Fin.val heq
  cases k with
  | zero =>
    have hfirst : first.2.val = 0 := by omega
    have hsecond : second.2.val = 0 := by omega
    rw [seriesOutputRepresentative_val,
      seriesOutputRepresentative_val] at hv
    simp only [ite_eq_left hfirst, ite_eq_left hsecond] at hv
    have hedge : first.1 = second.1 :=
      hget (Fin.ext hv)
    apply Prod.ext
    · exact hedge
    · exact Fin.ext (by omega)
  | succ k =>
    let total := k + 1
    have hboundFirst :=
      ((planarPottsSortedEdgeRepresentatives input.val).get first.1).isLt
    have hboundSecond :=
      ((planarPottsSortedEdgeRepresentatives input.val).get second.1).isLt
    have hpairBoundFirst :=
      (input.val.pairing
        ((planarPottsSortedEdgeRepresentatives input.val).get first.1)).isLt
    have hpairBoundSecond :=
      (input.val.pairing
        ((planarPottsSortedEdgeRepresentatives input.val).get second.1)).isLt
    rw [seriesOutputRepresentative_val,
      seriesOutputRepresentative_val] at hv
    by_cases hfirstZero : first.2.val = 0
    · by_cases hsecondZero : second.2.val = 0
      · simp only [ite_eq_left hfirstZero,
          ite_eq_left hsecondZero] at hv
        have hedge : first.1 = second.1 :=
          hget (Fin.ext hv)
        apply Prod.ext
        · exact hedge
        · exact Fin.ext (by omega)
      · by_cases hsecondLast : second.2.val = k + 1
        · simp only [ite_eq_left hfirstZero,
            ite_eq_right hsecondZero, ite_eq_left hsecondLast] at hv
          have hne := planarPottsRepresentative_ne_partner input
            ((planarPottsSortedEdgeRepresentatives input.val).get first.1)
            ((planarPottsSortedEdgeRepresentatives input.val).get second.1)
            (hmem first.1) (hmem second.1)
          exact False.elim (hne (Fin.ext hv))
        · simp only [ite_eq_left hfirstZero,
            ite_eq_right hsecondZero, ite_eq_right hsecondLast] at hv
          omega
    · by_cases hfirstLast : first.2.val = k + 1
      · by_cases hsecondZero : second.2.val = 0
        · simp only [ite_eq_right hfirstZero, ite_eq_left hfirstLast,
            ite_eq_left hsecondZero] at hv
          have hne := planarPottsRepresentative_ne_partner input
            ((planarPottsSortedEdgeRepresentatives input.val).get second.1)
            ((planarPottsSortedEdgeRepresentatives input.val).get first.1)
            (hmem second.1) (hmem first.1)
          exact False.elim (hne (Fin.ext hv.symm))
        · by_cases hsecondLast : second.2.val = k + 1
          · simp only [ite_eq_right hfirstZero, ite_eq_left hfirstLast,
              ite_eq_right hsecondZero, ite_eq_left hsecondLast] at hv
            have hpair : input.val.pairing
                ((planarPottsSortedEdgeRepresentatives input.val).get first.1) =
              input.val.pairing
                ((planarPottsSortedEdgeRepresentatives input.val).get second.1) :=
              Fin.ext hv
            have hsites := congrArg input.val.pairing hpair
            rw [input.property.1.2.1,
              input.property.1.2.1] at hsites
            have hedge := hget hsites
            apply Prod.ext
            · exact hedge
            · exact Fin.ext (by omega)
          · simp only [ite_eq_right hfirstZero, ite_eq_left hfirstLast,
              ite_eq_right hsecondZero, ite_eq_right hsecondLast] at hv
            omega
      · by_cases hsecondZero : second.2.val = 0
        · simp only [ite_eq_right hfirstZero, ite_eq_right hfirstLast,
            ite_eq_left hsecondZero] at hv
          omega
        · by_cases hsecondLast : second.2.val = k + 1
          · simp only [ite_eq_right hfirstZero, ite_eq_right hfirstLast,
              ite_eq_right hsecondZero, ite_eq_left hsecondLast] at hv
            omega
          · simp only [ite_eq_right hfirstZero, ite_eq_right hfirstLast,
              ite_eq_right hsecondZero, ite_eq_right hsecondLast] at hv
            let digitFirst : Fin total :=
              ⟨total - first.2.val - 1, by omega⟩
            let digitSecond : Fin total :=
              ⟨total - second.2.val - 1, by omega⟩
            have hdigit : first.1.val * total + digitFirst.val =
                second.1.val * total + digitSecond.val := by
              dsimp [digitFirst, digitSecond, total]
              omega
            have hencoded : finProdFinEquiv
                (first.1, digitFirst) =
                finProdFinEquiv (second.1, digitSecond) := by
              apply Fin.ext
              change digitFirst.val + total * first.1.val =
                digitSecond.val + total * second.1.val
              simpa only [Nat.mul_comm total first.1.val,
                Nat.mul_comm total second.1.val, Nat.add_comm] using hdigit
            have hpair := finProdFinEquiv.injective hencoded
            have hedge : first.1 = second.1 :=
              congrArg (fun p : Fin _ × Fin total => p.1) hpair
            have hposition : first.2 = second.2 := by
              apply Fin.ext
              have hvalDigit := congrArg Fin.val
                (congrArg (fun p : Fin _ × Fin total => p.2) hpair)
              dsimp [digitFirst, digitSecond, total] at hvalDigit
              omega
            exact Prod.ext hedge hposition

/-- The candidate path edge as an element of the public output edge set. -/
def seriesOutputRepresentativeSubtype
    (input : PlanarPottsInput) (k : ℕ) :
    Fin (planarPottsSortedEdgeRepresentatives input.val).length ×
        Fin (k + 1) →
      {dart : Fin (seriesSubdivideAllPlanarPottsInput input k).val.dartCount //
        dart ∈ planarPottsEdgeRepresentatives
          (seriesSubdivideAllPlanarPottsInput input k).val} :=
  fun pair => ⟨seriesOutputRepresentative input k pair.1 pair.2,
    seriesOutputRepresentative_mem input k pair.1 pair.2⟩

/-- Every public output edge occurs exactly once as a path position
of one original sorted edge. -/
theorem seriesOutputRepresentativeSubtype_bijective
    (input : PlanarPottsInput) (k : ℕ) :
    Function.Bijective (seriesOutputRepresentativeSubtype input k) := by
  classical
  apply (Fintype.bijective_iff_injective_and_card _).2
  constructor
  · intro first second heq
    exact seriesOutputRepresentative_injective input k
      (congrArg Subtype.val heq)
  · have hinput :
        (planarPottsSortedEdgeRepresentatives input.val).length =
          input.val.edgeCount := by
      rw [planarPottsSortedEdgeRepresentatives_length,
        planarPottsEdgeRepresentatives_card_eq_edgeCount
          input.val input.property.1]
    have houtput := planarPottsEdgeRepresentatives_card_eq_edgeCount
      (seriesSubdivideAllPlanarPottsInput input k).val
      (seriesSubdivideAllPlanarPottsInput input k).property.1
    rw [seriesSubdivideAll_edgeCount_mul] at houtput
    simpa [Fintype.card_prod, Fintype.card_subtype, hinput,
      Nat.mul_comm] using houtput.symm

/-- The exact public output edge correspondence, with no restriction
on loops, parallel edges, or the stretch parameter. -/
noncomputable def seriesOutputRepresentativeEquiv
    (input : PlanarPottsInput) (k : ℕ) :
    (Fin (planarPottsSortedEdgeRepresentatives input.val).length ×
        Fin (k + 1)) ≃
      {dart : Fin (seriesSubdivideAllPlanarPottsInput input k).val.dartCount //
        dart ∈ planarPottsEdgeRepresentatives
          (seriesSubdivideAllPlanarPottsInput input k).val} :=
  Equiv.ofBijective (seriesOutputRepresentativeSubtype input k)
    (seriesOutputRepresentativeSubtype_bijective input k)

end Undec.Core.Holant.Problem
