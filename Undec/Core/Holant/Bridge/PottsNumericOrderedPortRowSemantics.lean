module

public import Undec.Core.Holant.Bridge.PottsNumericOrderedPortRowProgram
public import Undec.Core.Holant.Algorithm.Pfaffian.NumericOrbitScanBridge
public import Undec.Core.Holant.Source.OrbitCountBridge
public import Undec.Core.Holant.Source.MapOrbitPortList

/-!
# Orbit coverage of the physical ordered-port row

On a certified permutation table, the source-capped scan prints the
actual successive permutation powers. Deduplication preserves exactly
the seed's rotation orbit, and the physical program emits no duplicate
dart. A later theorem still has to identify its *order* with the
canonical cyclic port list used by `MapOrderedShapePresentation`.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Source
open Undec.Core.Holant.Algorithm.Pfaffian
open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Complexity.TM2ThreadedListFold

private abbrev N := natBitEncoding

private theorem numericOrbitAux_current
    {count : ℕ} (step : Fin count → Fin count)
    (fuel : ℕ) (dart : Fin count) (minimum : ℕ) :
    (numericOrbitAux step fuel dart minimum).1 =
      (step^[fuel]) dart := by
  induction fuel generalizing dart minimum with
  | zero => rfl
  | succ fuel ih =>
      simpa only [numericOrbitAux,
        Function.iterate_succ_apply] using
          ih (step dart) (min minimum (step dart).val)

/-- For an actual permutation table, a source-capped scan at any
physically indexed position computes that exact power. -/
theorem numericOrbitPowerCapped_permutation
    {count : ℕ} (permutation : Equiv.Perm (Fin count))
    (seed : Fin count) (index : Fin count) :
    numericOrbitPowerCapped.run
        (numericSuccessorTable permutation,
          (seed.val, index.val)) =
      ((permutation ^ index.val) seed).val := by
  rw [numericOrbitPowerCapped_run,
    numericSuccessorTable_length]
  have hindex : min index.val count = index.val :=
    Nat.min_eq_left index.isLt.le
  rw [hindex, numericOrbitScan_eq_aux]
  simp only [numericOrbitAux_current,
    Equiv.Perm.iterate_eq_pow]

/-- Every member of a finite permutation orbit is reached within
strictly fewer steps than the carrier size. -/
private theorem exists_pow_lt_count_of_sameCycle
    {count : ℕ} (permutation : Equiv.Perm (Fin count))
    (seed target : Fin count)
    (hsame : permutation.SameCycle seed target) :
    ∃ index : Fin count,
      (permutation ^ index.val) seed = target := by
  obtain ⟨period, hpositive, hbound, hperiod⟩ :=
    Undec.Core.Holant.Source.Permutation.exists_period permutation seed
  obtain ⟨power, _, hpower⟩ :=
    Undec.Core.Holant.Source.Permutation.sameCycle_exists_pow_le
      permutation seed target hsame
  have hlt : power % period < count :=
    (Nat.mod_lt _ (by omega)).trans_le hbound
  exact ⟨⟨power % period, hlt⟩,
    (Undec.Core.Holant.Source.Permutation.pow_reduce
      permutation hperiod power).symm.trans hpower⟩

/-- The physical row contains exactly the seed's orbit values. It is
already nodup; cyclic ordering is the remaining presentation proof. -/
theorem numericOrderedPortRow_mem_iff_sameCycle
    {count : ℕ} (permutation : Equiv.Perm (Fin count))
    (seed : Fin count) (value : ℕ) :
    value ∈ numericOrderedPortRow.run
        (numericSuccessorTable permutation, seed.val) ↔
      ∃ dart : Fin count,
        dart.val = value ∧ permutation.SameCycle seed dart := by
  rw [numericOrderedPortRow_run,
    mem_dedupFramedList_run]
  rw [List.mapIdx_eq_ofFn]
  simp only [numericSuccessorTable_length, List.mem_ofFn]
  constructor
  · rintro ⟨index, hvalue⟩
    refine ⟨(permutation ^ index.val) seed, ?_, ?_⟩
    · simpa only [numericOrbitPowerCapped_permutation,
        Fin.val_cast] using hvalue
    · exact ⟨index.val, rfl⟩
  · rintro ⟨dart, hvalue, hsame⟩
    obtain ⟨index, hpower⟩ :=
      exists_pow_lt_count_of_sameCycle permutation seed dart hsame
    refine ⟨index, ?_⟩
    simpa only [numericOrbitPowerCapped_permutation,
      Fin.val_cast, hpower] using hvalue

private theorem mapIdx_singleton_take {α : Type}
    (values : List α) (length : ℕ) :
    ((values.mapIdx fun index value =>
      if index < length then [value] else []).flatten) =
        values.take length := by
  induction values generalizing length with
  | nil => simp
  | cons value values ih =>
      cases length with
      | zero => simp
      | succ length =>
          simp only [List.mapIdx_cons, Nat.zero_lt_succ, ↓reduceIte,
            List.flatten_cons, List.singleton_append, List.take_succ_cons]
          congr 1
          simpa only [Nat.add_lt_add_iff_right] using ih length

private theorem firstOccurrence_iff_lt_prefix
    {α : Type} [DecidableEq α]
    (values : List α) (length : ℕ)
    (hnodup : (values.take length).Nodup)
    (hcover : ∀ value ∈ values, value ∈ values.take length)
    (index : ℕ) (hindex : index < values.length) :
    (index = values.idxOf values[index]) ↔ index < length := by
  have hsub : values.take length <+: values :=
    List.take_prefix length values
  have hmem : values[index] ∈ values.take length :=
    hcover _ (List.getElem_mem hindex)
  have hidx := hsub.idxOf_eq_of_mem hmem
  constructor
  · intro heq
    have hlt : (values.take length).idxOf values[index] <
        (values.take length).length :=
      List.idxOf_lt_length_iff.mpr hmem
    simp only [List.length_take] at hlt
    omega
  · intro hlt
    have hlen : index < (values.take length).length := by
      simp [hlt, hindex]
    have hget : (values.take length)[index] = values[index] := by
      simp
    have hfirst :
        (values.take length).idxOf values[index] = index := by
      rw [← hget]
      exact hnodup.idxOf_getElem index hlen
    omega

private theorem dedupFramedList_run_eq_nodup_cover_prefix
    {α : Type} [DecidableEq α]
    (encoding : BitEncoding α)
    (values : List α) (length : ℕ)
    (hnodup : (values.take length).Nodup)
    (hcover : ∀ value ∈ values, value ∈ values.take length) :
    (dedupFramedList encoding).run values = values.take length := by
  rw [dedupFramedList_run]
  have hmap :
      (values.mapIdx fun index value =>
        if index = values.idxOf value then [value] else []) =
      (values.mapIdx fun index value =>
        if index < length then [value] else []) := by
    apply List.mapIdx_eq_mapIdx_iff.mpr
    intro index hindex
    by_cases hlt : index < length
    · have heq := (firstOccurrence_iff_lt_prefix
        values length hnodup hcover index hindex).2 hlt
      simp only [ite_eq_left heq, ite_eq_left hlt]
    · have hne : index ≠ values.idxOf values[index] := by
        intro heq
        exact hlt ((firstOccurrence_iff_lt_prefix
          values length hnodup hcover index hindex).1 heq)
      simp only [ite_eq_right hne, ite_eq_right hlt]
  rw [hmap]
  exact mapIdx_singleton_take values length

private theorem numericPowerRow_permutation
    {count : ℕ} (permutation : Equiv.Perm (Fin count))
    (seed : Fin count) :
    (numericSuccessorTable permutation).mapIdx
        (fun index _ => numericOrbitPowerCapped.run
          (numericSuccessorTable permutation, (seed.val, index))) =
      (List.iterate permutation seed count).map Fin.val := by
  apply List.ext_getElem
  · simp
  · intro index hleft hright
    simp only [List.getElem_mapIdx, List.getElem_map,
      List.getElem_iterate]
    have hindex : index < count := by simpa using hleft
    exact numericOrbitPowerCapped_permutation
      permutation seed ⟨index, hindex⟩

private theorem orbitPortList_length_le
    {count : ℕ} (permutation : Equiv.Perm (Fin count))
    (seed : Fin count) :
    (MapCode.orbitPortList permutation seed).length ≤ count := by
  by_cases hfixed : permutation seed = seed
  · simp only [MapCode.orbitPortList, hfixed, ↓reduceIte,
      List.length_singleton]
    exact Nat.one_le_iff_ne_zero.mpr (by
      intro h
      exact Fin.elim0 (h ▸ seed))
  · simp only [MapCode.orbitPortList, hfixed, ↓reduceIte,
      Equiv.Perm.length_toList]
    simpa using (Finset.card_le_univ
      (permutation.cycleOf seed).support)

private theorem orbitPortList_eq_take_iterate
    {count : ℕ} (permutation : Equiv.Perm (Fin count))
    (seed : Fin count) :
    MapCode.orbitPortList permutation seed =
      (List.iterate permutation seed count).take
        (MapCode.orbitPortList permutation seed).length := by
  have hlength := orbitPortList_length_le permutation seed
  rw [List.take_iterate, Nat.min_eq_left hlength]
  by_cases hfixed : permutation seed = seed
  · simp [MapCode.orbitPortList, hfixed, List.iterate]
  · simp [MapCode.orbitPortList, hfixed, Equiv.Perm.toList]

/-- The complete physical TM2 row is the exact cyclic port list,
starting at `seed` and following the supplied permutation table. -/
theorem numericOrderedPortRow_permutation
    {count : ℕ} (permutation : Equiv.Perm (Fin count))
    (seed : Fin count) :
    numericOrderedPortRow.run
        (numericSuccessorTable permutation, seed.val) =
      (MapCode.orbitPortList permutation seed).map Fin.val := by
  rw [numericOrderedPortRow_run,
    numericPowerRow_permutation]
  let values := (List.iterate permutation seed count).map Fin.val
  let length := (MapCode.orbitPortList permutation seed).length
  have hprefix :
      values.take length =
        (MapCode.orbitPortList permutation seed).map Fin.val := by
    simpa only [values, length, List.map_take] using
      congrArg (List.map Fin.val)
        (orbitPortList_eq_take_iterate permutation seed).symm
  have hnodup : (values.take length).Nodup := by
    rw [hprefix]
    exact (MapCode.orbitPortList_nodup permutation seed).map
      Fin.val_injective
  have hcover : ∀ value ∈ values,
      value ∈ values.take length := by
    intro value hvalue
    obtain ⟨dart, hdart, rfl⟩ := List.mem_map.mp hvalue
    have hpower := List.mem_iterate.mp hdart
    obtain ⟨index, _, hindex⟩ := hpower
    rw [hprefix]
    apply List.mem_map.mpr
    refine ⟨dart, ?_, rfl⟩
    apply (MapCode.mem_orbitPortList_iff_sameCycle
      permutation seed dart).2
    subst dart
    exact ⟨index, rfl⟩
  exact (dedupFramedList_run_eq_nodup_cover_prefix
    N values length hnodup hcover).trans hprefix

end Undec.Core.Holant.Bridge
