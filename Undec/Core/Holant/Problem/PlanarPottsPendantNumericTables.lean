module

public import Undec.Core.Holant.Problem.PlanarPottsPublicWordSerializer
public import Mathlib.Tactic

/-!
# Total numeric list operation for a pendant map

The physical table writer will manipulate two framed natural lists. Its
semantic operation replaces one rotation entry, reads the old successor,
and appends two entries to each table. This module proves that total raw
list operation equals the numbered `MapCode` construction on certified
inputs. An out-of-range site uses `List.set`/`getD` defaults and remains
total; the equality theorem uses a genuine chosen dart.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.Potts

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Source

/-- Total raw-table operation for adding a pendant edge. -/
def pendantNumericTables (site : ℕ) (tables : List ℕ × List ℕ) :
    List ℕ × List ℕ :=
  let n := tables.1.length
  (tables.1.set site n ++ [tables.1[site]?.getD 0, n + 1],
    tables.2 ++ [n + 1, n])

private theorem ofFn_set_at {n : ℕ} (values : Fin n → ℕ)
    (site : Fin n) (replacement : ℕ) :
    List.ofFn (fun dart : Fin n =>
      if dart = site then replacement else values dart) =
      (List.ofFn values).set site.val replacement := by
  apply List.ext_getElem
  · simp
  · intro index hleft hright
    have hindex : index < n := by simpa using hleft
    simp only [List.getElem_ofFn, List.getElem_set]
    by_cases hsite : index = site.val
    · subst index
      simp
    · have hfin : (⟨index, hindex⟩ : Fin n) ≠ site := by
        intro heq
        exact hsite (congrArg Fin.val heq)
      have hsite' : site.val ≠ index := Ne.symm hsite
      simp [hsite', hfin]

/-- The appended numeric rotation table is exactly a single set plus
the two fresh entries. -/
theorem pendantRotationTable_eq_set_append
    (code : MapCode) (hwell : code.WellFormed)
    (site : Fin code.dartCount) :
    List.ofFn (fun dart : Fin (code.dartCount + 2) =>
      (pendantRotation code site dart).val) =
      (List.ofFn (fun dart : Fin code.dartCount =>
        (code.rotation dart).val)).set site.val code.dartCount ++
        [(code.rotation site).val, code.dartCount + 1] := by
  rw [List.ofFn_add]
  congr 1
  · have hrow (dart : Fin code.dartCount) :
        (pendantRotation code site (Fin.castLE (by omega) dart)).val =
          if dart = site then code.dartCount else (code.rotation dart).val := by
      have hcast : Fin.castLE (by omega) dart =
          pendantOldDart code dart := Fin.ext rfl
      rw [hcast]
      by_cases hsite : dart = site
      · subst dart
        simp [pendantRootDart]
      · rw [pendantRotation_old_other code hwell site dart hsite]
        simp [hsite, pendantOldDart]
    simp_rw [hrow]
    exact ofFn_set_at (fun dart => (code.rotation dart).val)
      site code.dartCount
  · have hrow :
        List.ofFn (fun dart : Fin 2 =>
          (pendantRotation code site
            (Fin.natAdd code.dartCount dart)).val) =
          [(code.rotation site).val, code.dartCount + 1] := by
      apply List.ext_getElem
      · simp
      · intro index hleft hright
        have hindex : index < 2 := by simpa using hleft
        interval_cases index
        · change (pendantRotation code site
            (pendantRootDart code)).val = (code.rotation site).val
          rw [pendantRotation_root]
          rfl
        · change (pendantRotation code site
            (pendantLeafDart code)).val = code.dartCount + 1
          rw [pendantRotation_leaf]
          rfl
    exact hrow

/-- The appended numeric pairing table keeps every old entry and adds
the new transposed pair. -/
theorem appendedPairingTable_eq_append
    (code : MapCode) :
    List.ofFn (fun dart : Fin (code.dartCount + 2) =>
      (appendedPairing code dart).val) =
      List.ofFn (fun dart : Fin code.dartCount =>
        (code.pairing dart).val) ++
        [code.dartCount + 1, code.dartCount] := by
  rw [List.ofFn_add]
  congr 1
  · apply List.ext_getElem
    · simp
    · intro index hleft hright
      have hindex : index < code.dartCount := by simpa using hleft
      have hcast : Fin.castLE (by omega) (⟨index, hindex⟩ : Fin code.dartCount) =
          pendantOldDart code ⟨index, hindex⟩ := Fin.ext rfl
      simp only [List.getElem_ofFn]
      change (appendedPairing code
        (Fin.castLE (by omega) (⟨index, hindex⟩ : Fin code.dartCount))).val =
        (code.pairing ⟨index, hindex⟩).val
      rw [hcast, appendedPairing_old]
      rfl
  · apply List.ext_getElem
    · simp
    · intro index hleft hright
      have hindex : index < 2 := by simpa using hleft
      interval_cases index
      · change (appendedPairing code (pendantRootDart code)).val =
          code.dartCount + 1
        rw [appendedPairing_root]
        rfl
      · change (appendedPairing code (pendantLeafDart code)).val =
          code.dartCount
        rw [appendedPairing_leaf]
        rfl

/-- On certified source tables, the total raw operation is literally
the two tables of the certified enlarged plane map. -/
theorem pendantNumericTables_correct
    (input : PlanarPottsInput) (site : Fin input.val.dartCount) :
    pendantNumericTables site.val (numericPottsTables input) =
      numericPottsTables (pendantPlanarPottsInput input site) := by
  apply Prod.ext
  · simpa [pendantNumericTables, numericPottsTables,
      pendantPlanarPottsInput] using
      (pendantRotationTable_eq_set_append
        input.val input.property.1 site).symm
  · simpa [pendantNumericTables, numericPottsTables,
      pendantPlanarPottsInput] using
      (appendedPairingTable_eq_append input.val).symm

end Undec.Core.Holant.Problem.Potts
