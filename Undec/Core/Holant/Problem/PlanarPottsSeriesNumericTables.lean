module

public import Undec.Core.Holant.Problem.PlanarPottsPublicWordSerializer
public import Undec.Core.Holant.Problem.PlanarPottsSeriesSubdivideOrbits
public import Mathlib.Tactic

/-!
# One series subdivision on raw numeric Potts tables

The total list operation is the semantic target for a physical TM2
program. On certified inputs it agrees exactly with the numbered
plane-map subdivision, including loop edges.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.Potts

open Undec.Core.Holant.Source

/-- Total numeric update for subdividing the current edge at `site`.
Out-of-range indices retain the usual `List.set`/`getD` behavior. -/
def seriesNumericTables (site : ℕ) (tables : List ℕ × List ℕ) :
    List ℕ × List ℕ :=
  let n := tables.1.length
  let partner := tables.2[site]?.getD 0
  (tables.1 ++ [n + 1, n],
    (tables.2.set site n).set partner (n + 1) ++
      [site, partner])

theorem seriesRotationTable_eq_append (code : MapCode) :
    List.ofFn (fun dart : Fin (code.dartCount + 2) =>
      (seriesSubdivideRotation code dart).val) =
      List.ofFn (fun dart : Fin code.dartCount =>
        (code.rotation dart).val) ++
        [code.dartCount + 1, code.dartCount] := by
  rw [List.ofFn_add]
  congr 1
  · apply List.ext_getElem
    · simp
    · intro index hleft hright
      have hindex : index < code.dartCount := by simpa using hleft
      simp only [List.getElem_ofFn]
      have hcast : Fin.castLE (by omega)
          (⟨index, hindex⟩ : Fin code.dartCount) =
          pendantOldDart code ⟨index, hindex⟩ := Fin.ext rfl
      rw [hcast, seriesSubdivideRotation_old]
      rfl
  · apply List.ext_getElem
    · simp
    · intro index hleft hright
      have hindex : index < 2 := by simpa using hleft
      interval_cases index
      · change (seriesSubdivideRotation code
          (pendantRootDart code)).val = code.dartCount + 1
        rw [seriesSubdivideRotation_root]
        rfl
      · change (seriesSubdivideRotation code
          (pendantLeafDart code)).val = code.dartCount
        rw [seriesSubdivideRotation_leaf]
        rfl

theorem seriesPairingTable_eq_set_set_append
    (code : MapCode) (hwell : code.WellFormed)
    (site : Fin code.dartCount) :
    List.ofFn (fun dart : Fin (code.dartCount + 2) =>
      (seriesSubdividePairing code site dart).val) =
      ((List.ofFn (fun dart : Fin code.dartCount =>
        (code.pairing dart).val)).set site.val code.dartCount).set
          (code.pairing site).val (code.dartCount + 1) ++
        [site.val, (code.pairing site).val] := by
  rw [List.ofFn_add]
  congr 1
  · apply List.ext_getElem
    · simp
    · intro index hleft hright
      have hindex : index < code.dartCount := by simpa using hleft
      let dart : Fin code.dartCount := ⟨index, hindex⟩
      have hcast : Fin.castLE (by omega) dart =
          pendantOldDart code dart := Fin.ext rfl
      simp only [List.getElem_ofFn, List.getElem_set]
      change (seriesSubdividePairing code site
        (Fin.castLE (by omega) dart)).val =
        if (code.pairing site).val = index then code.dartCount + 1
        else if site.val = index then code.dartCount
        else (code.pairing dart).val
      rw [hcast]
      by_cases hpartner : dart = code.pairing site
      · have hpartnerVal : (code.pairing site).val = index := by
          exact (congrArg Fin.val hpartner).symm
        rw [hpartner, seriesSubdividePairing_partner]
        simp [hpartnerVal, pendantLeafDart]
      · by_cases hsite : dart = site
        · have hsiteVal : site.val = index := by
            exact (congrArg Fin.val hsite).symm
          have hdistinct : (code.pairing site).val ≠ site.val := by
            intro heq
            exact hwell.2.2 site (Fin.ext heq)
          have hpartnerValNot : (code.pairing site).val ≠ index := by
            simpa [hsiteVal] using hdistinct
          rw [hsite, seriesSubdividePairing_site code hwell site]
          simp [hsiteVal, hpartnerValNot, pendantRootDart]
        · have hpartnerVal :
            (code.pairing site).val ≠ index := by
            intro heq
            exact hpartner (Fin.ext heq.symm)
          have hsiteVal : site.val ≠ index := by
            intro heq
            exact hsite (Fin.ext heq.symm)
          rw [seriesSubdividePairing_old_other code hwell
            site dart hsite hpartner]
          simp [hpartnerVal, hsiteVal, pendantOldDart]
  · apply List.ext_getElem
    · simp
    · intro index hleft hright
      have hindex : index < 2 := by simpa using hleft
      interval_cases index
      · change (seriesSubdividePairing code site
          (pendantRootDart code)).val = site.val
        rw [seriesSubdividePairing_root code hwell site]
        rfl
      · change (seriesSubdividePairing code site
          (pendantLeafDart code)).val =
          (code.pairing site).val
        rw [seriesSubdividePairing_leaf]
        rfl

/-- The raw numeric update equals the certified one-edge public
subdivision's exact rotation and pairing tables. -/
theorem seriesNumericTables_correct
    (input : PlanarPottsInput) (site : Fin input.val.dartCount) :
    seriesNumericTables site.val (numericPottsTables input) =
      numericPottsTables (seriesSubdividePlanarPottsInput input site) := by
  apply Prod.ext
  · simpa [seriesNumericTables, numericPottsTables,
      seriesSubdividePlanarPottsInput, seriesSubdivideMapCode] using
      (seriesRotationTable_eq_append input.val).symm
  · simpa [seriesNumericTables, numericPottsTables,
      seriesSubdividePlanarPottsInput, seriesSubdivideMapCode] using
      (seriesPairingTable_eq_set_set_append
        input.val input.property.1 site).symm

end Undec.Core.Holant.Problem.Potts
