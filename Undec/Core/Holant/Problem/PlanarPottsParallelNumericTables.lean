module

public import Undec.Core.Holant.Problem.PlanarPottsParallelPublicWordBound
public import Undec.Core.Holant.Problem.PlanarPottsTwoCornerNumericTables
public import Undec.Core.Holant.Problem.PlanarPottsFacePortJoin

/-!
# Total numeric table update for one public parallel edge

The predecessor of the original edge partner is found by a rotation
table scan. An explicit branch handles the equal-corner loop case.
All operations are total on arbitrary numeric lists.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.Potts

open Undec.Core.Holant.Source

def parallelNumericTables (site : ℕ)
    (tables : List ℕ × List ℕ) : List ℕ × List ℕ :=
  let n := tables.1.length
  let partner := tables.2[site]?.getD 0
  let second := tables.1.idxOf partner
  let raw := twoCornerNumericTables site second tables
  if site = second then
    (tables.1.set site n ++ [n + 1, tables.1[site]?.getD 0],
      tables.2 ++ [n + 1, n])
  else raw

/-- If the two corners coincide, the selected old corner rotates to
the new root, the root rotates to the new leaf, and the leaf returns
to the old successor. -/
theorem twoCornerRotationTable_same
    (code : MapCode) (hwell : code.WellFormed)
    (site : Fin code.dartCount) :
    List.ofFn (fun dart : Fin (code.dartCount + 2) =>
      (twoCornerEdgeRotation code site site dart).val) =
      (List.ofFn (fun dart : Fin code.dartCount =>
        (code.rotation dart).val)).set site.val code.dartCount ++
          [code.dartCount + 1, (code.rotation site).val] := by
  rw [List.ofFn_add]
  congr 1
  · apply List.ext_getElem
    · simp
    · intro index hleft hright
      have hindex : index < code.dartCount := by simpa using hleft
      have hcast : Fin.castLE (by omega)
          (⟨index, hindex⟩ : Fin code.dartCount) =
          pendantOldDart code ⟨index, hindex⟩ := Fin.ext rfl
      simp only [List.getElem_ofFn, List.getElem_set]
      rw [hcast]
      by_cases hsite : index = site.val
      · subst index
        have hfin : (⟨site.val, hindex⟩ : Fin code.dartCount) =
            site := Fin.ext rfl
        simp [hfin, twoCornerEdgeRotation_first, pendantRootDart]
      · have hsiteFin : (⟨index, hindex⟩ : Fin code.dartCount) ≠
            site := by
          intro heq
          exact hsite (congrArg Fin.val heq)
        rw [twoCornerEdgeRotation_old_other code hwell
          site site ⟨index, hindex⟩ hsiteFin hsiteFin]
        simp [Ne.symm hsite, pendantOldDart]
  · apply List.ext_getElem
    · simp
    · intro index hleft hright
      have hindex : index < 2 := by simpa using hleft
      interval_cases index
      · change (twoCornerEdgeRotation code site site
          (pendantRootDart code)).val = code.dartCount + 1
        rw [twoCornerEdgeRotation_root_same]
        rfl
      · change (twoCornerEdgeRotation code site site
          (pendantLeafDart code)).val = (code.rotation site).val
        rw [twoCornerEdgeRotation_leaf]
        rfl

/-- The total numeric update agrees with the certified public
parallel insertion on every well-formed plane input, including the
equal-corner loop case. -/
theorem parallelNumericTables_correct
    (input : PlanarPottsInput) (site : Fin input.val.dartCount) :
    parallelNumericTables site.val (numericPottsTables input) =
      numericPottsTables (parallelInsertPlanarPottsInput input site) := by
  let second := parallelSecondCorner input.val input.property.1 site
  have hpartner :
      (numericPottsTables input).2[site.val]?.getD 0 =
        (input.val.pairing site).val :=
    numericPairedDart_map input site
  have hsecond :
      (numericPottsTables input).1.idxOf (input.val.pairing site).val =
        second.val := by
    simpa only [numericPreviousDart, second, parallelSecondCorner]
      using numericPreviousDart_map input (input.val.pairing site)
  have hsucc (dart : Fin input.val.dartCount) :
      (numericPottsTables input).1[dart.val]?.getD 0 =
        (input.val.rotation dart).val := by
    simp [numericPottsTables]
  unfold parallelNumericTables
  simp only [numericPottsTables_rotation_length, hpartner, hsecond]
  by_cases heq : site = second
  · have heqval : site.val = second.val := congrArg Fin.val heq
    rw [ite_eq_left heqval]
    apply Prod.ext
    · change (numericPottsTables input).1.set site.val
          input.val.dartCount ++
          [input.val.dartCount + 1,
            (numericPottsTables input).1[site.val]?.getD 0] =
        List.ofFn (fun dart : Fin (input.val.dartCount + 2) =>
          (twoCornerEdgeRotation input.val site second dart).val)
      rw [hsucc site]
      rw [← heq]
      simpa only [numericPottsTables] using
        (twoCornerRotationTable_same input.val input.property.1 site).symm
    · change (numericPottsTables input).2 ++
          [input.val.dartCount + 1, input.val.dartCount] =
        List.ofFn (fun dart : Fin (input.val.dartCount + 2) =>
          (appendedPairing input.val dart).val)
      simpa only [numericPottsTables] using
        (appendedPairingTable_eq_append input.val).symm
  · have hneval : site.val ≠ second.val :=
      fun h => heq (Fin.ext h)
    rw [ite_eq_right hneval]
    apply Prod.ext
    · change (twoCornerNumericTables site.val second.val
          (numericPottsTables input)).1 =
        List.ofFn (fun dart : Fin (input.val.dartCount + 2) =>
          (twoCornerEdgeRotation input.val site second dart).val)
      simp only [twoCornerNumericTables,
        numericPottsTables_rotation_length]
      rw [hsucc site, hsucc second]
      simpa only [numericPottsTables] using
        (twoCornerRotationTable_eq_set_append input.val input.property.1
          site second heq).symm
    · dsimp only [twoCornerNumericTables]
      simp only [numericPottsTables_rotation_length]
      change (numericPottsTables input).2 ++
          [input.val.dartCount + 1, input.val.dartCount] =
        List.ofFn (fun dart : Fin (input.val.dartCount + 2) =>
          (appendedPairing input.val dart).val)
      simpa only [numericPottsTables] using
        (appendedPairingTable_eq_append input.val).symm

end Undec.Core.Holant.Problem.Potts
