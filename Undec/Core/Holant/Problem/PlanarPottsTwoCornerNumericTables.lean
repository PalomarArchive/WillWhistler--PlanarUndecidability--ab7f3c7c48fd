module

public import Undec.Core.Holant.Problem.PlanarPottsTwoCornerEdgeInput
public import Undec.Core.Holant.Problem.PlanarPottsPendantNumericTables

/-!
# Total numeric tables for a two-corner edge insertion

The raw operation updates two selected entries of the framed rotation
table and appends the old successors as the two fresh rotation entries.
It appends a transposed pair to the pairing table. Out-of-range numeric
indices remain total through `List.set` and `getD`; the exact map-table
comparison uses two distinct certified darts.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.Potts

open Undec.Core.Holant.Source

/-- Total raw-table update for inserting one edge at two old corners. -/
def twoCornerNumericTables (first second : ℕ)
    (tables : List ℕ × List ℕ) : List ℕ × List ℕ :=
  let n := tables.1.length
  (((tables.1.set first n).set second (n + 1)) ++
      [tables.1[first]?.getD 0, tables.1[second]?.getD 0],
    tables.2 ++ [n + 1, n])

/-- The enlarged rotation row has exactly the two selected replacements
and the two old successor values appended. -/
theorem twoCornerRotationTable_eq_set_append
    (code : MapCode) (hwell : code.WellFormed)
    (first second : Fin code.dartCount) (hdistinct : first ≠ second) :
    List.ofFn (fun dart : Fin (code.dartCount + 2) =>
      (twoCornerEdgeRotation code first second dart).val) =
      ((List.ofFn (fun dart : Fin code.dartCount =>
        (code.rotation dart).val)).set first.val code.dartCount).set
          second.val (code.dartCount + 1) ++
        [(code.rotation first).val, (code.rotation second).val] := by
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
      by_cases hsecond : index = second.val
      · subst index
        have hfin : (⟨second.val, hindex⟩ : Fin code.dartCount) =
            second := Fin.ext rfl
        simp [hfin, twoCornerEdgeRotation_second code hwell
          first second hdistinct, pendantLeafDart]
      · by_cases hfirst : index = first.val
        · subst index
          have hfin : (⟨first.val, hindex⟩ : Fin code.dartCount) =
              first := Fin.ext rfl
          have hne : second.val ≠ first.val := by
            intro heq
            exact hdistinct.symm (Fin.ext heq)
          simp [hfin, hne, twoCornerEdgeRotation_first, pendantRootDart]
        · have hfirstFin : (⟨index, hindex⟩ : Fin code.dartCount) ≠ first := by
            intro heq
            exact hfirst (congrArg Fin.val heq)
          have hsecondFin : (⟨index, hindex⟩ : Fin code.dartCount) ≠ second := by
            intro heq
            exact hsecond (congrArg Fin.val heq)
          rw [twoCornerEdgeRotation_old_other code hwell first second
            ⟨index, hindex⟩ hfirstFin hsecondFin]
          simp [Ne.symm hfirst, Ne.symm hsecond, pendantOldDart]
  · apply List.ext_getElem
    · simp
    · intro index hleft hright
      have hindex : index < 2 := by simpa using hleft
      interval_cases index
      · change (twoCornerEdgeRotation code first second
          (pendantRootDart code)).val = (code.rotation first).val
        rw [twoCornerEdgeRotation_root code hwell first second hdistinct]
        rfl
      · change (twoCornerEdgeRotation code first second
          (pendantLeafDart code)).val = (code.rotation second).val
        rw [twoCornerEdgeRotation_leaf]
        rfl

/-- On certified inputs, the total raw update is literally the two
tables of the enlarged certified plane map. -/
theorem twoCornerNumericTables_correct
    (input : PlanarPottsInput)
    (first second : Fin input.val.dartCount) (hdistinct : first ≠ second)
    (hsame : (input.val.facePermutation input.property.1).SameCycle
      (input.val.rotation first) (input.val.rotation second)) :
    twoCornerNumericTables first.val second.val (numericPottsTables input) =
      numericPottsTables
        (twoCornerPlanarPottsInput input first second hdistinct hsame) := by
  apply Prod.ext
  · simpa [twoCornerNumericTables, numericPottsTables,
      twoCornerPlanarPottsInput] using
      (twoCornerRotationTable_eq_set_append input.val input.property.1
        first second hdistinct).symm
  · simpa [twoCornerNumericTables, numericPottsTables,
      twoCornerPlanarPottsInput] using
      (appendedPairingTable_eq_append input.val).symm

end Undec.Core.Holant.Problem.Potts
