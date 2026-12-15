module

public import Undec.Core.Holant.Problem.PlanarPottsVertexCornerJoin
public import Undec.Core.Holant.Problem.PlanarPottsTwoCornerNumericTables

/-!
# Total numeric tables for a vertex-corner join

The geometric join swaps two entries of the rotation table and leaves
the pairing table unchanged. The raw operation uses total list lookup;
its exact match with the certified plane map is proved for distinct
old vertex cycles.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.Potts

open Undec.Core.Holant.Source

/-- Total raw numeric operation: exchange two rotation successors. -/
def joinVertexNumericTables (first second : ℕ)
    (tables : List ℕ × List ℕ) : List ℕ × List ℕ :=
  let firstSuccessor := tables.1[first]?.getD 0
  let secondSuccessor := tables.1[second]?.getD 0
  ((tables.1.set first secondSuccessor).set second firstSuccessor,
    tables.2)

/-- On a bijective rotation table, the transposition of successor
values is exactly two positional list updates. -/
theorem joinVertexRotationTable_eq_two_sets
    (code : MapCode) (hwell : code.WellFormed)
    (first second : Fin code.dartCount)
    (hdistinct : first ≠ second) :
    List.ofFn (fun dart : Fin code.dartCount =>
      ((code.joinVertexCorners first second).rotation dart).val) =
      ((List.ofFn (fun dart : Fin code.dartCount =>
        (code.rotation dart).val)).set first.val
          (code.rotation second).val).set second.val
            (code.rotation first).val := by
  apply List.ext_getElem
  · simp
  · intro index hleft hright
    have hindex : index < code.dartCount := by simpa using hleft
    simp only [List.getElem_ofFn, List.getElem_set]
    by_cases hsecond : index = second.val
    · subst index
      have hfin : (⟨second.val, hindex⟩ : Fin code.dartCount) =
          second := Fin.ext rfl
      simp [hfin, MapCode.joinVertexCorners]
    · by_cases hfirst : index = first.val
      · subst index
        have hfin : (⟨first.val, hindex⟩ : Fin code.dartCount) =
            first := Fin.ext rfl
        have hne : second.val ≠ first.val := by
          intro heq
          exact hdistinct.symm (Fin.ext heq)
        simp [hfin, hne, MapCode.joinVertexCorners]
      · let dart : Fin code.dartCount := ⟨index, hindex⟩
        have hfirstFin : dart ≠ first := by
          intro heq
          exact hfirst (congrArg Fin.val heq)
        have hsecondFin : dart ≠ second := by
          intro heq
          exact hsecond (congrArg Fin.val heq)
        have hneFirst : code.rotation dart ≠ code.rotation first :=
          fun heq => hfirstFin (hwell.1.1 heq)
        have hneSecond : code.rotation dart ≠ code.rotation second :=
          fun heq => hsecondFin (hwell.1.1 heq)
        have hindexFirst : first.val ≠ index := Ne.symm hfirst
        have hindexSecond : second.val ≠ index := Ne.symm hsecond
        simp only [hindexFirst, hindexSecond, ↓reduceIte]
        change (Equiv.swap (code.rotation first)
          (code.rotation second) (code.rotation dart)).val =
            (code.rotation dart).val
        rw [Equiv.swap_apply_of_ne_of_ne hneFirst hneSecond]

/-- The total raw tables are literally those of the certified
same-face join. -/
theorem joinVertexNumericTables_correct
    (input : PlanarPottsInput)
    (first second : Fin input.val.dartCount)
    (hseparate : ¬(input.val.rotationPermutation input.property.1).SameCycle
      first second)
    (hsame : (input.val.facePermutation input.property.1).SameCycle
      (input.val.rotation first) (input.val.rotation second)) :
    joinVertexNumericTables first.val second.val
        (numericPottsTables input) =
      numericPottsTables
        (joinVertexCornersPlanarPottsInput input first second
          hseparate hsame) := by
  have hdistinct : first ≠ second := by
    intro heq
    subst second
    exact hseparate (Equiv.Perm.SameCycle.refl _ first)
  apply Prod.ext
  · simpa [joinVertexNumericTables, numericPottsTables,
      joinVertexCornersPlanarPottsInput] using
        (joinVertexRotationTable_eq_two_sets input.val
          input.property.1 first second hdistinct).symm
  · rfl

end Undec.Core.Holant.Problem.Potts
