module

public import Undec.Core.Holant.Problem.NumberedThreeColouringEastActiveWordNodup
public import Undec.Core.Holant.Source.PermutationMarkedWordErasure

/-!
# Exact marked-return update at a repeated east gap

The active-target list formula and the generic permutation splice
combine to give an exact update of the first-return permutation.
The target-list distinctness lemmas discharge the algebraic nodup
premises. The actual planar-map proof must still establish that its
marked return is represented by these words.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.NumberedThreeColouringEastActiveWord

open Equiv
open Undec.Core.Holant.Source.Permutation

/-- Under the explicit no-duplicate certificate, the repeated east
join followed by erasure of its consumed targets produces exactly the
next active target permutation. -/
theorem activeWord_sameGap_returnUpdate
    (n row column : ℕ)
    (hrow : row < n) (hgap : column + 2 < row)
    (hnodup : (activeWord n row column).Nodup) :
    let east := Target.east row column
    let west := Target.west row (column + 1)
    let old := List.formPerm (activeWord n row column)
    eraseReturnPoint
        (eraseReturnPoint (swap east west * old) west) east =
      List.formPerm (activeWord n row (column + 1)) := by
  have hword := activeWord_sameGap_splice n row column hrow hgap
  dsimp only at hword ⊢
  let middle := sourceRemainder n row column ++
    lowerTail n row column ++ higherTail n row (column + 1)
  let nextBlock := partialColumn n row (column + 1)
  have hold : activeWord n row column =
      [Target.east row column] ++ middle ++ nextBlock ++
        [Target.west row (column + 1)] := hword.1
  have hnext : activeWord n row (column + 1) =
      nextBlock ++ middle := hword.2
  rw [hold] at hnodup
  rw [hold, hnext]
  simpa only [List.singleton_append] using
    repeatedGap_swap_erase_word
      (Target.east row column) (Target.west row (column + 1))
        middle nextBlock hnodup

/-- At the last gap in a row, the target swap merges the current and
fresh-column return cycles. After erasing the two used targets, the
remaining permutation is exactly the next row's active word. The
combined nodup premise states that these marked resources are
distinct; realization as actual map first returns is separate. -/
theorem activeWord_lastGap_returnUpdate
    (n row column : ℕ)
    (hrow : row < n) (hlast : column + 2 = row)
    (hnodup :
      (Target.east row column ::
        (descendingColumns n (row + 1) 1 column ++
          eastRun n (row + 1) 0) ++
          (Target.west row (column + 1) ::
            fullColumn n (row + 1) (column + 1))).Nodup) :
    let east := Target.east row column
    let west := Target.west row (column + 1)
    let old := List.formPerm (activeWord n row column) *
      List.formPerm (newColumnWord n row)
    eraseReturnPoint
        (eraseReturnPoint (swap east west * old) east) west =
      List.formPerm (activeWord n (row + 1) 0) := by
  let oldTail := descendingColumns n (row + 1) 1 column ++
    eastRun n (row + 1) 0
  let freshTail := fullColumn n (row + 1) (column + 1)
  have hwords := activeWord_lastGap_merge n row column hrow hlast
  have hold : activeWord n row column =
      Target.east row column :: oldTail := by
    simpa [oldTail] using hwords.1
  have hfresh : newColumnWord n row =
      freshTail ++ [Target.west row (column + 1)] := hwords.2.1
  have hnext : activeWord n (row + 1) 0 =
      eastRun n (row + 1) 0 ++ freshTail ++
        descendingColumns n (row + 1) 1 column := hwords.2.2
  have hmerged :
      ((Target.east row column :: oldTail) ++
        (Target.west row (column + 1) :: freshTail)).Nodup := by
    simpa [oldTail, freshTail, List.append_assoc] using hnodup
  have hfreshNodup :
      (Target.west row (column + 1) :: freshTail).Nodup :=
    List.Nodup.of_append_right hmerged
  have hfreshRotate :
      List.formPerm (freshTail ++
          [Target.west row (column + 1)]) =
        List.formPerm
          (Target.west row (column + 1) :: freshTail) := by
    apply List.formPerm_eq_of_isRotated
      ((List.nodup_append_comm).mpr hfreshNodup)
    exact List.isRotated_append
  have hrestNodup : (freshTail ++ oldTail).Nodup := by
    have hwithoutEast := (List.nodup_cons.mp hnodup).2
    have hrot :
        ((Target.west row (column + 1) :: freshTail) ++
          oldTail).Nodup := by
      apply (List.nodup_append_comm).mp
      simpa [oldTail, freshTail, List.append_assoc] using
        hwithoutEast
    exact (List.nodup_cons.mp hrot).2
  dsimp only
  rw [hold, hfresh, hfreshRotate]
  have hmerge := merge_swap_erase_heads
    (Target.east row column) (Target.west row (column + 1))
      oldTail freshTail hmerged
  dsimp only at hmerge
  rw [hmerge, hnext]
  have hrotate : (freshTail ++ oldTail) ~r
      (eastRun n (row + 1) 0 ++ freshTail ++
        descendingColumns n (row + 1) 1 column) := by
    simpa [oldTail, List.append_assoc] using
      (List.isRotated_append
        (l := freshTail ++
          descendingColumns n (row + 1) 1 column)
        (l' := eastRun n (row + 1) 0))
  exact List.formPerm_eq_of_isRotated hrestNodup hrotate

/-- The repeated-gap update needs only the row and gap inequalities;
distinctness follows from the constructed target lists. -/
theorem activeWord_sameGap_returnUpdate_unconditional
    (n row column : ℕ)
    (hrow : row < n) (hgap : column + 2 < row) :
    let east := Target.east row column
    let west := Target.west row (column + 1)
    let old := List.formPerm (activeWord n row column)
    eraseReturnPoint
        (eraseReturnPoint (swap east west * old) west) east =
      List.formPerm (activeWord n row (column + 1)) :=
  activeWord_sameGap_returnUpdate n row column hrow hgap
    (activeWord_nodup n row column)

/-- A single actual first-return presentation of the active word is
enough to certify the next same-component east join as same-face.
This isolates the remaining physical invariant from the completed
list and permutation calculations. -/
theorem activeWord_sameGap_sameFace_of_firstReturn
    (permutation : Equiv.Perm Target)
    (n row column : ℕ)
    (hrow : row < n) (hgap : column + 2 < row)
    (hreturn : FirstReturnOnMarked permutation
      {target | target ∈ activeWord n row column}
      (List.formPerm (activeWord n row column))) :
    permutation.SameCycle
      (Target.east row column)
      (Target.west row (column + 1)) := by
  have hword := (activeWord_sameGap_splice n row column
    hrow hgap).1
  have heast : Target.east row column ∈
      activeWord n row column := by
    rw [hword]
    simp
  have hwest : Target.west row (column + 1) ∈
      activeWord n row column := by
    rw [hword]
    simp
  have hlength : 2 ≤ (activeWord n row column).length := by
    rw [hword]
    simp only [List.length_append, List.length_singleton]
    omega
  exact hreturn.formPerm_sameCycle permutation
    (activeWord n row column) (activeWord_nodup ..)
    hlength (Target.east row column)
    (Target.west row (column + 1)) heast hwest

/-- The final-gap merge update likewise has no independent
distinctness premise. -/
theorem activeWord_lastGap_returnUpdate_unconditional
    (n row column : ℕ)
    (hrow : row < n) (hlast : column + 2 = row) :
    let east := Target.east row column
    let west := Target.west row (column + 1)
    let old := List.formPerm (activeWord n row column) *
      List.formPerm (newColumnWord n row)
    eraseReturnPoint
        (eraseReturnPoint (swap east west * old) east) west =
      List.formPerm (activeWord n (row + 1) 0) :=
  activeWord_lastGap_returnUpdate n row column hrow hlast
    (lastGap_combined_nodup n row column hrow hlast)

end Undec.Core.Holant.Problem.NumberedThreeColouringEastActiveWord
