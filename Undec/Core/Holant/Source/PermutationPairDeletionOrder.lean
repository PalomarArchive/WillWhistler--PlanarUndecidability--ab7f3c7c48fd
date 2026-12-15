module

public import Undec.Core.Holant.Source.PermutationNonloopEdgeContractionEuler

/-!
# Independence of the order of deleting two darts

The two point deletion used by non-loop edge contraction is implemented
as successive one-point deletions. This module identifies the survivor
permutations when the order of the two deleted darts is reversed.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.Permutation

variable {α : Type*} [DecidableEq α]

/-- Reverse the two inequalities describing a two-point survivor. -/
def pairSurvivorFlip (first second : α) :
    PairSurvivor first second ≃ PairSurvivor second first where
  toFun point := ⟨point.val, point.prop.2, point.prop.1⟩
  invFun point := ⟨point.val, point.prop.2, point.prop.1⟩
  left_inv point := by apply Subtype.ext; rfl
  right_inv point := by apply Subtype.ext; rfl

omit [DecidableEq α] in
@[simp]
theorem pairSurvivorFlip_val (first second : α)
    (point : PairSurvivor first second) :
    (pairSurvivorFlip first second point).val = point.val := rfl

/-- Deleting two points commutes on the surviving carrier. -/
theorem isolatePair_apply_comm
    (permutation : Equiv.Perm α)
    (first second : α) (hdistinct : first ≠ second)
    (point : PairSurvivor first second) :
    isolatePair permutation first second point.val =
      isolatePair permutation second first point.val := by
  let x := point.val
  have hxa : x ≠ first := point.prop.1
  have hxb : x ≠ second := point.prop.2
  have hfxa : permutation x = first → permutation first ≠ first := by
    intro h hfixed
    exact hxa (permutation.injective (h.trans hfixed.symm))
  have hfxb : permutation x = second → permutation second ≠ second := by
    intro h hfixed
    exact hxb (permutation.injective (h.trans hfixed.symm))
  change isolatePoint (isolatePoint permutation first) second x =
    isolatePoint (isolatePoint permutation second) first x
  rw [isolatePoint_apply_of_ne _ second x hxb,
    isolatePoint_apply_of_ne _ first x hxa,
    isolatePoint_apply_of_ne _ first second hdistinct.symm,
    isolatePoint_apply_of_ne _ first x hxa,
    isolatePoint_apply_of_ne _ second x hxb,
    isolatePoint_apply_of_ne _ second first hdistinct]
  by_cases hpxa : permutation x = first
  · by_cases hpab : permutation first = second
    · have hpxb : permutation x ≠ second := by simpa [hpxa] using hdistinct
      have hpba : permutation second ≠ first := by
        intro h
        have hcollision := permutation.injective (hpxa.trans h.symm)
        exact hxb hcollision
      simp [hpxa, hpab, hpba, hdistinct]
    · by_cases hpxb : permutation x = second
      · exact False.elim (hdistinct (hpxa.symm.trans hpxb))
      · simp [hpxa, hpab, hdistinct]
  · by_cases hpxb : permutation x = second
    · by_cases hpba : permutation second = first
      · have hpab : permutation first ≠ second := by
          intro h
          exact hxa (permutation.injective (hpxb.trans h.symm))
        simp [hpxb, hpba, hpab, hdistinct.symm]
      · simp [hpxb, hpba, hdistinct.symm]
    · simp [hpxa, hpxb]

/-- The canonical survivor flip intertwines both orders of two-point
permutation deletion. -/
theorem pairSurvivorFlip_intertwines_erasePair
    (permutation : Equiv.Perm α)
    (first second : α) (hdistinct : first ≠ second)
    (point : PairSurvivor first second) :
    pairSurvivorFlip first second
        (erasePair permutation first second hdistinct point) =
      erasePair permutation second first hdistinct.symm
        (pairSurvivorFlip first second point) := by
  apply Subtype.ext
  rw [pairSurvivorFlip_val,
    ← isolatePair_apply_survivor permutation first second hdistinct point,
    ← isolatePair_apply_survivor permutation second first hdistinct.symm
      (pairSurvivorFlip first second point)]
  exact isolatePair_apply_comm permutation first second hdistinct point

end Undec.Core.Holant.Source.Permutation
