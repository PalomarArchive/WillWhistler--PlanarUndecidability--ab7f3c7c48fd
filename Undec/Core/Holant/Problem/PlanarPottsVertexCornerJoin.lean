module

public import Undec.Core.Holant.Source.MapVertexCornerJoin
public import Undec.Core.Holant.Source.PermutationInvariantColouring
public import Undec.Core.Holant.Problem.PlanarPottsAnchor

/-!
# Exact three-colouring law for same-face vertex identification

The rotation target swap joins two existing graph vertices without
adding an edge. A proper colouring of the joined map is exactly a
proper colouring of the original map whose two selected vertices have
the same colour. The shared-face premise is required for planarity,
and the distinct-vertex premise is required for the orbit merge.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open Undec.Core.Holant.Source.Permutation

/-- The vertex join adds one equality constraint and no multiplicity
to proper three-colourings. -/
theorem properThreeColouring_joinVertexCorners_iff
    (code : MapCode) (hwell : code.WellFormed)
    (first second : Fin code.dartCount)
    (hseparate : ¬(code.rotationPermutation hwell).SameCycle
      first second)
    (colour : Fin code.dartCount → Fin 3) :
    ProperThreeColouring (code.joinVertexCorners first second) colour ↔
      ProperThreeColouring code colour ∧
        colour first = colour second := by
  let rotation := code.rotationPermutation hwell
  let firstNext := code.rotation first
  let secondNext := code.rotation second
  let joined := (code.joinVertexCorners first second).rotationPermutation
    (code.joinVertexCorners_wellFormed hwell first second)
  have hfirstOld : rotation.SameCycle first firstNext :=
    (Equiv.Perm.sameCycle_apply_right).mpr
      (Equiv.Perm.SameCycle.refl rotation first)
  have hsecondOld : rotation.SameCycle second secondNext :=
    (Equiv.Perm.sameCycle_apply_right).mpr
      (Equiv.Perm.SameCycle.refl rotation second)
  have hseparateNext :
      ¬rotation.SameCycle firstNext secondNext := by
    intro hsame
    exact hseparate ((hfirstOld.trans hsame).trans hsecondOld.symm)
  have hjoined : joined =
      Equiv.swap firstNext secondNext * rotation :=
    code.joinVertexCorners_rotationPermutation hwell first second
  have hfirstNew : joined.SameCycle first firstNext := by
    rw [hjoined]
    exact sameCycle_swap_mul_of_sameCycle_of_not_sameCycle
      hseparateNext hfirstOld
  have hsecondNew : joined.SameCycle second secondNext := by
    rw [hjoined]
    exact sameCycle_swap_mul_of_sameCycle_of_not_sameCycle
      hseparateNext hsecondOld
  have hnextNew : joined.SameCycle firstNext secondNext := by
    rw [hjoined]
    exact sameCycle_swap_mul_of_not_sameCycle hseparateNext
  have hportsNew : joined.SameCycle first second :=
    hfirstNew.trans (hnextNew.trans hsecondNew.symm)
  constructor
  · rintro ⟨hrotation, hpairing⟩
    have hcolEqual : colour first = colour second :=
      colouring_eq_of_sameCycle joined colour hrotation hportsNew
    refine ⟨⟨?_, hpairing⟩, hcolEqual⟩
    intro dart
    have holdCycle : rotation.SameCycle dart (rotation dart) :=
      (Equiv.Perm.sameCycle_apply_right).mpr
        (Equiv.Perm.SameCycle.refl rotation dart)
    have hnewCycle : joined.SameCycle dart (rotation dart) := by
      rw [hjoined]
      exact sameCycle_swap_mul_of_sameCycle_of_not_sameCycle
        hseparateNext holdCycle
    exact (colouring_eq_of_sameCycle joined colour hrotation
      hnewCycle).symm
  · rintro ⟨⟨hrotation, hpairing⟩, hcolEqual⟩
    refine ⟨?_, hpairing⟩
    intro dart
    have hdistinct : firstNext ≠ secondNext := by
      intro heq
      exact hseparate
        ((hfirstOld.trans (heq ▸ hsecondOld.symm)))
    by_cases hfirst : dart = first
    · subst dart
      change colour
        (Equiv.swap firstNext secondNext firstNext) = colour first
      rw [Equiv.swap_apply_left]
      calc
        colour secondNext = colour second := hrotation second
        _ = colour first := hcolEqual.symm
    · by_cases hsecond : dart = second
      · subst dart
        change colour
          (Equiv.swap firstNext secondNext secondNext) = colour second
        rw [Equiv.swap_apply_right]
        calc
          colour firstNext = colour first := hrotation first
          _ = colour second := hcolEqual
      · have hneFirst : code.rotation dart ≠ firstNext := by
          intro heq
          exact hfirst (hwell.1.1 heq)
        have hneSecond : code.rotation dart ≠ secondNext := by
          intro heq
          exact hsecond (hwell.1.1 heq)
        change colour
          (Equiv.swap firstNext secondNext (code.rotation dart)) =
            colour dart
        rw [Equiv.swap_apply_of_ne_of_ne hneFirst hneSecond]
        exact hrotation dart

/-- Same-face identification as an actual certified plane input. -/
def joinVertexCornersPlanarPottsInput
    (input : PlanarPottsInput)
    (first second : Fin input.val.dartCount)
    (hseparate : ¬(input.val.rotationPermutation input.property.1).SameCycle
      first second)
    (hsame : (input.val.facePermutation input.property.1).SameCycle
      (input.val.rotation first) (input.val.rotation second)) :
    PlanarPottsInput :=
  ⟨input.val.joinVertexCorners first second,
    input.val.joinVertexCorners_isPlane input.property
      first second hseparate hsame⟩

/-- The official count after the vertex join is the old count with
one displayed colour-equality constraint. -/
theorem planarThreeColouringCount_joinVertexCorners
    (input : PlanarPottsInput)
    (first second : Fin input.val.dartCount)
    (hseparate : ¬(input.val.rotationPermutation input.property.1).SameCycle
      first second)
    (hsame : (input.val.facePermutation input.property.1).SameCycle
      (input.val.rotation first) (input.val.rotation second)) :
    planarThreeColouringCount
        (joinVertexCornersPlanarPottsInput input first second
          hseparate hsame) =
      ∑ colour : Fin input.val.dartCount → Fin 3,
        if ProperThreeColouring input.val colour ∧
            colour first = colour second then 1 else 0 := by
  classical
  unfold planarThreeColouringCount
  apply Finset.sum_congr rfl
  intro colour _
  dsimp only [joinVertexCornersPlanarPottsInput]
  have hiff := properThreeColouring_joinVertexCorners_iff
    input.val input.property.1 first second hseparate colour
  by_cases h : ProperThreeColouring
      (input.val.joinVertexCorners first second) colour
  · simp [h, hiff.mp h]
  · have hnot : ¬(ProperThreeColouring input.val colour ∧
        colour first = colour second) :=
      fun hp => h (hiff.mpr hp)
    simp [h, hnot]

end Undec.Core.Holant.Problem
