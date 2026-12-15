module

public import Undec.Core.Holant.Source.DisplayedTwoCycleSuppression

/-!
# Rotation origins after displayed-family suppression

Suppressing a displayed two-cycle uses generic two-point deletion on the
left generator.  Because the two deleted points form an entire literal
cycle, no surviving rotation step has to bypass either point: the new step,
viewed in the old carrier, is exactly the old rotation step.

This module proves that local fact and composes it through a complete
displayed family.  The final theorem is deliberately stated through the
packaged survivor inclusion, making it the narrow audit bridge from the
carrier-changing recursion back to the initial rotation.

There is no interface code, pairing, component, Euler, genus, shape, or
planarity statement here.
-/

@[expose] public section

namespace Undec.Core.Holant.Source

open Permutation

namespace PermutationSystem.DisplayedTwoCycleFamily

universe u

/-- Suppressing the last displayed two-cycle does not alter the ambient
origin of any surviving left-generator step. -/
theorem suppressLast_left_val
    {α : Type u}
    {system : PermutationSystem α}
    [Fintype α] [DecidableEq α]
    {n : ℕ}
    (family :
      DisplayedTwoCycleFamily
        system (n + 1))
    (survivor :
      PairSurvivor
        (family.first (Fin.last n))
        (family.second (Fin.last n))) :
    (family.suppressLast.left survivor).val =
      system.left survivor.val := by
  let last := Fin.last n
  let first := family.first last
  let second := family.second last
  let cycle := family.displayedTwoCycle last
  have himageNeFirst :
      system.left survivor.val ≠ first := by
    intro hequal
    apply survivor.prop.2
    apply system.left.injective
    exact hequal.trans cycle.second_to_first.symm
  have himageNeSecond :
      system.left survivor.val ≠ second := by
    intro hequal
    apply survivor.prop.1
    apply system.left.injective
    exact hequal.trans cycle.first_to_second.symm
  exact congrArg Subtype.val
    (erasePair_apply_of_image_ne
      system.left first second
      cycle.distinct survivor
      himageNeFirst himageNeSecond)

/-- After suppressing a complete displayed family, the final survivor
inclusion semiconjugates the final left generator to the initial one. -/
theorem suppressAll_inclusion_left
    (pairCount : ℕ)
    {α : Type u}
    [Fintype α] [DecidableEq α]
    (system : PermutationSystem α)
    (family :
      DisplayedTwoCycleFamily
        system pairCount)
    (survivor :
      (family.suppressAll
        pairCount).Carrier) :
    (family.suppressAll
        pairCount).inclusion
        ((family.suppressAll
          pairCount).system.left survivor) =
      system.left
        ((family.suppressAll
          pairCount).inclusion survivor) := by
  induction pairCount generalizing α with
  | zero =>
      rfl
  | succ n inductionHypothesis =>
      let tail :=
        family.dropLast.suppressAll n
      have htail :
          tail.inclusion
              (tail.system.left survivor) =
            family.suppressLast.left
              (tail.inclusion survivor) :=
        inductionHypothesis
          family.suppressLast
          family.dropLast
          survivor
      change
        (tail.inclusion
          (tail.system.left survivor)).val =
          system.left
            (tail.inclusion survivor).val
      calc
        (tail.inclusion
          (tail.system.left survivor)).val =
            (family.suppressLast.left
              (tail.inclusion survivor)).val :=
          congrArg Subtype.val htail
        _ =
            system.left
              (tail.inclusion survivor).val :=
          family.suppressLast_left_val
            (tail.inclusion survivor)

end PermutationSystem.DisplayedTwoCycleFamily

end Undec.Core.Holant.Source
