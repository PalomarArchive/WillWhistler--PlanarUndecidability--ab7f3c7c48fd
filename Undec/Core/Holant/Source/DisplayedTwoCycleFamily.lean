module

public import Undec.Core.Holant.Source.PairingSpliceInvolution
public import Undec.Core.Holant.Source.TwoDartVertexSuppressionEuler

/-!
# Finite families of displayed two-dart vertices

This module packages a disjoint indexed family of literal two-cycles in
the left generator of a permutation system.  It then proves that
suppressing the last pair leaves a family of the preceding pairs on the
new survivor carrier.

The construction is the carrier-changing induction interface for complete
oriented-interface suppression.  It contains no shape, substitution,
surface, or planarity theorem.
-/

@[expose] public section

namespace Undec.Core.Holant.Source

open Permutation

namespace PermutationSystem

universe u

variable {α : Type u}

/-- A disjoint indexed family of literal two-cycles in the left generator.
Injectivity of `pointEmbedding` expresses all within- and between-pair
distinctness in one checkable field. -/
structure DisplayedTwoCycleFamily
    (system : PermutationSystem α)
    (pairCount : ℕ) where
  pointEmbedding :
    (Fin pairCount ⊕ Fin pairCount) ↪ α
  first_to_second :
    ∀ index,
      system.left
          (pointEmbedding (.inl index)) =
        pointEmbedding (.inr index)
  second_to_first :
    ∀ index,
      system.left
          (pointEmbedding (.inr index)) =
        pointEmbedding (.inl index)

namespace DisplayedTwoCycleFamily

variable {system : PermutationSystem α}
variable {pairCount : ℕ}

/-- First displayed dart of one indexed pair. -/
def first
    (family :
      DisplayedTwoCycleFamily
        system pairCount)
    (index : Fin pairCount) : α :=
  family.pointEmbedding (.inl index)

/-- Second displayed dart of one indexed pair. -/
def second
    (family :
      DisplayedTwoCycleFamily
        system pairCount)
    (index : Fin pairCount) : α :=
  family.pointEmbedding (.inr index)

@[simp]
theorem first_eq
    (family :
      DisplayedTwoCycleFamily
        system pairCount)
    (index : Fin pairCount) :
    family.first index =
      family.pointEmbedding (.inl index) :=
  rfl

@[simp]
theorem second_eq
    (family :
      DisplayedTwoCycleFamily
        system pairCount)
    (index : Fin pairCount) :
    family.second index =
      family.pointEmbedding (.inr index) :=
  rfl

/-- Each indexed pair supplies the one-pair proof object consumed by
`suppressTwoDartVertex`. -/
theorem displayedTwoCycle
    (family :
      DisplayedTwoCycleFamily
        system pairCount)
    (index : Fin pairCount) :
    IsDisplayedTwoCycle
      system.left
      (family.first index)
      (family.second index) where
  distinct := by
    intro hequal
    have :=
      family.pointEmbedding.injective hequal
    exact Sum.inl_ne_inr this
  first_to_second :=
    family.first_to_second index
  second_to_first :=
    family.second_to_first index

/-- Embed all indices preceding the last index into an `(n+1)`-pair
family. -/
def priorPointEmbedding
    {n : ℕ}
    (family :
      DisplayedTwoCycleFamily
        system (n + 1)) :
    (Fin n ⊕ Fin n) ↪ α :=
  (Fin.castSuccEmb.sumMap
      Fin.castSuccEmb).trans
    family.pointEmbedding

@[simp]
theorem priorPointEmbedding_inl
    {n : ℕ}
    (family :
      DisplayedTwoCycleFamily
        system (n + 1))
    (index : Fin n) :
    family.priorPointEmbedding (.inl index) =
      family.first index.castSucc :=
  rfl

@[simp]
theorem priorPointEmbedding_inr
    {n : ℕ}
    (family :
      DisplayedTwoCycleFamily
        system (n + 1))
    (index : Fin n) :
    family.priorPointEmbedding (.inr index) =
      family.second index.castSucc :=
  rfl

/-- A preceding family point is never either dart of the last pair. -/
theorem priorPoint_ne_last
    {n : ℕ}
    (family :
      DisplayedTwoCycleFamily
        system (n + 1))
    (point : Fin n ⊕ Fin n) :
    family.priorPointEmbedding point ≠
        family.first (Fin.last n) ∧
      family.priorPointEmbedding point ≠
        family.second (Fin.last n) := by
  constructor
  · intro hequal
    have hinjective :=
      family.pointEmbedding.injective hequal
    cases point with
    | inl index =>
        have hindex :
            index.castSucc = Fin.last n :=
          Sum.inl.inj hinjective
        exact Fin.castSucc_ne_last index hindex
    | inr index =>
        exact Sum.inr_ne_inl hinjective
  · intro hequal
    have hinjective :=
      family.pointEmbedding.injective hequal
    cases point with
    | inl index =>
        exact Sum.inl_ne_inr hinjective
    | inr index =>
        have hindex :
            index.castSucc = Fin.last n :=
          Sum.inr.inj hinjective
        exact Fin.castSucc_ne_last index hindex

/-- The preceding family points as points of the carrier left after
suppressing the last pair. -/
def priorSurvivorEmbedding
    [DecidableEq α]
    {n : ℕ}
    (family :
      DisplayedTwoCycleFamily
        system (n + 1)) :
    (Fin n ⊕ Fin n) ↪
      PairSurvivor
        (family.first (Fin.last n))
        (family.second (Fin.last n)) :=
  family.priorPointEmbedding.codRestrict
    {point |
      point ≠ family.first (Fin.last n) ∧
        point ≠ family.second (Fin.last n)}
    (family.priorPoint_ne_last)

@[simp]
theorem priorSurvivorEmbedding_val
    [DecidableEq α]
    {n : ℕ}
    (family :
      DisplayedTwoCycleFamily
        system (n + 1))
    (point : Fin n ⊕ Fin n) :
    (family.priorSurvivorEmbedding point).val =
      family.priorPointEmbedding point :=
  rfl

/-- Suppress the last displayed pair. -/
noncomputable def suppressLast
    [DecidableEq α]
    {n : ℕ}
    (family :
      DisplayedTwoCycleFamily
        system (n + 1)) :
    PermutationSystem
      (PairSurvivor
        (family.first (Fin.last n))
        (family.second (Fin.last n))) :=
  suppressTwoDartVertex
    system
    (family.first (Fin.last n))
    (family.second (Fin.last n))
    (family.displayedTwoCycle
      (Fin.last n)).distinct

/-- Suppressing the last pair leaves all preceding pairs as literal
two-cycles on the new survivor carrier. -/
noncomputable def dropLast
    [Fintype α] [DecidableEq α]
    {n : ℕ}
    (family :
      DisplayedTwoCycleFamily
        system (n + 1)) :
    DisplayedTwoCycleFamily
      family.suppressLast n where
  pointEmbedding :=
    family.priorSurvivorEmbedding
  first_to_second := by
    intro index
    apply Subtype.ext
    let last := Fin.last n
    let hcycle :=
      family.displayedTwoCycle last
    let survivor :=
      family.priorSurvivorEmbedding
        (.inl index)
    have himageNe :=
      family.priorPoint_ne_last
        (.inr index)
    have herase :=
      erasePair_apply_of_image_ne
        system.left
        (family.first last)
        (family.second last)
        hcycle.distinct
        survivor
        (by
          change
            system.left
                (family.priorPointEmbedding
                  (.inl index)) ≠
              family.first last
          have hmap :
              system.left
                  (family.first
                    index.castSucc) =
                family.second
                  index.castSucc :=
            family.first_to_second
              index.castSucc
          rw [family.priorPointEmbedding_inl,
            hmap]
          exact himageNe.1)
        (by
          change
            system.left
                (family.priorPointEmbedding
                  (.inl index)) ≠
              family.second last
          have hmap :
              system.left
                  (family.first
                    index.castSucc) =
                family.second
                  index.castSucc :=
            family.first_to_second
              index.castSucc
          rw [family.priorPointEmbedding_inl,
            hmap]
          exact himageNe.2)
    calc
      (family.suppressLast.left
          (family.priorSurvivorEmbedding
            (.inl index))).val =
          system.left
            (family.priorPointEmbedding
              (.inl index)) := by
        exact congrArg Subtype.val herase
      _ =
          family.priorPointEmbedding
            (.inr index) :=
        family.first_to_second
          index.castSucc
  second_to_first := by
    intro index
    apply Subtype.ext
    let last := Fin.last n
    let hcycle :=
      family.displayedTwoCycle last
    let survivor :=
      family.priorSurvivorEmbedding
        (.inr index)
    have himageNe :=
      family.priorPoint_ne_last
        (.inl index)
    have herase :=
      erasePair_apply_of_image_ne
        system.left
        (family.first last)
        (family.second last)
        hcycle.distinct
        survivor
        (by
          change
            system.left
                (family.priorPointEmbedding
                  (.inr index)) ≠
              family.first last
          have hmap :
              system.left
                  (family.second
                    index.castSucc) =
                family.first
                  index.castSucc :=
            family.second_to_first
              index.castSucc
          rw [family.priorPointEmbedding_inr,
            hmap]
          exact himageNe.1)
        (by
          change
            system.left
                (family.priorPointEmbedding
                  (.inr index)) ≠
              family.second last
          have hmap :
              system.left
                  (family.second
                    index.castSucc) =
                family.first
                  index.castSucc :=
            family.second_to_first
              index.castSucc
          rw [family.priorPointEmbedding_inr,
            hmap]
          exact himageNe.2)
    calc
      (family.suppressLast.left
          (family.priorSurvivorEmbedding
            (.inr index))).val =
          system.left
            (family.priorPointEmbedding
              (.inr index)) := by
        exact congrArg Subtype.val herase
      _ =
          family.priorPointEmbedding
            (.inl index) :=
        family.second_to_first
          index.castSucc

/-- Pairing involutivity is preserved when the last displayed pair is
suppressed. -/
theorem suppressLast_right_involutive
    [Fintype α] [DecidableEq α]
    {n : ℕ}
    (family :
      DisplayedTwoCycleFamily
        system (n + 1))
    (hinvolutive :
      Function.Involutive system.right)
    (hfixedPointFree :
      ∀ point, system.right point ≠ point) :
    Function.Involutive
      family.suppressLast.right := by
  exact
    splicePairing_involutive
      system.right hinvolutive
      hfixedPointFree
      (family.first (Fin.last n))
      (family.second (Fin.last n))
      (family.displayedTwoCycle
        (Fin.last n)).distinct

/-- Pairing fixed-point-freeness is preserved when the last displayed pair
is suppressed. -/
theorem suppressLast_right_fixedPointFree
    [Fintype α] [DecidableEq α]
    {n : ℕ}
    (family :
      DisplayedTwoCycleFamily
        system (n + 1))
    (hinvolutive :
      Function.Involutive system.right)
    (hfixedPointFree :
      ∀ point, system.right point ≠ point) :
    ∀ point,
      family.suppressLast.right point ≠ point := by
  exact
    splicePairing_fixedPointFree
      system.right hinvolutive
      hfixedPointFree
      (family.first (Fin.last n))
      (family.second (Fin.last n))
      (family.displayedTwoCycle
        (Fin.last n)).distinct

end DisplayedTwoCycleFamily

end PermutationSystem

end Undec.Core.Holant.Source
