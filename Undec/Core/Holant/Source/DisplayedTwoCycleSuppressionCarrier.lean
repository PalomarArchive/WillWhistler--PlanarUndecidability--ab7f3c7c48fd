module

public import Undec.Core.Holant.Source.DisplayedTwoCycleSuppression

/-!
# Carrier of iterated displayed-pair suppression

The recursive suppression construction uses nested survivor subtypes.
This module flattens that representation: its final carrier is
canonically equivalent to the subtype of ambient points outside the
displayed family.

The proof is split into the two facts an auditor needs:

* every final inclusion avoids every displayed point; and
* every ambient point avoiding the family has a unique final preimage.

No permutation-commutation, Euler, shape, substitution, or planarity
statement is made here.
-/

@[expose] public section

namespace Undec.Core.Holant.Source

namespace PermutationSystem.DisplayedTwoCycleFamily

universe u

variable {α : Type u}
variable {system : PermutationSystem α}
variable {pairCount : ℕ}

/-- Ambient points outside every displayed pair in a finite family. -/
def SurvivorCarrier
    (family :
      DisplayedTwoCycleFamily
        system pairCount) :=
  {point : α //
    ∀ familyPoint :
        Fin pairCount ⊕ Fin pairCount,
      point ≠
        family.pointEmbedding familyPoint}

/-- Every point in the final recursively nested carrier avoids every
point of the original displayed family. -/
theorem suppressAll_inclusion_ne
    (pairCount : ℕ)
    {α : Type u}
    [Fintype α] [DecidableEq α]
    (system : PermutationSystem α)
    (family :
      DisplayedTwoCycleFamily
        system pairCount)
    (survivor :
      (family.suppressAll
        pairCount).Carrier)
    (familyPoint :
      Fin pairCount ⊕ Fin pairCount) :
    (family.suppressAll
        pairCount).inclusion survivor ≠
      family.pointEmbedding familyPoint := by
  induction pairCount generalizing α with
  | zero =>
      cases familyPoint with
      | inl index => exact Fin.elim0 index
      | inr index => exact Fin.elim0 index
  | succ n inductionHypothesis =>
      cases familyPoint with
      | inl index =>
          refine Fin.lastCases ?_ (fun prior => ?_) index
          · exact
              ((family.dropLast.suppressAll
                  n).inclusion survivor).prop.1
          · intro hequal
            have htail :=
              inductionHypothesis
                family.suppressLast
                family.dropLast
                survivor
                (.inl prior)
            apply htail
            apply Subtype.ext
            exact hequal
      | inr index =>
          refine Fin.lastCases ?_ (fun prior => ?_) index
          · exact
              ((family.dropLast.suppressAll
                  n).inclusion survivor).prop.2
          · intro hequal
            have htail :=
              inductionHypothesis
                family.suppressLast
                family.dropLast
                survivor
                (.inr prior)
            apply htail
            apply Subtype.ext
            exact hequal

/-- Every ambient point outside the displayed family is represented by a
point of the final recursively nested carrier. -/
theorem exists_suppressAll_inclusion_eq
    (pairCount : ℕ)
    {α : Type u}
    [Fintype α] [DecidableEq α]
    (system : PermutationSystem α)
    (family :
      DisplayedTwoCycleFamily
        system pairCount)
    (point : α)
    (havoids :
      ∀ familyPoint :
          Fin pairCount ⊕ Fin pairCount,
        point ≠
          family.pointEmbedding familyPoint) :
    ∃ survivor :
        (family.suppressAll
          pairCount).Carrier,
      (family.suppressAll
          pairCount).inclusion survivor =
        point := by
  induction pairCount generalizing α with
  | zero =>
      exact ⟨point, rfl⟩
  | succ n inductionHypothesis =>
      let lastSurvivor :
          Permutation.PairSurvivor
            (family.first (Fin.last n))
            (family.second (Fin.last n)) :=
        ⟨point,
          havoids (.inl (Fin.last n)),
          havoids (.inr (Fin.last n))⟩
      have hprior :
          ∀ familyPoint : Fin n ⊕ Fin n,
            lastSurvivor ≠
              family.dropLast.pointEmbedding
                familyPoint := by
        intro familyPoint hequal
        have hvalue :=
          congrArg Subtype.val hequal
        cases familyPoint with
        | inl index =>
            exact
              havoids (.inl index.castSucc)
                hvalue
        | inr index =>
            exact
              havoids (.inr index.castSucc)
                hvalue
      rcases
          inductionHypothesis
            family.suppressLast
            family.dropLast
            lastSurvivor
            hprior with
        ⟨survivor, hinclusion⟩
      refine ⟨survivor, ?_⟩
      exact congrArg Subtype.val hinclusion

/-- The final recursively nested carrier is canonically equivalent to the
flat subtype of ambient points outside the displayed family. -/
noncomputable def suppressAllCarrierEquiv
    (family :
      DisplayedTwoCycleFamily
        system pairCount)
    [Fintype α] [DecidableEq α] :
    (family.suppressAll
        pairCount).Carrier ≃
      family.SurvivorCarrier :=
  Equiv.ofBijective
    (fun survivor =>
      ⟨(family.suppressAll
          pairCount).inclusion survivor,
        fun familyPoint =>
          suppressAll_inclusion_ne
            pairCount system family
            survivor familyPoint⟩)
    ⟨by
      intro first second hequal
      apply
        (family.suppressAll
          pairCount).inclusion.injective
      exact congrArg Subtype.val hequal,
    by
      intro survivor
      rcases
          exists_suppressAll_inclusion_eq
            pairCount system family
            survivor.val survivor.prop with
        ⟨point, hequal⟩
      exact
        ⟨point, Subtype.ext hequal⟩⟩

@[simp]
theorem suppressAllCarrierEquiv_val
    (family :
      DisplayedTwoCycleFamily
        system pairCount)
    [Fintype α] [DecidableEq α]
    (survivor :
      (family.suppressAll
        pairCount).Carrier) :
    (family.suppressAllCarrierEquiv
        survivor).val =
      (family.suppressAll
        pairCount).inclusion survivor :=
  rfl

end PermutationSystem.DisplayedTwoCycleFamily

end Undec.Core.Holant.Source
