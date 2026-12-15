module

public import Undec.Core.Holant.Source.MapDisjointSumJoin
public import Undec.Core.Holant.Source.PermutationMarkedDisjointSum

/-!
# Marked boundary return under numbered map disjoint sum

This transports independent marked face-return laws through the exact
`finSumFinEquiv` numbering used by `MapCode.disjointSum`. It makes no
assumption about equal block sizes or equal face lengths.
-/

@[expose] public section

namespace Undec.Core.Holant.Source

open Undec.Core.Holant.Source.Permutation

/-- Relabel a permutation through an equivalence. -/
def transportPerm {α β : Type*} (equiv : α ≃ β)
    (permutation : Equiv.Perm α) : Equiv.Perm β :=
  equiv.symm.trans (permutation.trans equiv)

theorem transportPerm_apply {α β : Type*} (equiv : α ≃ β)
    (permutation : Equiv.Perm α) (point : α) :
    transportPerm equiv permutation (equiv point) =
      equiv (permutation point) := by
  simp [transportPerm]

namespace MapCode

/-- The canonical numbered dart equivalence, with its target type
stated as the actual `MapCode.disjointSum` carrier. -/
def disjointSumDartEquiv (left right : MapCode) :
    (Fin left.dartCount ⊕ Fin right.dartCount) ≃
      Fin (left.disjointSum right).dartCount :=
  finSumFinEquiv

/-- The marked return of a numbered disjoint union is the numbered
sum of the marked returns of its two summands. -/
theorem disjointSum_firstReturnOnMarked
    (left right : MapCode)
    (hleft : left.WellFormed) (hright : right.WellFormed)
    (leftMarked : Set (Fin left.dartCount))
    (rightMarked : Set (Fin right.dartCount))
    (leftReturn : Equiv.Perm (Fin left.dartCount))
    (rightReturn : Equiv.Perm (Fin right.dartCount))
    (hleftReturn : FirstReturnOnMarked
      (left.facePermutation hleft) leftMarked leftReturn)
    (hrightReturn : FirstReturnOnMarked
      (right.facePermutation hright) rightMarked rightReturn) :
    FirstReturnOnMarked
      ((left.disjointSum right).facePermutation
        (left.disjointSum_wellFormed right hleft hright))
      ((disjointSumDartEquiv left right) ''
        sumMarked leftMarked rightMarked)
      (transportPerm (disjointSumDartEquiv left right)
        (Equiv.Perm.sumCongr leftReturn rightReturn)) := by
  have hsum := FirstReturnOnMarked.sumCongr
    (left.facePermutation hleft) leftReturn
    (right.facePermutation hright) rightReturn
    leftMarked rightMarked hleftReturn hrightReturn
  apply FirstReturnOnMarked.transport
    (disjointSumDartEquiv left right)
    (Equiv.Perm.sumCongr
      (left.facePermutation hleft) (right.facePermutation hright))
    (Equiv.Perm.sumCongr leftReturn rightReturn)
    ((left.disjointSum right).facePermutation
      (left.disjointSum_wellFormed right hleft hright))
    (transportPerm (disjointSumDartEquiv left right)
      (Equiv.Perm.sumCongr leftReturn rightReturn))
    ?_ ?_ (sumMarked leftMarked rightMarked) hsum
  · intro point
    cases point with
    | inl dart =>
        change finSumFinEquiv
            (Sum.inl (left.facePermutation hleft dart)) =
          (left.disjointSum right).facePermutation
            (left.disjointSum_wellFormed right hleft hright)
              (finSumFinEquiv (Sum.inl dart))
        exact (left.disjointSum_facePermutation_left right
          hleft hright dart).symm
    | inr dart =>
        change finSumFinEquiv
            (Sum.inr (right.facePermutation hright dart)) =
          (left.disjointSum right).facePermutation
            (left.disjointSum_wellFormed right hleft hright)
              (finSumFinEquiv (Sum.inr dart))
        exact (left.disjointSum_facePermutation_right right
          hleft hright dart).symm
  · intro point
    exact (transportPerm_apply (disjointSumDartEquiv left right)
      (Equiv.Perm.sumCongr leftReturn rightReturn) point).symm

end MapCode
end Undec.Core.Holant.Source
