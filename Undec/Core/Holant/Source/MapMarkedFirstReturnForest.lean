module

public import Undec.Core.Holant.Source.MapDisjointSumMarkedFirstReturn

/-!
# Marked face returns of arbitrary disjoint map forests

Each component carries a marked set of darts and a permutation giving
the first marked return of its actual face permutation. Numbered
disjoint sum combines these certificates, and a left fold preserves
the certificate for a list of components of arbitrary dart counts.
-/

@[expose] public section

namespace Undec.Core.Holant.Source

open Undec.Core.Holant.Source.Permutation

structure MarkedFirstReturnMap where
  code : MapCode
  wellFormed : code.WellFormed
  marked : Set (Fin code.dartCount)
  next : Equiv.Perm (Fin code.dartCount)
  firstReturn : FirstReturnOnMarked
    (code.facePermutation wellFormed) marked next

namespace MarkedFirstReturnMap

/-- Disjointly combine two certified marked-return maps. -/
def disjointSum (left right : MarkedFirstReturnMap) :
    MarkedFirstReturnMap where
  code := left.code.disjointSum right.code
  wellFormed := left.code.disjointSum_wellFormed right.code
    left.wellFormed right.wellFormed
  marked := (MapCode.disjointSumDartEquiv left.code right.code) ''
    sumMarked left.marked right.marked
  next := transportPerm
    (MapCode.disjointSumDartEquiv left.code right.code)
    (Equiv.Perm.sumCongr left.next right.next)
  firstReturn := left.code.disjointSum_firstReturnOnMarked
    right.code left.wellFormed right.wellFormed
    left.marked right.marked left.next right.next
    left.firstReturn right.firstReturn

/-- The certificate survives an arbitrary finite left fold. -/
def disjointSumList (head : MarkedFirstReturnMap)
    (tail : List MarkedFirstReturnMap) : MarkedFirstReturnMap :=
  tail.foldl MarkedFirstReturnMap.disjointSum head

theorem disjointSumList_code (head : MarkedFirstReturnMap)
    (tail : List MarkedFirstReturnMap) :
    (disjointSumList head tail).code =
      (tail.map MarkedFirstReturnMap.code).foldl
        MapCode.disjointSum head.code := by
  induction tail generalizing head with
  | nil => rfl
  | cons next rest ih =>
      simpa only [disjointSumList, List.foldl_cons,
        List.map_cons, MarkedFirstReturnMap.disjointSum] using
        ih (head.disjointSum next)

end MarkedFirstReturnMap
end Undec.Core.Holant.Source
