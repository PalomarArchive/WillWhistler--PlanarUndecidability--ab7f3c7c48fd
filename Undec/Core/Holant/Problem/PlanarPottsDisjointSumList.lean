module

public import Undec.Core.Holant.Problem.PlanarPottsMixedPortJoin
public import Undec.Core.Holant.Problem.PlanarPottsDisjointSumNumericTables
public import Undec.Core.Holant.Source.MapDisjointSumPlanar

/-!
# Initial componentwise planar map from many supplied hosts

Before the first incidence join, a formula compiler can concatenate
all connected host maps on disjoint numbered dart intervals. The
numeric fold matches the literal map fold exactly, and planarity
holds componentwise at every prefix.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.Potts

open Undec.Core.Holant.Source
open Undec.Core.Holant.Problem

/-- Numbered disjoint sum of a nonempty list, with a designated
first map so no empty map is introduced. -/
def disjointSumList (head : MapCode) (tail : List MapCode) : MapCode :=
  tail.foldl MapCode.disjointSum head

theorem disjointSumList_dartCount
    (head : MapCode) (tail : List MapCode) :
    (disjointSumList head tail).dartCount =
      head.dartCount + (tail.map MapCode.dartCount).sum := by
  unfold disjointSumList
  induction tail generalizing head with
  | nil => simp
  | cons next rest ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih]
      simp [MapCode.disjointSum]
      omega

theorem disjointSumList_isPlanar
    (head : MapCode) (tail : List MapCode)
    (hhead : head.IsPlanar)
    (htail : ∀ code ∈ tail, code.IsPlanar) :
    (disjointSumList head tail).IsPlanar := by
  unfold disjointSumList
  induction tail generalizing head with
  | nil => simpa using hhead
  | cons next rest ih =>
      simp only [List.foldl_cons]
      apply ih
      · exact head.disjointSum_isPlanar next hhead
          (htail next (by simp))
      · intro code hmem
        exact htail code (by simp [hmem])

/-- The source-paid two-row disjoint-sum operation can be folded over
arbitrarily many supplied component tables with exact output. -/
theorem disjointSumList_numericTables
    (head : MapCode) (tail : List MapCode) :
    (tail.map rawPottsTables).foldl
      disjointSumNumericTables (rawPottsTables head) =
      rawPottsTables (disjointSumList head tail) := by
  unfold disjointSumList
  induction tail generalizing head with
  | nil => rfl
  | cons next rest ih =>
      simp only [List.map_cons, List.foldl_cons]
      rw [disjointSumNumericTables_raw head next]
      exact ih (head.disjointSum next)

/-- A physical forest input assembled from connected plane hosts. -/
def disjointSumForest
    (head : PlanarPottsInput) (tail : List PlanarPottsInput) :
    FixedPlanarPottsForestInput
      (disjointSumList head.val (tail.map Subtype.val)).dartCount := by
  let code := disjointSumList head.val (tail.map Subtype.val)
  have hplanar : code.IsPlanar := by
    apply disjointSumList_isPlanar head.val
      (tail.map Subtype.val)
      ((head.val.isPlanar_iff_isPlane_of_connected
        head.property.2.2.1 head.property.2.1).mpr head.property)
    intro other hmem
    obtain ⟨input, _, rfl⟩ := List.mem_map.mp hmem
    exact (input.val.isPlanar_iff_isPlane_of_connected
      input.property.2.2.1 input.property.2.1).mpr input.property
  exact ⟨code.rotation, code.pairing, hplanar⟩

@[simp] theorem disjointSumForest_toCode
    (head : PlanarPottsInput) (tail : List PlanarPottsInput) :
    (disjointSumForest head tail).toCode =
      disjointSumList head.val (tail.map Subtype.val) := rfl

end Undec.Core.Holant.Problem.Potts
