module

public import Undec.Core.Holant.Problem.PlanarPottsDisjointSumList
public import Undec.Core.Holant.Problem.PlanarPottsDisjointSumJoin

/-!
# Proper colourings of a finite disjoint plane-map forest

The numbered disjoint sum has exactly the Cartesian product of the
proper colourings of its components. This is the counting baseline for
subsequent port equalities in a mixed-join trace; it applies before the
forest becomes a connected official query.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.Potts

open Undec.Core.Holant.Source
open Undec.Core.Holant.Problem
open scoped Classical

local notation:max "Colourings" code:arg =>
  {colour : Fin (MapCode.dartCount code) → Fin 3 // ProperThreeColouring code colour}

/-- The exact colouring equivalence for two numbered components. -/
def properThreeColouringDisjointSumEquiv (left right : MapCode) :
    Colourings (left.disjointSum right) ≃
      Colourings left × Colourings right where
  toFun colour :=
    let pair := disjointSumColourEquiv left right (Fin 3) colour.1
    let hpair := (properThreeColouring_disjointSum_iff left right colour.1).mp
      colour.2
    (⟨pair.1, hpair.1⟩, ⟨pair.2, hpair.2⟩)
  invFun pair := by
    let equiv := disjointSumColourEquiv left right (Fin 3)
    let colour := equiv.symm (pair.1.1, pair.2.1)
    refine ⟨colour, (properThreeColouring_disjointSum_iff
      left right colour).mpr ?_⟩
    have hpair : equiv colour = (pair.1.1, pair.2.1) :=
      equiv.apply_symm_apply _
    change ProperThreeColouring left (equiv colour).1 ∧
      ProperThreeColouring right (equiv colour).2
    rw [hpair]
    exact ⟨pair.1.2, pair.2.2⟩
  left_inv colour := by
    apply Subtype.ext
    exact (disjointSumColourEquiv left right (Fin 3)).left_inv colour.1
  right_inv pair := by
    apply Prod.ext <;> apply Subtype.ext
    · exact congrArg Prod.fst
        ((disjointSumColourEquiv left right (Fin 3)).right_inv
          (pair.1.1, pair.2.1))
    · exact congrArg Prod.snd
        ((disjointSumColourEquiv left right (Fin 3)).right_inv
          (pair.1.1, pair.2.1))

theorem card_properThreeColouring_disjointSum
    (left right : MapCode) :
    Nat.card (Colourings (left.disjointSum right)) =
      Nat.card (Colourings left) * Nat.card (Colourings right) := by
  rw [Nat.card_congr (properThreeColouringDisjointSumEquiv left right),
    Nat.card_prod]

/-- The initial forest count is the product of the component counts.
No independent colour-frame synchronization is included here. -/
theorem card_properThreeColouring_disjointSumList
    (head : MapCode) (tail : List MapCode) :
    Nat.card (Colourings (disjointSumList head tail)) =
      Nat.card (Colourings head) *
        (tail.map fun code => Nat.card (Colourings code)).prod := by
  induction tail generalizing head with
  | nil => simp [disjointSumList]
  | cons next rest ih =>
      change Nat.card (Colourings
        (disjointSumList (head.disjointSum next) rest)) = _
      rw [ih, card_properThreeColouring_disjointSum]
      simp only [List.map_cons, List.prod_cons]
      ac_rfl

/-- The same product law for the concrete forest made from a head
official host and a list of further official hosts. -/
theorem card_properThreeColouring_disjointSumForest
    (head : PlanarPottsInput) (tail : List PlanarPottsInput) :
    Nat.card (Colourings (disjointSumForest head tail).toCode) =
      Nat.card (Colourings head.val) *
        (tail.map fun host => Nat.card (Colourings host.val)).prod := by
  simpa only [disjointSumForest_toCode, List.map_map,
    Function.comp_def] using
    card_properThreeColouring_disjointSumList head.val
      (tail.map Subtype.val)

end Undec.Core.Holant.Problem.Potts
