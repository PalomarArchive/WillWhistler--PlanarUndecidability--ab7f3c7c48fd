module

public import Undec.Core.Holant.Source.PermutationComponentEulerParity
public import Undec.Core.Holant.Algorithm.Pfaffian.FaceComponentCorrespondence

/-!
# Edge rows within one rotation component

In a row/flag rotation system, edge pairing keeps the row and exchanges
its two flags. Both flags therefore lie in the same generated component.
The restricted dart carrier is the product of its edge rows with `Fin 2`,
so the local pairing's half-support count is exactly the number of those
original labelled rows.
-/

@[expose] public section

namespace Undec.Core.Holant.Algorithm.Pfaffian

open Undec.Core.Holant.Source
open Undec.Core.Holant.Source.Permutation
open scoped Classical

noncomputable section

variable {E : Type*} [Fintype E]

/-- Right edge rows belonging to one generated dart component. -/
abbrev ComponentEdgeRows
    (system : PermutationSystem (E × Fin 2))
    (component : system.ComponentQuotient) :=
  {row : E //
    (Quotient.mk _ (row, 0) : system.ComponentQuotient) = component}

omit [Fintype E] in
/-- A row flag and its flag-zero dart belong to the same component. -/
theorem rowFlag_component_iff_zero
    (system : PermutationSystem (E × Fin 2))
    (hflag : ∀ row flag,
      system.right (row, flag) =
        (row, Equiv.swap 0 1 flag))
    (component : system.ComponentQuotient)
    (row : E) (flag : Fin 2) :
    ((Quotient.mk _ (row, flag) : system.ComponentQuotient) = component) ↔
      ((Quotient.mk _ (row, 0) : system.ComponentQuotient) = component) := by
  by_cases hzero : flag = 0
  · subst flag
    rfl
  · have hone : flag = 1 := Fin.eq_one_of_ne_zero flag hzero
    subst flag
    have hconnected : system.Connected (row, 0) (row, 1) := by
      apply Relation.EqvGen.rel _ _
      right
      change system.right (row, 0) = (row, 1)
      simpa using hflag row 0
    have heq : (Quotient.mk _ (row, 0) : system.ComponentQuotient) =
        Quotient.mk _ (row, 1) := Quotient.sound hconnected
    rw [← heq]

/-- Every dart in a component is uniquely a component edge row and one
of its two flags. -/
def componentDartsEquivEdgeRowsFlags
    (system : PermutationSystem (E × Fin 2))
    (hflag : ∀ row flag,
      system.right (row, flag) =
        (row, Equiv.swap 0 1 flag))
    (component : system.ComponentQuotient) :
    system.ComponentDarts component ≃
      ComponentEdgeRows system component × Fin 2 where
  toFun dart :=
    (⟨dart.val.1,
      (rowFlag_component_iff_zero system hflag component
        dart.val.1 dart.val.2).mp dart.property⟩, dart.val.2)
  invFun pair :=
    ⟨(pair.1.val, pair.2),
      (rowFlag_component_iff_zero system hflag component
        pair.1.val pair.2).mpr pair.1.property⟩
  left_inv := by
    rintro ⟨⟨row, flag⟩, hdart⟩
    rfl
  right_inv := by
    rintro ⟨⟨row, hrow⟩, flag⟩
    rfl

/-- The local pairing's edge count is the number of original labelled
edge rows in that component. -/
theorem componentRight_support_half_eq_edgeRows
    (system : PermutationSystem (E × Fin 2))
    (hflag : ∀ row flag,
      system.right (row, flag) =
        (row, Equiv.swap 0 1 flag))
    (component : system.ComponentQuotient) :
    (system.componentRight component).support.card / 2 =
      Fintype.card (ComponentEdgeRows system component) := by
  have hfixed (dart : E × Fin 2) : system.right dart ≠ dart := by
    rcases dart with ⟨row, flag⟩
    rw [hflag]
    intro heq
    have hflagEq := congrArg Prod.snd heq
    fin_cases flag <;> simp at hflagEq
  rw [system.componentRight_support_half_eq_card_half component hfixed]
  have hcard := Fintype.card_congr
    (componentDartsEquivEdgeRowsFlags system hflag component)
  rw [hcard]
  simp

end
end Undec.Core.Holant.Algorithm.Pfaffian
