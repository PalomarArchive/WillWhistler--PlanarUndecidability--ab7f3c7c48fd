module

public import Undec.Core.Holant.Problem.CountingOneInThreeNorEqv

/-!
# Parsimonious positive one-in-three OR of three bits

Three copies of the checked positive NOR-EQV gadget compute
`¬(x ∨ y)`, then `x ∨ y`, then `¬(x ∨ y ∨ z)`. Requiring the last
NOR output to be false realizes a three-literal disjunction with a
unique complete local witness for each satisfying input triple.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

/-- The same positive clause forces one named bit true and another
false even though the false bit occurs twice. -/
theorem oneInThree_pin_iff (trueBit falseBit : Bool) :
    OneInThree trueBit falseBit falseBit ↔
      trueBit = true ∧ falseBit = false := by
  cases trueBit <;> cases falseBit <;> decide

/-- Three NOR-EQV witness blocks for one Boolean disjunction. -/
structure OrThreeWitness where
  first : NorEqvWitness
  second : NorEqvWitness
  third : NorEqvWitness
deriving DecidableEq, Fintype

/-- The nine positive one-in-three clauses are grouped as three
NOR-EQV relations; the final positive clause pins the output false. -/
def OrThreeValid (x y z : Bool) (w : OrThreeWitness) : Prop :=
  NorEqvValid x y w.first ∧
    NorEqvValid w.first.n w.first.n w.second ∧
    NorEqvValid w.second.n z w.third ∧
    w.third.n = false

instance (x y z : Bool) (w : OrThreeWitness) :
    Decidable (OrThreeValid x y z w) := by
  unfold OrThreeValid
  infer_instance

/-- The unique internal witness, defined even for a false input
disjunction; that input is rejected by the final pin. -/
def orThreeWitness (x y z : Bool) : OrThreeWitness :=
  let first := norEqvWitness x y
  let second := norEqvWitness first.n first.n
  let third := norEqvWitness second.n z
  ⟨first, second, third⟩

/-- Exact semantic relation with no internal multiplicity. -/
theorem orThreeValid_iff (x y z : Bool) (w : OrThreeWitness) :
    OrThreeValid x y z w ↔
      (x || y || z) = true ∧ w = orThreeWitness x y z := by
  constructor
  · rintro ⟨hfirst, hsecond, hthird, hpin⟩
    have hfirst' := (norEqvValid_iff x y w.first).mp hfirst
    have hsecond' :=
      (norEqvValid_iff w.first.n w.first.n w.second).mp hsecond
    have hthird' :=
      (norEqvValid_iff w.second.n z w.third).mp hthird
    have hw : w = orThreeWitness x y z := by
      cases w with
      | mk first second third =>
        simp only at hfirst' hsecond' hthird'
        subst first
        subst second
        subst third
        rfl
    constructor
    · rw [hw] at hpin
      cases x <;> cases y <;> cases z <;>
        simp [orThreeWitness, norEqvWitness] at hpin ⊢
    · exact hw
  · rintro ⟨hdisj, rfl⟩
    refine ⟨(norEqvValid_iff x y _).mpr rfl,
      (norEqvValid_iff _ _ _).mpr rfl,
      (norEqvValid_iff _ _ _).mpr rfl, ?_⟩
    cases x <;> cases y <;> cases z <;>
      simp [orThreeWitness, norEqvWitness] at hdisj ⊢

/-- Each satisfying input triple has one and only one internal
positive one-in-three extension. -/
theorem orThree_unique_extension (x y z : Bool)
    (hdisj : (x || y || z) = true) :
    ∃! w : OrThreeWitness, OrThreeValid x y z w := by
  refine ⟨orThreeWitness x y z,
    (orThreeValid_iff x y z _).mpr ⟨hdisj, rfl⟩, ?_⟩
  intro w hw
  exact ((orThreeValid_iff x y z w).mp hw).2

end Undec.Core.Holant.Problem
