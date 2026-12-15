module

public import Undec.Core.Holant.Problem.CountingOneInThreeNorEqv

/-!
# A parsimonious Boolean crossover from four NOR-EQV gates

Barbanchon, Appendix C, arranges four positive one-in-three NOR-EQV
gates around one shared equivalence-output vertex. The outer ports are
`x,y,x',y'` in cyclic order. The four gates see adjacent pairs
`(x,y)`, `(y,x')`, `(x',y')`, and `(y',x)`. Their equivalence outputs are
all the same centre Boolean value. The resulting constraint has exactly
one state per `(x,y)` and copies both signals across the square.

This module proves the finite Boolean semantics. A later module must
embed the three-clause gates and their identifications in a certified
planar incidence map and print its public word.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

/-- Four gate witnesses and the shared centre, with boundary order
`x,y,xPrime,yPrime`. -/
structure OneInThreeCrossoverState where
  x : Bool
  y : Bool
  xPrime : Bool
  yPrime : Bool
  centre : Bool
  top : NorEqvWitness
  right : NorEqvWitness
  bottom : NorEqvWitness
  left : NorEqvWitness
deriving DecidableEq

/-- The four three-clause gadgets share their equivalence outputs at
`centre`, and otherwise have separate auxiliary variables. -/
def OneInThreeCrossoverState.Valid (state : OneInThreeCrossoverState) : Prop :=
  NorEqvValid state.x state.y state.top ∧
  NorEqvValid state.y state.xPrime state.right ∧
  NorEqvValid state.xPrime state.yPrime state.bottom ∧
  NorEqvValid state.yPrime state.x state.left ∧
  state.top.e = state.centre ∧
  state.right.e = state.centre ∧
  state.bottom.e = state.centre ∧
  state.left.e = state.centre

instance (state : OneInThreeCrossoverState) : Decidable state.Valid := by
  unfold OneInThreeCrossoverState.Valid
  infer_instance

/-- The unique candidate for the local state with outer inputs `x,y`. -/
def oneInThreeCrossoverState (x y : Bool) :
    OneInThreeCrossoverState where
  x := x
  y := y
  xPrime := x
  yPrime := y
  centre := x == y
  top := norEqvWitness x y
  right := norEqvWitness y x
  bottom := norEqvWitness x y
  left := norEqvWitness y x

theorem oneInThreeCrossoverState_valid (x y : Bool) :
    (oneInThreeCrossoverState x y).Valid := by
  cases x <;> cases y <;> decide

/-- Shared equivalence outputs force both crossing wires to copy their
input values. -/
theorem oneInThreeCrossover_ports
    (state : OneInThreeCrossoverState) (hvalid : state.Valid) :
    state.xPrime = state.x ∧
    state.yPrime = state.y ∧
    state.centre = (state.x == state.y) := by
  obtain ⟨htop, hright, hbottom, hleft,
    htopCentre, hrightCentre, hbottomCentre, hleftCentre⟩ := hvalid
  have htopEq := (norEqvValid_iff state.x state.y state.top).1 htop
  have hrightEq :=
    (norEqvValid_iff state.y state.xPrime state.right).1 hright
  have hbottomEq :=
    (norEqvValid_iff state.xPrime state.yPrime state.bottom).1 hbottom
  have hleftEq :=
    (norEqvValid_iff state.yPrime state.x state.left).1 hleft
  have h1 : (state.x == state.y) = state.centre := by
    simpa [htopEq, norEqvWitness] using htopCentre
  have h2 : (state.y == state.xPrime) = state.centre := by
    simpa [hrightEq, norEqvWitness] using hrightCentre
  have h3 : (state.xPrime == state.yPrime) = state.centre := by
    simpa [hbottomEq, norEqvWitness] using hbottomCentre
  have h4 : (state.yPrime == state.x) = state.centre := by
    simpa [hleftEq, norEqvWitness] using hleftCentre
  cases hx : state.x <;> cases hy : state.y <;>
    cases hxp : state.xPrime <;> cases hyp : state.yPrime <;>
    cases hc : state.centre <;>
    simp_all

/-- Each valid state is exactly the canonical state of its two input
ports. This includes uniqueness of all twelve internal clause variables. -/
theorem oneInThreeCrossover_unique
    (state : OneInThreeCrossoverState) (hvalid : state.Valid) :
    state = oneInThreeCrossoverState state.x state.y := by
  obtain ⟨hxp, hyp, hcentre⟩ :=
    oneInThreeCrossover_ports state hvalid
  have htop := (norEqvValid_iff state.x state.y state.top).1 hvalid.1
  have hright :=
    (norEqvValid_iff state.y state.xPrime state.right).1 hvalid.2.1
  have hbottom :=
    (norEqvValid_iff state.xPrime state.yPrime state.bottom).1
      hvalid.2.2.1
  have hleft :=
    (norEqvValid_iff state.yPrime state.x state.left).1
      hvalid.2.2.2.1
  cases state with
  | mk x y xPrime yPrime centre top right bottom left =>
    dsimp at hxp hyp hcentre htop hright hbottom hleft
    subst xPrime
    subst yPrime
    subst centre
    subst top
    subst right
    subst bottom
    subst left
    rfl

/-- The crossover is parsimonious: one local state for each ordered
Boolean input pair. -/
def oneInThreeCrossoverEquiv :
    {state : OneInThreeCrossoverState // state.Valid} ≃ Bool × Bool where
  toFun state := (state.val.x, state.val.y)
  invFun pair := ⟨oneInThreeCrossoverState pair.1 pair.2,
    oneInThreeCrossoverState_valid pair.1 pair.2⟩
  left_inv state := by
    apply Subtype.ext
    exact (oneInThreeCrossover_unique state.val state.property).symm
  right_inv pair := by cases pair; rfl

noncomputable instance :
    Fintype {state : OneInThreeCrossoverState // state.Valid} :=
  Fintype.ofEquiv (Bool × Bool) oneInThreeCrossoverEquiv.symm

theorem oneInThreeCrossover_card :
    Fintype.card
      {state : OneInThreeCrossoverState // state.Valid} = 4 := by
  classical
  rw [Fintype.card_congr oneInThreeCrossoverEquiv]
  decide

end Undec.Core.Holant.Problem
