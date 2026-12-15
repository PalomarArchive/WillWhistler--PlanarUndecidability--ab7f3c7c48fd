module

public import Undec.Group.HNN.Counts

/-! The finite estimates at the three junctions in the count proof.

An absent segment has no sign. Therefore a junction requiring that segment
contributes zero, including the cases of shorter expressions.
-/

@[expose] public section

namespace Undec.HNN

/-- Integer indicator for a junction or turn. -/
def indicator (b : Bool) : ℤ := if b then 1 else 0

/-- The exponent on the first or last stable letter, or zero for an empty part. -/
def exponentValue (u : Option ℤˣ) : ℤ := (u.map fun u => (u : ℤ)).getD 0

@[simp] theorem exponentValue_map_neg (u : Option ℤˣ) :
    exponentValue (u.map Neg.neg) = -exponentValue u := by
  cases u <;> simp [exponentValue]

/-- True exactly when both parts exist and have the same sign at the junction. -/
def matchingJunction : Option ℤˣ → Option ℤˣ → Bool
  | some u, some v => decide (u = v)
  | _, _ => false

/-- True exactly when the junction joins two stable letters of opposite signs. -/
def turningJunction : Option ℤˣ → Option ℤˣ → Bool
  | some u, some v => decide (u ≠ v)
  | _, _ => false

/-- The change in the pair count coming from its three junctions. -/
def pairJunctionDifference (head middle : Option ℤˣ) (hm mt ht : Bool) : ℤ :=
  exponentValue head * indicator ht - exponentValue head * indicator hm +
    exponentValue middle * indicator mt

/-- A junction pair creates at most one net contribution to the pair defect. -/
theorem abs_pairJunctionDifference_le (head middle tail : Option ℤˣ) (hm mt ht : Bool)
    (hhm : hm → matchingJunction head middle)
    (hmt : mt → matchingJunction (middle.map Neg.neg) tail)
    (hht : ht → matchingJunction head tail) :
    |pairJunctionDifference head middle hm mt ht| ≤ 1 := by
  revert hm mt ht hhm hmt hht
  rcases head with _ | head
  all_goals try rcases Int.units_eq_one_or head with rfl | rfl
  all_goals rcases middle with _ | middle
  all_goals try rcases Int.units_eq_one_or middle with rfl | rfl
  all_goals rcases tail with _ | tail
  all_goals try rcases Int.units_eq_one_or tail with rfl | rfl
  all_goals decide

/-- The terms from turns next to a junction telescope around the three parts. -/
def neighboringTurnDifference (hm mt ht headTurn middleTurn tailTurn : Bool) : ℤ :=
  indicator hm * (indicator headTurn - indicator middleTurn) +
    indicator mt * (indicator middleTurn - indicator tailTurn) +
    indicator ht * (indicator tailTurn - indicator headTurn)

theorem abs_neighboringTurnDifference_le (hm mt ht headTurn middleTurn tailTurn : Bool) :
    |neighboringTurnDifference hm mt ht headTurn middleTurn tailTurn| ≤ 1 := by
  revert hm mt ht headTurn middleTurn tailTurn
  decide

/-- The terms from turns at the junctions themselves. -/
def junctionTurnDifference (head middle tail : Option ℤˣ)
    (headPair middlePair tailPair : Bool) : ℤ :=
  indicator (turningJunction head tail) * (indicator headPair - indicator tailPair) -
    indicator (turningJunction head middle) * (indicator headPair - indicator middlePair) -
    indicator (turningJunction (middle.map Neg.neg) tail) *
      (indicator middlePair - indicator tailPair)

theorem abs_junctionTurnDifference_le (head middle tail : Option ℤˣ)
    (headPair middlePair tailPair : Bool) :
    |junctionTurnDifference head middle tail headPair middlePair tailPair| ≤ 1 := by
  revert headPair middlePair tailPair
  rcases head with _ | head
  all_goals try rcases Int.units_eq_one_or head with rfl | rfl
  all_goals rcases middle with _ | middle
  all_goals try rcases Int.units_eq_one_or middle with rfl | rfl
  all_goals rcases tail with _ | tail
  all_goals try rcases Int.units_eq_one_or tail with rfl | rfl
  all_goals decide

/-- The two kinds of contribution together are bounded by two. -/
theorem abs_windowJunctionDifference_le (head middle tail : Option ℤˣ)
    (hm mt ht headTurn middleTurn tailTurn headPair middlePair tailPair : Bool) :
    |neighboringTurnDifference hm mt ht headTurn middleTurn tailTurn +
      junctionTurnDifference head middle tail headPair middlePair tailPair| ≤ 2 :=
  (abs_add_le _ _).trans <|
    add_le_add (abs_neighboringTurnDifference_le hm mt ht headTurn middleTurn tailTurn)
      (abs_junctionTurnDifference_le head middle tail headPair middlePair tailPair)

end Undec.HNN
