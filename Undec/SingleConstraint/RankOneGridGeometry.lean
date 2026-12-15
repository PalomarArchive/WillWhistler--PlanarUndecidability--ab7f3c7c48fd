module

public import Undec.SingleConstraint.RankOnePeriod

/-! Rectangular planar gluing with four ordered blocks of rank-one factors. -/

@[expose] public section

namespace Undec.SingleConstraint.RankOneClosure

variable {q : ℕ}

/-- The factors on each side of a box, ordered in one circuit around its boundary. -/
structure BoxBoundary (q : ℕ) where
  east : List (Fin q → Qbar)
  north : List (Fin q → Qbar)
  west : List (Fin q → Qbar)
  south : List (Fin q → Qbar)

namespace BoxBoundary

/-- The full cyclic word, starting on the east side of the box. -/
def word (B : BoxBoundary q) : List (Fin q → Qbar) :=
  B.east ++ B.north ++ B.west ++ B.south

/-- The outer tensor of the box in vertex order. -/
noncomputable abbrev tensor (B : BoxBoundary q) : Signature Qbar q := rankOneListTensor B.word

/-- Exposed sides after placing the second box immediately to the east. -/
def horizontal (left right : BoxBoundary q) : BoxBoundary q where
  east := right.east
  north := right.north ++ left.north
  west := left.west
  south := left.south ++ right.south

/-- Exposed sides after placing the second box immediately to the north. -/
def vertical (lower upper : BoxBoundary q) : BoxBoundary q where
  east := lower.east ++ upper.east
  north := upper.north
  west := upper.west ++ lower.west
  south := lower.south

variable {F : Signature Qbar q} {r s : ℕ} {allowExtras : Bool}

/-- Glue the east and west sides along a vertical seam. -/
theorem realize_horizontal {left right : BoxBoundary q}
    (first : Realization F left.tensor r allowExtras)
    (second : Realization F right.tensor s allowExtras)
    (width : left.east.length = right.west.length)
    (pair : ∀ i, rankOnePairing (left.east.get i) (right.west.get (i.rev.cast width)) ≠ 0) :
    Realization F (left.horizontal right).tensor (r + s) allowExtras := by
  let remainder := left.north ++ left.west ++ left.south
  have first' : Realization F (rankOneListTensor (left.east ++ remainder)) r allowExtras := by
    simpa only [tensor, word, remainder, List.append_assoc] using first
  let rightOutline := right.east ++ right.north ++ right.west
  have second' : Realization F (rankOneListTensor (rightOutline ++ right.south)) s allowExtras := by
    simpa only [tensor, rightOutline, word, List.append_assoc] using second
  have turn := second'.rotateListAppend rightOutline right.south
  let rightRemainder := right.south ++ right.east ++ right.north
  have aligned : Realization F (rankOneListTensor (rightRemainder ++ right.west)) s allowExtras := by
    simpa only [rightOutline, rightRemainder, List.append_assoc] using turn
  have joined := Realization.joinLists left.east right.west remainder rightRemainder width first' aligned pair
  let held := right.east ++ right.north ++ remainder
  have beforeTurn : Realization F (rankOneListTensor (right.south ++ held)) (r + s) allowExtras := by
    simpa only [held, rightRemainder, List.append_assoc] using joined
  simpa only [tensor, held, remainder, horizontal, word, List.append_assoc] using
    beforeTurn.rotateListAppend right.south held

/-- Glue the north and south sides along a horizontal seam. -/
theorem realize_vertical {lower upper : BoxBoundary q}
    (first : Realization F lower.tensor r allowExtras)
    (second : Realization F upper.tensor s allowExtras)
    (width : lower.north.length = upper.south.length)
    (pair : ∀ i, rankOnePairing (lower.north.get i) (upper.south.get (i.rev.cast width)) ≠ 0) :
    Realization F (lower.vertical upper).tensor (r + s) allowExtras := by
  let firstOutline := lower.north ++ lower.west ++ lower.south
  have first' : Realization F (rankOneListTensor (lower.east ++ firstOutline)) r allowExtras := by
    simpa only [tensor, word, firstOutline, List.append_assoc] using first
  have turn := first'.rotateListAppend lower.east firstOutline
  let lowerRemainder := lower.west ++ lower.south ++ lower.east
  have aligned : Realization F (rankOneListTensor (lower.north ++ lowerRemainder)) r allowExtras := by
    simpa only [firstOutline, lowerRemainder, List.append_assoc] using turn
  let upperRemainder := upper.east ++ upper.north ++ upper.west
  have second' : Realization F (rankOneListTensor (upperRemainder ++ upper.south)) s allowExtras := by
    simpa only [tensor, upperRemainder, word, List.append_assoc] using second
  have joined := Realization.joinLists lower.north upper.south lowerRemainder upperRemainder
    width aligned second' pair
  let held := upperRemainder ++ lower.west ++ lower.south
  have beforeTurn : Realization F (rankOneListTensor (held ++ lower.east)) (r + s) allowExtras := by
    simpa only [held, lowerRemainder, List.append_assoc] using joined
  simpa only [tensor, held, upperRemainder, vertical, word, List.append_assoc] using
    beforeTurn.rotateListAppend held lower.east

/-- The boundary of a row of identical cells, each with the same orientation. -/
def repeatRow (cell : BoxBoundary q) (width : ℕ) : BoxBoundary q where
  east := cell.east
  north := (List.replicate width cell.north).flatten
  west := cell.west
  south := (List.replicate width cell.south).flatten

/-- A positive-width row is formed by gluing the east side of each cell to the
west side of its neighbour. -/
theorem realize_repeatRow (cell : BoxBoundary q) (extra : ℕ)
    (oneCell : Realization F cell.tensor 1 allowExtras) (width : cell.east.length = cell.west.length)
    (pair : ∀ i, rankOnePairing (cell.east.get i) (cell.west.get (i.rev.cast width)) ≠ 0) :
    Realization F (cell.repeatRow (extra + 1)).tensor (extra + 1) allowExtras := by
  induction extra with
  | zero => simpa [repeatRow] using oneCell
  | succ extra ih =>
      have placed := realize_horizontal (left := cell.repeatRow (extra + 1)) (right := cell)
        ih oneCell width pair
      have boundary : (cell.repeatRow (extra + 1)).horizontal cell = cell.repeatRow (extra + 2) := by
        cases cell
        simp only [repeatRow, horizontal, BoxBoundary.mk.injEq, true_and]
        constructor
        · rw [List.replicate_succ (n := extra + 1), List.flatten_cons]
        · rw [List.replicate_succ' (n := extra + 1), List.flatten_append]
          simp
      exact boundary ▸ placed

end BoxBoundary

end Undec.SingleConstraint.RankOneClosure
