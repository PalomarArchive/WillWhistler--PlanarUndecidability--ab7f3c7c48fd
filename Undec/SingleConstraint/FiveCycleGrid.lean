module

public import Undec.SingleConstraint.RankOneGridGeometry
public import Undec.SingleConstraint.FiveCycleGridPairings

/-! The open rectangular patch of the square of the signed five-cycle tensor. -/

@[expose] public section

namespace Undec.SingleConstraint

open Undec.Core.Holant.Diagram
open Undec.Core.Holant.Diagram.OrderedGadget
open RankOneClosure
open scoped BigOperators

namespace FiveCycleGrid

local notation "D" => cycleDifference

/-- The two horizontal bundles carry the first three factors in the row's
cyclic order. The two vertical bundles carry the next two. -/
noncomputable def cell (a : ZMod 5) : BoxBoundary 5 where
  east := [D a, D (a + 1), D (a + 2)]
  north := [D (a + 3), D (a + 4)]
  west := [D a, D (a + 1), D (a + 2)]
  south := [D (a + 3), D (a + 4)]

private theorem rotated_index (a : ZMod 5) (i : Fin 10) :
    (((i + (⟨a.val, by have := a.val_lt; omega⟩ : Fin 10)).val : ℕ) : ZMod 5) =
      (i.val : ZMod 5) + a := by
  rw [Fin.val_add]
  change (((i.val + a.val) % 10 : ℕ) : ZMod 5) = _
  rw [← ZMod.natCast_zmod_val a, ← Nat.cast_add]
  exact ZMod.val_injective 5 (by
    simp only [ZMod.val_natCast, Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 10), Nat.add_mod_mod])

private theorem cell_word (a : ZMod 5) :
    List.ofFn (fun i : Fin 10 => D ((i.val : ZMod 5) + a)) = (cell a).word := by
  simp [cell, BoxBoundary.word, List.ofFn_succ, add_comm a,
    show (1 : ZMod 5) + 1 = 2 by decide, show (2 : ZMod 5) + 1 = 3 by decide,
    show (3 : ZMod 5) + 1 = 4 by decide, show (4 : ZMod 5) + 1 = 0 by decide]

theorem realize_cell (a : ZMod 5) : Realization fiveCycleTensor (cell a).tensor 1 false := by
  let base (i : Fin 10) := D (i.val : ZMod 5)
  let shift : Fin 10 := ⟨a.val, by have := a.val_lt; omega⟩
  have tuple : base ∘ finCycle shift = fun i => D ((i.val : ZMod 5) + a) := by
    funext i
    exact congrArg D (rotated_index a i)
  have realizes : Realization fiveCycleTensor (Signature.rankOneTensor (base ∘ finCycle shift)) 1 false :=
    rotate_realization base shift
  rw [tuple] at realizes
  change Realization fiveCycleTensor (rankOneListTensor ((cell a).word)) 1 false
  rw [← cell_word, rankOneListTensor_ofFn]
  exact realizes

private theorem reversed_pairs {xs ys : List (Fin 5 → Qbar)} (width : xs.length = ys.length)
    (h : List.Forall₂ (fun f g => rankOnePairing f g ≠ 0) xs ys.reverse) (i : Fin xs.length) :
    rankOnePairing (xs.get i) (ys.get (i.rev.cast width)) ≠ 0 := by
  have ir : i.val < ys.reverse.length := by simpa only [List.length_reverse, ← width] using i.isLt
  have hi : (i.rev.cast width).val = ys.length - 1 - i.val := by
    rw [Fin.val_cast, Fin.val_rev, ← width]
    omega
  simpa only [List.get_eq_getElem, List.getElem_reverse, hi] using h.get i.isLt ir

/-- The boundary of one row with `width` cells, all using the same rotation. -/
noncomputable def row (a : ZMod 5) (width : ℕ) : BoxBoundary 5 := (cell a).repeatRow width

theorem realize_row (a : ZMod 5) (extra : ℕ) :
    Realization fiveCycleTensor (row a (extra + 1)).tensor (extra + 1) false := by
  apply BoxBoundary.realize_repeatRow (cell a) extra (realize_cell a) rfl
  exact reversed_pairs rfl (fiveCycleGrid_horizontal_pairings_ne_zero a)

/-- The boundary of a rectangle with `extraRows + 1` rows, numbering upwards
from `bottom`. -/
noncomputable def rectangle (bottom : ZMod 5) (width : ℕ) : ℕ → BoxBoundary 5
  | 0 => row bottom width
  | extraRows + 1 =>
      (rectangle bottom width extraRows).vertical (row (bottom + ((extraRows + 1 : ℕ) : ZMod 5)) width)

@[simp] theorem north_rectangle (bottom : ZMod 5) (width extraRows : ℕ) :
    (rectangle bottom width extraRows).north = (row (bottom + (extraRows : ZMod 5)) width).north := by
  cases extraRows <;> simp [rectangle, BoxBoundary.vertical]

@[simp] theorem south_rectangle (bottom : ZMod 5) (width extraRows : ℕ) :
    (rectangle bottom width extraRows).south = (row bottom width).south := by
  induction extraRows with
  | zero => rfl
  | succ extraRows ih => simpa only [rectangle, BoxBoundary.vertical] using ih

private theorem realize_rectangle_step (bottom : ZMod 5) (width extraRows r : ℕ)
    (lower : Realization fiveCycleTensor (rectangle bottom (width + 1) extraRows).tensor r false) :
    Realization fiveCycleTensor (rectangle bottom (width + 1) (extraRows + 1)).tensor
      (r + (width + 1)) false := by
  let current := bottom + (extraRows : ZMod 5)
  let above := bottom + ((extraRows + 1 : ℕ) : ZMod 5)
  let lowerBoundary := rectangle bottom (width + 1) extraRows
  let upperBoundary := row above (width + 1)
  have step : above = current + 1 := by simp [above, current, add_assoc]
  have next_three : above + 3 = current + 4 := by rw [step, add_assoc]; rfl
  have next_four : above + 4 = current := by
    rw [step, add_assoc, show (1 : ZMod 5) + 4 = 0 by decide, add_zero]
  have pair : List.Forall₂ (fun f g => rankOnePairing f g ≠ 0) lowerBoundary.north upperBoundary.south.reverse := by
    simpa only [lowerBoundary, upperBoundary, north_rectangle, row, cell, BoxBoundary.repeatRow,
      next_three, next_four] using fiveCycleGrid_vertical_pairings_ne_zero current (width + 1)
  have seamWidth : lowerBoundary.north.length = upperBoundary.south.length := by
    simpa only [List.length_reverse] using pair.length_eq
  exact BoxBoundary.realize_vertical lower (realize_row above width) seamWidth (reversed_pairs seamWidth pair)

/-- Each rectangle is a planar composition of the prescribed cells and has no
internal tensors other than its copies of the square. -/
theorem realize_rectangle (bottom : ZMod 5) (extraCols extraRows : ℕ) :
    Realization fiveCycleTensor (rectangle bottom (extraCols + 1) extraRows).tensor
      ((extraRows + 1) * (extraCols + 1)) false := by
  induction extraRows with
  | zero => simpa only [rectangle, Nat.zero_add, Nat.one_mul] using realize_row bottom extraCols
  | succ extraRows ih => simpa only [Nat.succ_mul] using realize_rectangle_step bottom extraCols extraRows _ ih

private theorem east_length (a : ZMod 5) (w h : ℕ) : (rectangle a w h).east.length = 3 * (h + 1) := by
  induction h with
  | zero => simp [rectangle, row, BoxBoundary.repeatRow, cell]
  | succ h ih => simp [rectangle, BoxBoundary.vertical, row, BoxBoundary.repeatRow, cell, ih]; omega

private theorem west_length (a : ZMod 5) (w h : ℕ) : (rectangle a w h).west.length = 3 * (h + 1) := by
  induction h with
  | zero => simp [rectangle, row, BoxBoundary.repeatRow, cell]
  | succ h ih => simp [rectangle, BoxBoundary.vertical, row, BoxBoundary.repeatRow, cell, ih]; omega

/-- A rectangle has three exposed ports per row on either vertical side and
two per column on either horizontal side. -/
theorem rectangle_arity (a : ZMod 5) (w h : ℕ) :
    (rectangle a w h).tensor.arity = 6 * (h + 1) + 4 * w := by
  change (rectangle a w h).word.length = _
  simp only [BoxBoundary.word, List.length_append, east_length, west_length,
    north_rectangle, south_rectangle, row, BoxBoundary.repeatRow, cell, List.length_flatten,
    List.map_replicate, List.length_cons, List.length_nil, Nat.zero_add, List.sum_replicate_nat]
  omega

private theorem row_factor (a : ZMod 5) (width : ℕ) {f : Fin 5 → Qbar} (h : f ∈ (row a width).word) :
    ∃ z, f = D z := by
  have of_repeat {l : List (Fin 5 → Qbar)} (h : f ∈ (List.replicate width l).flatten) : f ∈ l := by
    obtain ⟨block, member, atBlock⟩ := List.mem_flatten.mp h
    exact (List.eq_of_mem_replicate member) ▸ atBlock
  change f ∈ [D a, D (a + 1), D (a + 2)] ++
    (List.replicate width [D (a + 3), D (a + 4)]).flatten ++
    [D a, D (a + 1), D (a + 2)] ++ (List.replicate width [D (a + 3), D (a + 4)]).flatten at h
  simp only [List.append_assoc, List.mem_append] at h
  have h' : f ∈ [D a, D (a + 1), D (a + 2)] ∨ f ∈ [D (a + 3), D (a + 4)] := by
    rcases h with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (of_repeat h)
    · exact Or.inl h
    · exact Or.inr (of_repeat h)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h'
  rcases h' with (h | h | h) | (h | h) <;> exact ⟨_, h⟩

private theorem rectangle_factor (bottom : ZMod 5) (width extraRows : ℕ) {f : Fin 5 → Qbar}
    (member : f ∈ (rectangle bottom width extraRows).word) : ∃ z, f = D z := by
  induction extraRows with
  | zero => exact row_factor bottom width member
  | succ extraRows ih =>
      let lower := rectangle bottom width extraRows
      let upper := row (bottom + ((extraRows + 1 : ℕ) : ZMod 5)) width
      change f ∈ (lower.vertical upper).word at member
      have oneSide : f ∈ lower.word ∨ f ∈ upper.word := by
        simp only [BoxBoundary.word, BoxBoundary.vertical, List.mem_append] at *
        tauto
      exact oneSide.elim ih (row_factor _ _)

private theorem rectangle_entry_one (bottom : ZMod 5) (width extraRows : ℕ) :
    ∃ pin, (rectangle bottom width extraRows).tensor.table pin = 1 := by
  let B := rectangle bottom width extraRows
  have entry (i : Fin B.word.length) : ∃ x, B.word.get i x = 1 := by
    obtain ⟨a, ha⟩ := rectangle_factor bottom width extraRows (List.get_mem B.word i)
    refine ⟨⟨a.val, a.val_lt⟩, ?_⟩
    rw [ha]
    exact cycleDifference_eq_one _ _ (ZMod.natCast_zmod_val a)
  choose pin hpin using entry
  refine ⟨pin, ?_⟩
  change (∏ i : Fin B.word.length, B.word.get i (pin i)) = 1
  exact Finset.prod_eq_one (fun i _ => hpin i)

/-- The square patch of side `L` is planar, has `L²` copies of the original
square tensor, and has a nonzero value at some assignment to its `10L` ports. -/
theorem exists_square (L : ℕ) (positive : 0 < L) :
    ∃ g : OrderedGadget Qbar 5 (10 * L), g.IsComponentwiseOuterPlane ∧
      HasCopies g fiveCycleTensor (L * L) false ∧ ∃ pin, g.evaluate pin ≠ 0 := by
  obtain ⟨extra, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L ≠ 0)
  obtain ⟨g, planar, copies, scalar, scalar_ne, value⟩ := realize_rectangle 0 extra extra
  have width : (rectangle 0 (extra + 1) extra).tensor.arity = 10 * (extra + 1) := by
    rw [rectangle_arity]
    omega
  obtain ⟨pin, pinValue⟩ := rectangle_entry_one 0 (extra + 1) extra
  let boundaryPin := pin ∘ Fin.revPerm
  refine ⟨g.castPortCount width, castPortCount_isComponentwiseOuterPlane _ _ planar,
    copies.cast width, boundaryPin ∘ Fin.cast width.symm, ?_⟩
  rw [evaluate_castPortCount]
  have eq : (boundaryPin ∘ Fin.cast width.symm) ∘ Fin.cast width = boundaryPin := by
    funext i
    rfl
  rw [eq, value]
  have evalPin : boundaryPin ∘ Fin.revPerm = pin := by
    funext i
    simp [boundaryPin]
  rwa [evalPin, pinValue, mul_one]

end FiveCycleGrid

end Undec.SingleConstraint
