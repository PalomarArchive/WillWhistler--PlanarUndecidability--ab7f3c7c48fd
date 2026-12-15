module

public import Undec.Core.Holant.Complexity.Structured.IndexedRetainedWordRow
public import Undec.Core.Holant.Complexity.Structured.FramedListFlatten
public import Undec.Core.Holant.Complexity.Structured.FramedListSingleton
public import Undec.Core.Holant.Complexity.Structured.FramedListAppend
public import Undec.Core.Holant.Complexity.Structured.FramedList
public import Undec.Core.Holant.Complexity.Structured.Natural
public import Undec.Core.Holant.Complexity.Structured.Conditional
public import Undec.Core.Holant.Complexity.Structured.ProductRouting

/-!
# Source-paid bounded adjacent paths

The two endpoint numbers may be large, but the output is drawn only from
indices of a supplied framed list. The program emits those indices lying
inside the requested interval using the standard indexed-row TM2, then
reverses and joins the two paths.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.Structured

/-- Encode the endpoints of the bounded path. -/
protected abbrev endpointEncoding :=
  prodBitEncoding natBitEncoding natBitEncoding

/-- Encode the endpoints and the framed source table. -/
protected abbrev pathInputEncoding :=
  prodBitEncoding Structured.endpointEncoding (listBitEncoding natBitEncoding)

open Undec.Core.Holant.Complexity.Structured (endpointEncoding pathInputEncoding)

private theorem flatten_map_if_eq_filter
    {α β : Type} (values : List α) (f : α → β)
    (predicate : β → Prop) [DecidablePred predicate] :
    (values.map fun value =>
      if predicate (f value) then [f value] else []).flatten =
      (values.map f).filter (fun value => decide (predicate value)) := by
  induction values with
  | nil => rfl
  | cons value rest ih =>
      by_cases h : predicate (f value) <;> simp [h, ih]

private theorem decide_and_bool (a b : Prop)
    [Decidable a] [Decidable b] :
    decide (a ∧ b) = (decide a && decide b) := by
  cases ha : decide a <;> cases hb : decide b <;> simp_all

/-- Select framed indices in `[lower, upper)` or `(lower, upper)`.
The outer traversal is paid for by physical input frames. -/
noncomputable def boundedTableIndices (strictLower : Bool) :
    Program ((ℕ × ℕ) × List ℕ) (List ℕ)
      pathInputEncoding (listBitEncoding natBitEncoding) := by
  let indexedEncoding := prodBitEncoding natBitEncoding natBitEncoding
  let clientInputEncoding :=
    prodBitEncoding endpointEncoding indexedEncoding
  let retained :=
    projectFirst endpointEncoding indexedEncoding
  let indexed :=
    projectSecond endpointEncoding indexedEncoding
  let lower :=
    (projectFirst natBitEncoding natBitEncoding).comp retained
  let upper :=
    (projectSecond natBitEncoding natBitEncoding).comp retained
  let current :=
    (projectFirst natBitEncoding natBitEncoding).comp indexed
  let lowerOK : Program ((ℕ × ℕ) × (ℕ × ℕ)) Bool
      clientInputEncoding boolBitEncoding :=
    if strictLower then
      lessThan.comp (lower.fanout current)
    else
      (ofFiniteDomain boolBitEncoding boolBitEncoding not).comp
        (lessThan.comp (current.fanout lower))
  let upperOK := lessThan.comp (current.fanout upper)
  let both := ofFiniteDomain
    (prodBitEncoding boolBitEncoding boolBitEncoding)
    boolBitEncoding (fun flags : Bool × Bool => flags.1 && flags.2)
  let predicate := both.comp (lowerOK.fanout upperOK)
  let singleton := (singletonFramedList natBitEncoding).comp current
  let empty := constant clientInputEncoding
    (listBitEncoding natBitEncoding) ([] : List ℕ)
  let client := (selectByBool (listBitEncoding natBitEncoding)).comp
    (predicate.fanout (singleton.fanout empty))
  exact (flattenFramedList natBitEncoding).comp
    (indexedRetainedWordRow client)

theorem boundedTableIndices_run (strictLower : Bool)
    (lower upper : ℕ) (table : List ℕ) :
    (boundedTableIndices strictLower).run ((lower, upper), table) =
      (List.range table.length).filter
        (fun index =>
          (if strictLower then lower < index else lower ≤ index) ∧
            index < upper) := by
  cases strictLower <;>
    simp [boundedTableIndices, List.mapIdx_eq_ofFn,
      List.ofFn_eq_map]
  · simpa only [List.map_coe_finRange_eq_range, decide_and_bool] using
      (flatten_map_if_eq_filter (List.finRange table.length)
        Fin.val (fun index => lower ≤ index ∧ index < upper))
  · simpa only [List.map_coe_finRange_eq_range, decide_and_bool] using
      (flatten_map_if_eq_filter (List.finRange table.length)
        Fin.val (fun index => lower < index ∧ index < upper))

/-- A bounded path with the same palindrome order as the recursive
adjacent-word construction: descend from `upper-1` to `lower`, then
ascend from `lower+1` to `upper-1`. -/
noncomputable def boundedTableSwapPath :
    Program ((ℕ × ℕ) × List ℕ) (List ℕ)
      pathInputEncoding (listBitEncoding natBitEncoding) :=
  (appendFramedList natBitEncoding).comp
    (((reverseFramedList natBitEncoding).comp
        (boundedTableIndices false)).fanout
      (boundedTableIndices true))

theorem boundedTableSwapPath_run
    (lower upper : ℕ) (table : List ℕ) :
    boundedTableSwapPath.run ((lower, upper), table) =
      ((List.range table.length).filter
        (fun index => lower ≤ index ∧ index < upper)).reverse ++
      (List.range table.length).filter
        (fun index => lower < index ∧ index < upper) := by
  simp [boundedTableSwapPath, boundedTableIndices_run]

/-- Sort a pair of binary endpoints by one canonical comparison. -/
noncomputable def orderTableEndpoints :
    Program (ℕ × ℕ) (ℕ × ℕ)
      endpointEncoding endpointEncoding :=
  (selectByBool endpointEncoding).comp
    (lessThan.fanout
      ((Program.identity endpointEncoding).fanout
        (swapProduct natBitEncoding natBitEncoding)))

@[simp] theorem orderTableEndpoints_run (first second : ℕ) :
    orderTableEndpoints.run (first, second) =
      if first < second then (first, second) else (second, first) := by
  simp [orderTableEndpoints]

/-- The source-paid adjacent transposition path for endpoints in either
order. For endpoints outside the framed table it remains a total,
truncated list function. -/
noncomputable def tableTranspositionPath :
    Program ((ℕ × ℕ) × List ℕ) (List ℕ)
      pathInputEncoding (listBitEncoding natBitEncoding) :=
  boundedTableSwapPath.comp
    (orderTableEndpoints.mapFirst (listBitEncoding natBitEncoding))

theorem tableTranspositionPath_run
    (first second : ℕ) (table : List ℕ) :
    tableTranspositionPath.run ((first, second), table) =
      let lower := min first second
      let upper := max first second
      ((List.range table.length).filter
        (fun index => lower ≤ index ∧ index < upper)).reverse ++
      (List.range table.length).filter
        (fun index => lower < index ∧ index < upper) := by
  simp only [tableTranspositionPath, Program.comp_run,
    Program.mapFirst_run, orderTableEndpoints_run]
  split_ifs with h
  · rw [boundedTableSwapPath_run]
    simp only [min_eq_left h.le, max_eq_right h.le]
  · have hle : second ≤ first := Nat.le_of_not_gt h
    rw [boundedTableSwapPath_run]
    simp only [min_eq_right hle, max_eq_left hle]

theorem tableTranspositionPath_length_le
    (first second : ℕ) (table : List ℕ) :
    (tableTranspositionPath.run ((first, second), table)).length ≤
      2 * table.length := by
  rw [tableTranspositionPath_run]
  dsimp only
  simp only [List.length_append, List.length_reverse]
  have hclosed := List.length_filter_le
    (fun index => min first second ≤ index ∧
      index < max first second) (List.range table.length)
  have hopen := List.length_filter_le
    (fun index => min first second < index ∧
      index < max first second) (List.range table.length)
  simp only [List.length_range] at hclosed hopen
  omega

theorem tableTranspositionPath_mem_lt
    (first second : ℕ) (table : List ℕ)
    {slot : ℕ}
    (hslot : slot ∈ tableTranspositionPath.run
      ((first, second), table)) :
    slot < table.length := by
  rw [tableTranspositionPath_run] at hslot
  dsimp only at hslot
  rcases List.mem_append.mp hslot with hleft | hright
  · have hfilter := List.mem_reverse.mp hleft
    exact List.mem_range.mp (List.mem_of_mem_filter hfilter)
  · exact List.mem_range.mp (List.mem_of_mem_filter hright)

end Undec.Core.Holant.Complexity.Structured
