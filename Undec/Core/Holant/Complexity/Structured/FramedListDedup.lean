module

public import Undec.Core.Holant.Complexity.Structured.FramedListFirstIndex
public import Undec.Core.Holant.Complexity.Structured.FramedListEnumerate
public import Undec.Core.Holant.Complexity.Structured.FramedListFlatten
public import Undec.Core.Holant.Complexity.Structured.FramedListSingleton
public import Undec.Core.Holant.Complexity.Structured.RetainedWordRow
public import Undec.Core.Holant.Complexity.Structured.Natural
public import Undec.Core.Holant.Complexity.Structured.Conditional

/-!
# Deduplicating a framed list

For each physical entry, compare its position with the first occurrence
of the same encoded value. Keep precisely those at their first
occurrence. The first-index, retained-row, singleton, and flatten hosts
give a standard polynomial-time TM2 program for arbitrary injective
entry encodings.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.Structured

/-- Preserve one copy of each value, in first-occurrence order. -/
noncomputable def dedupFramedList
    {α : Type} [DecidableEq α]
    (encoding : BitEncoding α) :
    Program (List α) (List α)
      (listBitEncoding encoding) (listBitEncoding encoding) := by
  let A := listBitEncoding encoding
  let I := prodBitEncoding natBitEncoding encoding
  let E := prodBitEncoding A I
  let entries : Program (List α × (ℕ × α)) (ℕ × α) E I :=
    projectSecond A I
  let original : Program (List α × (ℕ × α)) (List α) E A :=
    projectFirst A I
  let index : Program (List α × (ℕ × α)) ℕ E natBitEncoding :=
    (projectFirst natBitEncoding encoding).comp entries
  let value : Program (List α × (ℕ × α)) α E encoding :=
    (projectSecond natBitEncoding encoding).comp entries
  let first := (firstIndexFramedList encoding).comp
    (value.fanout original)
  let isFirst := equal.comp (index.fanout first)
  let retained : Program (List α × (ℕ × α)) (List α) E A :=
    (selectByBool A).comp
      (isFirst.fanout
        (((singletonFramedList encoding).comp value).fanout
          (constant E A [])))
  exact (flattenFramedList encoding).comp
    ((retainedWordRow retained).comp
      ((Program.identity A).fanout
        (enumerateFramedList encoding)))

@[simp] theorem dedupFramedList_run
    {α : Type} [DecidableEq α]
    (encoding : BitEncoding α) (values : List α) :
    (dedupFramedList encoding).run values =
      (values.mapIdx fun index value =>
        if index = values.idxOf value then [value] else []).flatten := by
  simp [dedupFramedList, List.mapIdx_eq_ofFn,
    Function.comp_def]

/-- Deduplication preserves precisely the input's distinct values. -/
theorem mem_dedupFramedList_run
    {α : Type} [DecidableEq α]
    (encoding : BitEncoding α) (values : List α) (value : α) :
    value ∈ (dedupFramedList encoding).run values ↔
      value ∈ values := by
  rw [dedupFramedList_run]
  constructor
  · intro hvalue
    obtain ⟨row, hrow, hmem⟩ := List.mem_flatten.mp hvalue
    obtain ⟨index, hindex, heq⟩ := List.mem_mapIdx.mp hrow
    by_cases hfirst : index = values.idxOf values[index]
    · simp only [ite_eq_left hfirst] at heq
      rw [← heq] at hmem
      have hv : value = values[index] := by simpa using hmem
      exact hv ▸ List.getElem_mem hindex
    · simp only [ite_eq_right hfirst] at heq
      rw [← heq] at hmem
      simp at hmem
  · intro hvalue
    have hindex : values.idxOf value < values.length :=
      List.idxOf_lt_length_iff.mpr hvalue
    have hget : values[values.idxOf value] = value :=
      List.getElem_idxOf hindex
    apply List.mem_flatten.mpr
    refine ⟨[value], ?_, by simp⟩
    apply List.mem_mapIdx.mpr
    exact ⟨values.idxOf value, hindex, by simp [hget]⟩

/-- Each distinct input value occurs exactly once in the output. -/
theorem dedupFramedList_run_nodup
    {α : Type} [DecidableEq α]
    (encoding : BitEncoding α) (values : List α) :
    ((dedupFramedList encoding).run values).Nodup := by
  rw [dedupFramedList_run, List.mapIdx_eq_ofFn,
    List.nodup_flatten]
  constructor
  · intro row hrow
    obtain ⟨index, rfl⟩ := List.mem_ofFn.mp hrow
    split_ifs <;> simp
  · rw [List.pairwise_ofFn]
    intro i j hij
    apply List.disjoint_left.mpr
    intro x hxi hxj
    have hi : i.val = values.idxOf x := by
      by_cases hfirst : i.val = values.idxOf (values.get i)
      · have hx : x = values.get i := by
          simpa only [ite_eq_left hfirst, List.mem_singleton] using hxi
        rw [hx]
        exact hfirst
      · have : x ∈ ([] : List α) := by
          simpa only [ite_eq_right hfirst] using hxi
        exact False.elim (List.not_mem_nil this)
    have hj : j.val = values.idxOf x := by
      by_cases hfirst : j.val = values.idxOf (values.get j)
      · have hx : x = values.get j := by
          simpa only [ite_eq_left hfirst, List.mem_singleton] using hxj
        rw [hx]
        exact hfirst
      · have : x ∈ ([] : List α) := by
          simpa only [ite_eq_right hfirst] using hxj
        exact False.elim (List.not_mem_nil this)
    exact (ne_of_lt hij) (Fin.ext (hi.trans hj.symm))

end Undec.Core.Holant.Complexity.Structured
