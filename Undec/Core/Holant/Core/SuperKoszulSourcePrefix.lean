module

public import Undec.Core.Holant.Core.SuperKoszulOrderPolar
public import Undec.Core.Holant.Core.SuperKoszulPrefix

/-!
# Source-order prefixes of the Koszul inversion phase

This module relates the abstract prefix formula for an inversion
polar form to the marked row-port prefixes of a bipartite code.
-/

@[expose] public section

namespace Undec.Core.Holant.Core

open Undec.Core.Holant.Statement
open scoped Classical

/-- A positional prefix sum is the sum of the corresponding list
prefix. -/
theorem sum_if_fin_lt_eq_take_sum {α : Type*}
    (entries : List α) (weight : α → ZMod 2)
    (i : Fin entries.length) :
    (∑ j : Fin entries.length,
      if j < i then weight (entries.get j) else 0) =
      ((entries.take i.val).map weight).sum := by
  classical
  rw [← Finset.sum_filter]
  simp only [Fin.lt_def]
  rw [← List.sum_take_ofFn
    (fun j : Fin entries.length => weight (entries.get j)) i.val]
  simp

/-- The source prefix of a dart is the literal prefix of the displayed
half-edge list before its unique position. -/
theorem sourcePrefixAtDart_eq_takeSum (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1)
    (bits : Fin code.edgeCount → ZMod 2)
    (dart : Dart code) :
    sourcePrefixAtDart code hleft hright bits dart =
      (((orderedDarts code).take
        ((orderedDartEquiv code hleft hright).symm dart).val).map
          (fun d => bits d.1)).sum := by
  unfold sourcePrefixAtDart
  exact sum_if_fin_lt_eq_take_sum
    (orderedDarts code) (fun d => bits d.1) _

/-- Sum of weights before the first occurrence of a list element. -/
def listPrefixSum {α : Type*} [BEq α] (entries : List α)
    (weight : α → ZMod 2) (item : α) : ZMod 2 :=
  ((entries.take (entries.idxOf item)).map weight).sum

theorem listPrefixSum_append_of_mem {α : Type*}
    [BEq α] [LawfulBEq α]
    (first second : List α) (weight : α → ZMod 2)
    (item : α) (hmem : item ∈ first) :
    listPrefixSum (first ++ second) weight item =
      listPrefixSum first weight item := by
  unfold listPrefixSum
  rw [List.idxOf_append_of_mem hmem]
  simp [List.take_append, List.idxOf_le_length]

theorem listPrefixSum_append_of_notMem {α : Type*}
    [BEq α] [LawfulBEq α]
    (first second : List α) (weight : α → ZMod 2)
    (item : α) (hnot : item ∉ first) :
    listPrefixSum (first ++ second) weight item =
      (first.map weight).sum +
        listPrefixSum second weight item := by
  unfold listPrefixSum
  rw [List.idxOf_append_of_notMem hnot]
  simp [List.take_append]
  rw [List.take_of_length_le (by simp)]

theorem listPrefixSum_map_injective {α β : Type*}
    [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (entries : List α) (map : α → β)
    (hinj : Function.Injective map)
    (weight : β → ZMod 2) (item : α) :
    listPrefixSum (entries.map map) weight (map item) =
      listPrefixSum entries (weight ∘ map) item := by
  induction entries with
  | nil => simp [listPrefixSum]
  | cons first rest ih =>
      by_cases h : first = item
      · subst first
        simp [listPrefixSum]
      · have hmap : map first ≠ map item := fun heq => h (hinj heq)
        simp only [List.map_cons, listPrefixSum,
          List.idxOf_cons_ne _ h,
          List.idxOf_cons_ne _ hmap,
          List.take_succ_cons, List.map_cons, List.sum_cons]
        exact congrArg ((weight (map first)) + ·) ih

/-- When every preceding row has even parity, the prefix in the
flattened shore list is exactly the prefix inside the row containing
the selected port. -/
theorem listPrefixSum_sidePorts_eq_rowPrefix
    {e : ℕ} (rows : List (Row e))
    (bits : Fin e → ZMod 2)
    (hnodup : (sidePorts rows).Nodup)
    (heven : ∀ row ∈ rows, rowParitySum row bits = 0)
    (row : Row e) (hrow : row ∈ rows)
    (port : Fin row.ports.length) :
    listPrefixSum (sidePorts rows) bits (row.ports.get port) =
      rowPrefixParity row bits port := by
  induction rows generalizing row with
  | nil => cases hrow
  | cons head tail ih =>
      have hdecomp : sidePorts (head :: tail) =
          head.ports ++ sidePorts tail := rfl
      have hparts := List.nodup_append.mp (hdecomp ▸ hnodup)
      rcases hparts with ⟨hheadNodup, htailNodup, hdisjoint⟩
      rcases List.mem_cons.mp hrow with heq | htail
      · subst row
        have hedge : head.ports.get port ∈ head.ports :=
          List.get_mem _ _
        rw [hdecomp,
          listPrefixSum_append_of_mem head.ports
            (sidePorts tail) bits _ hedge]
        have hidx := List.get_idxOf hheadNodup port
        unfold listPrefixSum rowPrefixParity
        rw [hidx]
        simp
      · have hedgeTail : row.ports.get port ∈ sidePorts tail := by
          simp only [sidePorts, List.mem_flatMap]
          exact ⟨row, htail, List.get_mem _ _⟩
        have hedgeNotHead : row.ports.get port ∉ head.ports := by
          intro hmem
          exact hdisjoint _ hmem _ hedgeTail rfl
        rw [hdecomp,
          listPrefixSum_append_of_notMem head.ports
            (sidePorts tail) bits _ hedgeNotHead]
        have hheadZero : (head.ports.map bits).sum = 0 :=
          (rowParitySum_eq_listSum head bits).symm.trans
            (heven head (by simp))
        rw [hheadZero, zero_add]
        exact ih htailNodup
          (fun other hmem => heven other (by simp [hmem]))
          row htail port

end Undec.Core.Holant.Core
