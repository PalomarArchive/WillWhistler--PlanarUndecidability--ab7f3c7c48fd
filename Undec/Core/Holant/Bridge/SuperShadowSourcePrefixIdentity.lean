module

public import Undec.Core.Holant.Bridge.SuperShadowFacePotential
public import Undec.Core.Holant.Core.SuperKoszulSourcePrefix

/-!
# Source-order prefixes equal row-local prefixes on even flows

The source order concatenates complete vertex rows. Every complete
row contributes zero on an even edge flow, leaving only the prefix
inside the row containing the selected dart.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement Undec.Core.Holant.Core
open scoped Classical

theorem sourcePrefixAtDart_eq_listPrefixSum (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1)
    (bits : Fin code.edgeCount → ZMod 2)
    (dart : Dart code) :
    sourcePrefixAtDart code hleft hright bits dart =
      listPrefixSum (orderedDarts code)
        (fun d => bits d.1) dart := by
  rw [sourcePrefixAtDart_eq_takeSum]
  unfold listPrefixSum
  let i := (orderedDartEquiv code hleft hright).symm dart
  have hget : (orderedDarts code).get i = dart := by
    exact (orderedDartEquiv code hleft hright).apply_symm_apply dart
  have hidx := List.get_idxOf
    (orderedDarts_nodup code hleft hright) i
  rw [hget] at hidx
  rw [hidx]

theorem listPrefixSum_orderedDarts_left (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (bits : Fin code.edgeCount → ZMod 2)
    (edge : Fin code.edgeCount) :
    listPrefixSum (orderedDarts code) (fun d => bits d.1)
        (edge, false) =
      listPrefixSum (sidePorts code.left) bits edge := by
  have hmem : edge ∈ sidePorts code.left :=
    List.count_pos_iff.mp (by rw [hleft edge]; omega)
  have hmem' : (edge, false) ∈
      (sidePorts code.left).map (fun x => (x, false)) := by
    simp [hmem]
  rw [orderedDarts,
    listPrefixSum_append_of_mem _ _ _ _ hmem']
  simpa [Function.comp_def] using listPrefixSum_map_injective
    (sidePorts code.left) (fun x => (x, false))
    (by intro x y h; exact congrArg Prod.fst h)
    (fun d => bits d.1) edge

theorem listPrefixSum_orderedDarts_right (code : RawCode)
    (bits : Fin code.edgeCount → ZMod 2)
    (edge : Fin code.edgeCount) :
    listPrefixSum (orderedDarts code) (fun d => bits d.1)
        (edge, true) =
      ((sidePorts code.left).map bits).sum +
        listPrefixSum (sidePorts code.right) bits edge := by
  have hnot : (edge, true) ∉
      (sidePorts code.left).map (fun x => (x, false)) := by
    simp
  rw [orderedDarts,
    listPrefixSum_append_of_notMem _ _ _ _ hnot]
  simp only [List.map_map, Function.comp_def]
  congr 1
  simpa [Function.comp_def] using listPrefixSum_map_injective
    (sidePorts code.right) (fun x => (x, true))
    (by intro x y h; exact congrArg Prod.fst h)
    (fun d => bits d.1) edge

/-- Complete even rows contribute zero to the shore's total prefix. -/
theorem sum_sidePorts_zero_of_evenRows {e : ℕ}
    (rows : List (Row e)) (bits : Fin e → ZMod 2)
    (heven : ∀ row ∈ rows, rowParitySum row bits = 0) :
    ((sidePorts rows).map bits).sum = 0 := by
  induction rows with
  | nil => simp [sidePorts]
  | cons head tail ih =>
      have hhead : (head.ports.map bits).sum = 0 :=
        (rowParitySum_eq_listSum head bits).symm.trans
          (heven head (by simp))
      have htail := ih (fun row h => heven row (by simp [h]))
      simp only [sidePorts, List.flatMap_cons,
        List.map_append, List.sum_append] at htail ⊢
      rw [hhead, htail]
      simp

/-- On an even flow, complete earlier vertex rows contribute zero,
so a dart's global source prefix equals its within-row potential. -/
theorem sourcePrefixAtDart_eq_dartPrefixPotential_of_even
    (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1)
    (bits : Fin code.edgeCount → ZMod 2)
    (heven : bits ∈ evenEdgeFlows code)
    (dart : Dart code) :
    sourcePrefixAtDart code hleft hright bits dart =
      dartPrefixPotential code hleft hright bits dart := by
  rcases dart with ⟨edge, side⟩
  have hleftNodup : (sidePorts code.left).Nodup :=
    List.nodup_iff_count_le_one.mpr
      (fun x => (hleft x).le)
  have hrightNodup : (sidePorts code.right).Nodup :=
    List.nodup_iff_count_le_one.mpr
      (fun x => (hright x).le)
  cases side with
  | false =>
      let position := (sidePortEquiv code.left hleft).symm edge
      have hedge :
          (code.left.get position.1).ports.get position.2 = edge :=
        (sidePortEquiv code.left hleft).apply_symm_apply edge
      have hlocal := listPrefixSum_sidePorts_eq_rowPrefix
        code.left bits hleftNodup heven.1
        (code.left.get position.1)
        (List.get_mem code.left position.1) position.2
      rw [hedge] at hlocal
      rw [sourcePrefixAtDart_eq_listPrefixSum
        code hleft hright bits (edge, false),
        listPrefixSum_orderedDarts_left code hleft bits edge]
      exact hlocal
  | true =>
      let position := (sidePortEquiv code.right hright).symm edge
      have hedge :
          (code.right.get position.1).ports.get position.2 = edge :=
        (sidePortEquiv code.right hright).apply_symm_apply edge
      have hlocal := listPrefixSum_sidePorts_eq_rowPrefix
        code.right bits hrightNodup heven.2
        (code.right.get position.1)
        (List.get_mem code.right position.1) position.2
      rw [hedge] at hlocal
      have hleftZero := sum_sidePorts_zero_of_evenRows
        code.left bits heven.1
      rw [sourcePrefixAtDart_eq_listPrefixSum
        code hleft hright bits (edge, true),
        listPrefixSum_orderedDarts_right code bits edge,
        hleftZero, zero_add]
      exact hlocal

end Undec.Core.Holant.Bridge
