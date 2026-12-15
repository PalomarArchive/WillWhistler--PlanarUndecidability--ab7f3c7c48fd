module

public import Undec.SingleConstraint.PlatonicNetwork

/-! The Euler bound for nonzero planar networks of alternating tiles. -/

@[expose] public section

namespace Undec.SingleConstraint

open Undec.Core.Holant.Source (MapCode)
open scoped Classical BigOperators

namespace TileIncidences

variable {ω : Qbar} {m : ℕ} {c : Code} (h : TileIncidences ω m c)

private theorem turnAtConstraint (edge : Fin c.edgeCount) :
    (c.canonicalRotation h.2 (edge, false)).2 = false ∧
      (h.evenLeg (c.canonicalRotation h.2 (edge, false)).1 ↔ ¬ h.evenLeg edge) := by
  obtain ⟨r, i, rfl⟩ := h.exists_leftPort edge
  let row := c.left.get r
  let j : Fin row.ports.length := ⟨(i.val + 1) % row.ports.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
  have turn := (c.canonicalRotation_matches h.2).1 row (List.get_mem c.left r) i
  change _ = (row.ports.get j, false) at turn
  rw [turn]
  refine ⟨rfl, ?_⟩
  change h.evenLeg ((c.left.get r).ports.get j) ↔ ¬ h.evenLeg ((c.left.get r).ports.get i)
  rw [h.evenLeg_leftPort, h.evenLeg_leftPort]
  change ((i.val + 1) % row.ports.length) % 2 = 0 ↔ i.val % 2 ≠ 0
  have arity : row.ports.length = 2 * m := h.leftArity r
  have bound := i.isLt
  change i.val < row.ports.length at bound
  by_cases wraps : i.val + 1 = row.ports.length
  · rw [wraps, Nat.mod_self]
    omega
  · rw [Nat.mod_eq_of_lt (show i.val + 1 < row.ports.length by omega)]
    omega

private theorem turnAtVariable (hω : IsPrimitiveRoot ω 3)
    (nonzero : holant (cspPalette (alternatingTile ω m)) c ≠ 0) (edge : Fin c.edgeCount) :
    (c.canonicalRotation h.2 (edge, true)).2 = true ∧
      (h.evenLeg (c.canonicalRotation h.2 (edge, true)).1 ↔ h.evenLeg edge) := by
  let r := h.variableAt edge
  let row := c.right.get r
  obtain ⟨i, hi⟩ := h.exists_rightPort edge
  let j : Fin row.ports.length := ⟨(i.val + 1) % row.ports.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
  have turn := (c.canonicalRotation_matches h.2).2.1 row (List.get_mem c.right r) i
  change c.canonicalRotation h.2 ((c.right.get r).ports.get i, true) =
    ((c.right.get r).ports.get j, true) at turn
  rw [hi] at turn
  rw [turn]
  exact ⟨rfl, h.evenLeg_iff_of_sameVariable hω nonzero (h.variableAt_rightPort r j)⟩

private theorem four_mul_orbits_le {α : Type} [Fintype α] [DecidableEq α] (p : Equiv.Perm α)
    (noShort : ∀ n : ℕ, 0 < n → n < 4 → ∀ x, (p ^ n) x ≠ x) :
    4 * Undec.Core.Holant.Source.Permutation.orbitCount p ≤ Fintype.card α := by
  have noFixed (x : α) : p x ≠ x := by simpa using noShort 1 (by decide) (by decide) x
  let _ : IsEmpty {x : α // p x = x} := ⟨fun x => noFixed x.val x.property⟩
  rw [Undec.Core.Holant.Source.Permutation.orbitCount, Fintype.card_eq_zero, add_zero]
  have long (n : ℕ) (hn : n ∈ p.cycleType) : 4 ≤ n := by
    have positive := (show 0 < 2 by decide).trans_le (Equiv.Perm.two_le_of_mem_cycleType hn)
    by_contra! short
    obtain ⟨cycle, other, decompose, disjoint, cyc, length⟩ := Equiv.Perm.mem_cycleType_iff.mp hn
    have cyclePower : cycle ^ n = 1 := by
      rw [← length, ← cyc.orderOf, pow_orderOf_eq_one]
    obtain ⟨x, moved, returned⟩ := cyc.pow_eq_one_iff.mp cyclePower
    have otherFixed : other x = x := (disjoint x).resolve_left moved
    have fixed : (p ^ n) x = x := by
      rw [decompose, disjoint.commute.mul_pow, Equiv.Perm.mul_apply,
        Equiv.Perm.pow_apply_eq_self_of_apply_eq_self otherFixed, returned]
    exact noShort n positive short x fixed
  have sized := Multiset.card_nsmul_le_sum (s := p.cycleType) (a := 4) long
  rw [nsmul_eq_mul, mul_comm] at sized
  exact sized.trans p.sum_cycleType_le

/-- A face alternates sides on each step and switches leg type on each two steps. -/
private theorem faceCount_bound (hω : IsPrimitiveRoot ω 3)
    (nonzero : holant (cspPalette (alternatingTile ω m)) c ≠ 0) :
    2 * (c.toMapCode h.2).faceCount ≤ c.edgeCount := by
  let face := (flipPerm c).trans (c.canonicalRotation h.2)
  have sideChange (dart : Dart c) : (face dart).2 = !dart.2 := by
    rcases dart with ⟨edge, side⟩
    cases side
    · exact (h.turnAtVariable hω nonzero edge).1
    · exact (h.turnAtConstraint edge).1
  have legChange (dart : Dart c) : h.evenLeg (face (face dart)).1 ↔ ¬ h.evenLeg dart.1 := by
    rcases dart with ⟨edge, side⟩
    cases side
    · let middle := face (edge, false)
      change h.evenLeg (face middle).1 ↔ ¬ h.evenLeg edge
      have middleSide : middle = (middle.1, true) := Prod.ext rfl (sideChange (edge, false))
      have changeAtEnd : h.evenLeg (face middle).1 ↔ ¬ h.evenLeg middle.1 := by
        nth_rw 1 [middleSide]
        exact (h.turnAtConstraint middle.1).2
      exact changeAtEnd.trans (not_congr (h.turnAtVariable hω nonzero edge).2)
    · let middle := face (edge, true)
      change h.evenLeg (face middle).1 ↔ ¬ h.evenLeg edge
      have middleSide : middle = (middle.1, false) := Prod.ext rfl (sideChange (edge, true))
      have unchangedAtEnd : h.evenLeg (face middle).1 ↔ h.evenLeg middle.1 := by
        nth_rw 1 [middleSide]
        exact (h.turnAtVariable hω nonzero middle.1).2
      exact unchangedAtEnd.trans (h.turnAtConstraint edge).2
  have noShort (n : ℕ) (hn : 0 < n) (short : n < 4) (dart : Dart c) : (face ^ n) dart ≠ dart := by
    intro eq
    interval_cases n
    · have side := sideChange dart
      rw [pow_one] at eq
      rw [eq] at side
      cases hd : dart.2 <;> simp [hd] at side
    · have kind := legChange dart
      rw [pow_two, Equiv.Perm.mul_apply] at eq
      rw [eq] at kind
      by_cases even : h.evenLeg dart.1
      · exact kind.mp even even
      · exact even (kind.mpr even)
    · have side : (face (face (face dart))).2 = dart.2 := by
        simpa only [pow_succ, pow_zero, one_mul, Equiv.Perm.mul_apply] using congrArg Prod.snd eq
      rw [sideChange, sideChange, sideChange] at side
      cases hd : dart.2 <;> simp [hd] at side
  let map := c.toMapCode h.2
  let permutation := map.facePermutation (c.toMapCode_wellFormed h.2)
  have intertwines (dart : Dart c) :
      c.dartNumber (face dart) = permutation (c.dartNumber dart) := by
    change c.dartNumber (face dart) = (c.toMapCode h.2).faceRotation (c.dartNumber dart)
    simp only [MapCode.faceRotation, Code.toMapCode_pairing, Code.toMapCode_rotation]
    rfl
  have sameCount := Undec.Core.Holant.Source.Permutation.orbitCount_conj_equiv c.dartNumber intertwines
  have mapCount : Undec.Core.Holant.Source.Permutation.orbitCount face = (c.toMapCode h.2).faceCount :=
    sameCount.trans (map.faceCount_eq_orbitCount (c.toMapCode_wellFormed h.2)).symm
  have count := four_mul_orbits_le face noShort
  rw [mapCount] at count
  simp only [Dart, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at count
  exact by omega

/-- A nonzero planar network with a positive number of constraints must meet the Platonic
packing bound `m·k + 12 ≤ 6·k`. -/
theorem packingBound (h : TileIncidences ω m c) (hω : IsPrimitiveRoot ω 3) (plane : c.IsPlane) (hm : 0 < m)
    (nonempty : 0 < c.left.length) (nonzero : holant (cspPalette (alternatingTile ω m)) c ≠ 0) :
    m * c.left.length + 12 ≤ 6 * c.left.length := by
  have hvariables := h.variableCount_bound hω nonzero
  have hfaces := h.faceCount_bound hω nonzero
  have hedges := h.edgeCount_eq
  have hvertices : (c.toMapCode h.2).vertexCount ≤ c.left.length + c.right.length := by
    rw [c.toMapCode_vertexCount h.2]
    simpa only [Code.vertexCount, h.1, List.isEmpty_nil, ite_true, add_zero] using
      Nat.add_le_add (List.length_filter_le _ c.left) (List.length_filter_le _ c.right)
  have heuler := ((c.isPlane_iff_toMapCode h.2).mp plane).2
  rw [MapCode.eulerCharacteristic, c.toMapCode_edgeCount h.2] at heuler
  have posEdges : 0 < c.edgeCount := by
    have := Nat.mul_pos hm nonempty
    omega
  have hcomponents : 0 < (c.toMapCode h.2).componentCount := by
    rw [c.toMapCode_componentCount h.2]
    let component := MulAction.orbitRel.Quotient
      (Subgroup.closure {c.canonicalRotation h.2, flipPerm c}) (Dart c)
    let dart : Dart c := (⟨0, posEdges⟩, false)
    let _ : Nonempty component := ⟨Quotient.mk _ dart⟩
    change 0 < Nat.card component
    exact Nat.card_pos
  omega

end TileIncidences

/-- Every planar network containing an alternating tile of at least twelve legs is zero. -/
theorem alternatingTile_vanishes {ω : Qbar} (hω : IsPrimitiveRoot ω 3) {m : ℕ} (hm : 6 ≤ m)
    {c : Code} (network : c.IsNetwork (cspPalette (alternatingTile ω m)))
    (nonempty : 0 < c.left.length) : holant (cspPalette (alternatingTile ω m)) c = 0 := by
  by_contra nonzero
  let incidence : TileIncidences ω m c := ⟨network.1, network.2.1⟩
  have bound := incidence.packingBound hω network.2.2 (by omega) nonempty nonzero
  have conflict := Nat.mul_le_mul_right c.left.length hm
  omega

/-- The full five-value clause of Theorem D. -/
theorem tileSix_for_belowFiveValues (ω : Qbar) (hω : IsPrimitiveRoot ω 3) :
    (tileSix ω).table ≠ 0 ∧
    (∀ x, (tileSix ω).table x ∈ ({0, 1, -1, ω, -ω, ω ^ 2, -(ω ^ 2)} : Set Qbar)) ∧
    ∀ b : ℕ, ¬ HasNetwork (tileSix ω) b := by
  refine ⟨alternatingTile_nonzero ω 6, alternatingTile_entries hω 6, fun _ ⟨c, network, active, _, nonzero⟩ => ?_⟩
  exact nonzero (alternatingTile_vanishes hω (m := 6) (by decide) network active)

end Undec.SingleConstraint
