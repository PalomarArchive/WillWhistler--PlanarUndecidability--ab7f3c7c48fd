module

public import Undec.SingleConstraint.FiveCycleCorners
public import Undec.SingleConstraint.RankOneFiveCycle
public import Undec.SingleConstraint.RankOneNine

/-! The closed-network count for every positive power of the five-cycle tensor. -/

@[expose] public section

namespace Undec.SingleConstraint

open Undec.Core.Holant.Source (MapCode)
open scoped BigOperators

/-- A nonzero closed network of a positive power `m` with `k` constraints
satisfies `m * k + 4 ≤ 2 * k`. This is the natural-number form of the
inequality `(2 - m) * k ≥ 4`. -/
theorem fiveCyclePower_closed_count {m : ℕ} (hm : 0 < m) {c : Code}
    (network : c.IsNetwork (cspPalette (fiveCyclePower m)))
    (active : 0 < c.left.length) (nonzero : holant (cspPalette (fiveCyclePower m)) c ≠ 0) :
    m * c.left.length + 4 ≤ 2 * c.left.length := by
  classical
  obtain ⟨closed, wf, plane⟩ := network
  let f (i : Fin (5 * m)) := cycleDifference (i.val : ZMod 5)
  obtain ⟨a, constant, support, degree⟩ := Code.rankOneCSP_exists_supported f closed wf
    (fun i => cycleDifference_sum (i.val : ZMod 5)) nonzero
  have faces := five_mul_faceCount_le_of_open_cycle_support wf (5 * m)
    (dvd_mul_right 5 m) (fun _ row => Code.rankOneCSP_left_arity f wf row)
    (fun e => ((a e).val : ZMod 5))
    (fun row hrow e he e' he' => congrArg (fun x : Fin 5 => (x.val : ZMod 5))
      (constant row hrow e he e' he'))
    (fun row hrow i => (cycleDifference_ne_zero_iff _ _).mp
      (by simpa only [f, Fin.val_cast] using support row hrow i))
  have edges : c.edgeCount = 5 * (m * c.left.length) := by
    rw [← Nat.mul_assoc]
    exact Code.rankOneCSP_edgeCount f closed wf
  have edgePositive : 0 < c.edgeCount := by rw [edges]; exact Nat.mul_pos (by decide) (Nat.mul_pos hm active)
  have variableCount : 2 * c.right.length ≤ c.edgeCount := calc
    _ = ∑ _r : Fin c.right.length, 2 := by simp [Nat.mul_comm]
    _ ≤ ∑ r : Fin c.right.length, (c.right.get r).ports.length :=
      Finset.sum_le_sum (fun r _ => degree _ (List.get_mem _ r))
    _ = _ := Code.rankOneCSP_right_port_count f closed wf
  have vertices : (c.toMapCode wf).vertexCount ≤ c.left.length + c.right.length := by
    rw [c.toMapCode_vertexCount wf]
    simpa only [Code.vertexCount, closed, List.isEmpty_nil, ite_true, add_zero] using
      Nat.add_le_add (List.length_filter_le _ c.left) (List.length_filter_le _ c.right)
  have components : 0 < (c.toMapCode wf).componentCount := by
    rw [c.toMapCode_componentCount wf]
    let component := MulAction.orbitRel.Quotient
      (Subgroup.closure {c.canonicalRotation wf, flipPerm c}) (Dart c)
    let dart : Dart c := (⟨0, edgePositive⟩, false)
    let : Nonempty component := ⟨Quotient.mk _ dart⟩
    change 0 < Nat.card component
    exact Nat.card_pos
  have euler := ((c.isPlane_iff_toMapCode wf).mp plane).2
  rw [MapCode.eulerCharacteristic, c.toMapCode_edgeCount wf] at euler
  simp only [closed, List.length_nil, Nat.mul_zero, add_zero, Nat.mul_assoc] at faces
  omega

/-- The base tensor can close with no fewer than four copies. -/
theorem four_le_of_hasNetwork_fiveCycleBase {b : ℕ} (h : HasNetwork (fiveCyclePower 1) b) : 4 ≤ b := by
  obtain ⟨c, network, active, bound, nonzero⟩ := h
  have count := fiveCyclePower_closed_count Nat.one_pos network active nonzero
  omega

/-- Four copies are necessary and sufficient for a nonzero closed planar
network of the arity-five tensor. -/
theorem hasNetwork_fiveCycleBase_iff {b : ℕ} : HasNetwork (fiveCyclePower 1) b ↔ 4 ≤ b := by
  refine ⟨four_le_of_hasNetwork_fiveCycleBase, fun bound => ?_⟩
  let emb : Qbar →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have close := hasNetwork_of_real_rankOne_arity_le_nine (fiveCyclePower 1)
    (show 5 ≤ 9 by decide)
    ⟨1, fun i => cycleDifference (i.val : ZMod 5), fun x => by
      change Fin 5 → Fin 5 at x
      change (∏ i : Fin 5, cycleDifference (i.val : ZMod 5) (x i)) =
        1 * ∏ i : Fin 5, cycleDifference (i.val : ZMod 5) (x i)
      exact (one_mul _).symm⟩ (fiveCyclePower_nonzero 1) emb (fiveCyclePower_real emb 1)
  obtain ⟨network, valid, active, copies, value⟩ := close
  exact ⟨network, valid, active, copies.trans bound, value⟩

/-- Every power at least two vanishes on closed planar networks. -/
theorem fiveCyclePower_vanishes {m : ℕ} (hm : 2 ≤ m) {c : Code}
    (network : c.IsNetwork (cspPalette (fiveCyclePower m))) (active : 0 < c.left.length) :
    holant (cspPalette (fiveCyclePower m)) c = 0 := by
  by_contra nonzero
  have count := fiveCyclePower_closed_count (by omega) network active nonzero
  have large := Nat.mul_le_mul_right c.left.length hm
  omega

end Undec.SingleConstraint
