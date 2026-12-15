module

public import Undec.SingleConstraint.RankOneFiveCycleValues
public import Undec.Network.RankOneCSP

/-! Support and incidence counts for equality networks over the signed five-cycle tensor. -/

@[expose] public section

namespace Undec.SingleConstraint

open scoped BigOperators

variable {c : Code} (closed : c.legs = []) (valid : c.WellFormed (cspPalette fiveCycleTensor))

include valid in
theorem fiveCycleTensor_left_arity {row : Row c.edgeCount} (hrow : row ∈ c.left) : row.ports.length = 10 :=
  Code.rankOneCSP_left_arity (fun i : Fin 10 => cycleDifference (i.val : ZMod 5)) valid hrow

include closed valid in
theorem fiveCycleTensor_edgeCount : c.edgeCount = 10 * c.left.length :=
  Code.rankOneCSP_edgeCount (fun i : Fin 10 => cycleDifference (i.val : ZMod 5)) closed valid

include closed valid in
theorem fiveCycleTensor_right_port_count : (∑ r : Fin c.right.length, (c.right.get r).ports.length) = c.edgeCount :=
  Code.rankOneCSP_right_port_count (fun i : Fin 10 => cycleDifference (i.val : ZMod 5)) closed valid

include closed valid in
/-- Every variable in a nonzero network has degree at least two and supports
a common value for the factors that meet it. -/
theorem fiveCycleTensor_exists_supported (nonzero : holant (cspPalette fiveCycleTensor) c ≠ 0) :
    ∃ a : Fin c.edgeCount → Fin 5,
      (∀ row ∈ c.right, ∀ e ∈ row.ports, ∀ e' ∈ row.ports, a e = a e') ∧
      (∀ row ∈ c.left, ∀ i : Fin row.ports.length,
        cycleDifference (i.val : ZMod 5) (a (row.ports.get i)) ≠ 0) ∧
      (∀ row ∈ c.right, 2 ≤ row.ports.length) := by
  obtain ⟨a, same, supported, right⟩ := Code.rankOneCSP_exists_supported
    (fun i : Fin 10 => cycleDifference (i.val : ZMod 5)) closed valid
    (fun i => cycleDifference_sum (i.val : ZMod 5)) nonzero
  exact ⟨a, same, fun row hrow i => by simpa only [Fin.val_cast] using supported row hrow i, right⟩

end Undec.SingleConstraint
