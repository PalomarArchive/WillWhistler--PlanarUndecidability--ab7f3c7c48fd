module

public import Undec.SingleConstraint.FourValueClosure
public import Undec.SingleConstraint.PauliTraceWitness

/-! The quantitative nonvanishing result on four values. -/

@[expose] public section

namespace Undec.SingleConstraint

set_option allowUnsafeReducibility true in
attribute [local reducible] encircled kleinTensor

set_option maxRecDepth 1500 in
/-- A nonzero four-value signature of positive arity admits a nonzero planar
network using at most 32 times the cube of its arity copies. -/
theorem hasNetwork_fourValues (F : Signature Qbar 4) (positive : 1 ≤ F.arity)
    (nonzero : F.table ≠ 0) : HasNetwork F (32 * F.arity ^ 3) := by
  let E := encircled F
  have width : E.arity = 2 * F.arity := by
    change F.arity + F.arity = _
    omega
  have hE : 0 < E.arity := by omega
  have balanced : ∀ a, kleinLettering.coefficient E a ≠ 0 → totalKleinDegree a = 0 := encircled_balanced F
  obtain ⟨k, kpos, kbound, σ, trace⟩ := exists_pauli_groupedTrace hE (flatTensor E)
    (flatTensor_nonzero E (encircled_nonzero F nonzero))
    (flatTensor_fixed E balanced (1, 0)) (flatTensor_fixed E balanced (0, 1))
  have bound : 2 * k ≤ 32 * F.arity ^ 3 := calc
    _ ≤ 2 * (2 * E.arity ^ 3) := Nat.mul_le_mul_left 2 kbound
    _ = _ := by rw [width]; ring
  obtain ⟨code, legal, countPos, countBound, value⟩ := hasNetwork_of_encircledTrace F positive kpos σ trace
  exact ⟨code, legal, countPos, countBound.trans bound, value⟩

end Undec.SingleConstraint
