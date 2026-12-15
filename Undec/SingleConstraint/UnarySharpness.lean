module

public import Undec.Network.RankOneCSP
public import Undec.SingleConstraint.SmallArityPowers
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! Primitive-root unary tensors attain the three- and four-value bounds. -/

@[expose] public section

namespace Undec.SingleConstraint

open scoped BigOperators Classical
open Code (rankOneCSP_uniform_factors_value rankOneCSP_right_port_count rankOneCSP_edgeCount)

variable {q : ℕ}

/-- The unary tensor whose values are the successive powers of a root of unity. -/
noncomputable def rootUnary (q : ℕ) (ζ : Qbar) : Signature Qbar q :=
  Signature.rankOneTensor (fun (_ : Fin 1) x => ζ ^ x.val)

@[simp] theorem rootUnary_arity (ζ : Qbar) : (rootUnary q ζ).arity = 1 := rfl

@[simp] theorem rootUnary_table (ζ : Qbar) (x : Fin 1 → Fin q) :
    (rootUnary q ζ).table x = ζ ^ (x 0).val := by
  simp [rootUnary, Signature.rankOneTensor]

theorem rootUnary_nonzero (ζ : Qbar) (pos : 0 < q) : (rootUnary q ζ).table ≠ 0 := by
  intro zero
  have entry := congrFun zero (fun _ => (⟨0, pos⟩ : Fin q))
  simp at entry

private theorem primitive_powerSum {ζ : Qbar} (primitive : IsPrimitiveRoot ζ q) (j : ℕ) :
    (∑ x : Fin q, (ζ ^ x.val) ^ j) = if q ∣ j then (q : Qbar) else 0 := by
  have entry (x : Fin q) : (ζ ^ x.val) ^ j = (ζ ^ j) ^ x.val := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  simp only [entry]
  by_cases div : q ∣ j
  · simp [(primitive.pow_eq_one_iff_dvd j).mpr div, div]
  · have unit : ζ ^ j ≠ 1 := fun h => div ((primitive.pow_eq_one_iff_dvd j).mp h)
    have power : (ζ ^ j) ^ q = 1 := by
      rw [← pow_mul, Nat.mul_comm j q, pow_mul, primitive.pow_eq_one, one_pow]
    rw [ite_eq_right div, Fin.sum_univ_eq_sum_range]
    apply eq_zero_of_ne_zero_of_mul_left_eq_zero (sub_ne_zero_of_ne unit.symm)
    rw [mul_neg_geom_sum, power, sub_self]

/-- Any nonzero closed network of the root unary has a multiple of the
root order in constraint copies. This bound even applies to crossing networks. -/
theorem rootUnary_dvd_copies {ζ : Qbar} (primitive : IsPrimitiveRoot ζ q) {c : Code}
    (closed : c.legs = []) (valid : c.WellFormed (cspPalette (rootUnary q ζ)))
    (nonzero : holant (cspPalette (rootUnary q ζ)) c ≠ 0) : q ∣ c.left.length := by
  have formula := rankOneCSP_uniform_factors_value (n := 1) (fun x => ζ ^ x.val) closed valid
  change holant (cspPalette (rootUnary q ζ)) c =
    ∏ r : Fin c.right.length, ∑ x : Fin q, (ζ ^ x.val) ^ (c.right.get r).ports.length at formula
  have each (r : Fin c.right.length) : q ∣ (c.right.get r).ports.length := by
    by_contra div
    apply nonzero
    rw [formula]
    exact Finset.prod_eq_zero (Finset.mem_univ r)
      ((primitive_powerSum primitive _).trans (ite_eq_right div))
  have count := rankOneCSP_right_port_count (fun (_ : Fin 1) (x : Fin q) => ζ ^ x.val) closed valid
  have left := rankOneCSP_edgeCount (fun (_ : Fin 1) (x : Fin q) => ζ ^ x.val) closed valid
  simpa only [count, left, one_mul] using
    (Finset.dvd_sum (s := Finset.univ) (fun r (_ : r ∈ Finset.univ) => each r))

/-- The unary powers of a primitive root have a nonzero planar network
with at most `b` copies exactly when its order is at most `b`. -/
theorem hasNetwork_rootUnary_iff {ζ : Qbar} {b : ℕ} (primitive : IsPrimitiveRoot ζ q)
    (pos : 0 < q) : HasNetwork (rootUnary q ζ) b ↔ q ≤ b := by
  constructor
  · rintro ⟨c, ⟨closed, valid, _⟩, positive, count, nonzero⟩
    exact (Nat.le_of_dvd positive (rootUnary_dvd_copies primitive closed valid nonzero)).trans count
  · intro enough
    let f (x : Fin 1 → Fin q) : Qbar := ζ ^ (x 0).val
    have same : (⟨1, f⟩ : Signature Qbar q) = rootUnary q ζ := by
      unfold rootUnary
      apply congrArg (Signature.mk 1)
      funext s
      simp [f]
    have h : (∑ x : Fin q, f (fun _ => x) ^ q) ≠ 0 := by
      change (∑ x : Fin q, (ζ ^ x.val) ^ q) ≠ 0
      rw [primitive_powerSum primitive q, ite_eq_left (dvd_refl q)]
      exact Nat.cast_ne_zero.mpr pos.ne'
    obtain ⟨c, network, positive, count, nonzero⟩ := same ▸ (closed_unary_power f pos h).hasNetwork pos
    exact ⟨c, network, positive, count.trans enough, nonzero⟩

/-- The three-copy upper bound is attained by a unary tensor on three values. -/
theorem three_copy_bound_sharp :
    ∃ F : Signature Qbar 3, F.arity = 1 ∧ F.table ≠ 0 ∧ ∀ b, HasNetwork F b ↔ 3 ≤ b := by
  obtain ⟨ζ, primitive⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Qbar 3
  exact ⟨rootUnary 3 ζ, rfl, rootUnary_nonzero ζ (by decide), fun _ => hasNetwork_rootUnary_iff primitive (by decide)⟩

/-- The four-copy unary bound is attained by a unary tensor on four values. -/
theorem four_copy_unary_bound_sharp :
    ∃ F : Signature Qbar 4, F.arity = 1 ∧ F.table ≠ 0 ∧ ∀ b, HasNetwork F b ↔ 4 ≤ b := by
  obtain ⟨ζ, primitive⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Qbar 4
  exact ⟨rootUnary 4 ζ, rfl, rootUnary_nonzero ζ (by decide), fun _ => hasNetwork_rootUnary_iff primitive (by decide)⟩

end Undec.SingleConstraint
