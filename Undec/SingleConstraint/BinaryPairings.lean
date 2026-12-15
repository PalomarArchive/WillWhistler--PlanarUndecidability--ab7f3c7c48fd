module

public import Undec.SingleConstraint.BinaryForms

/-! Pairings of the factors of an even-degree binary form. -/

@[expose] public section

namespace Undec.SingleConstraint

open scoped BigOperators

variable {K : Type} [Field K] {j : ℕ}

/-- An ordering presenting all the factor indices as pairs. -/
abbrev BinaryPairing (j : ℕ) := Fin j × Fin 2 ≃ Fin (2 * j)

/-- The product of squared determinants along a pairing of factors. -/
def binaryMatchingValue (rows : Fin (2 * j) → Fin 2 → K) (pairing : BinaryPairing j) : K :=
  ∏ i : Fin j, binaryRootDet (rows (pairing (i, 0))) (rows (pairing (i, 1))) ^ 2

theorem prod_pairingFactors {M : Type*} [CommMonoid M]
    (e : BinaryPairing j) (values : Fin (2 * j) → M) :
    (∏ i : Fin j, values (e (i, 0)) * values (e (i, 1))) = ∏ t, values t := by
  calc
    _ = ∏ i : Fin j, ∏ b : Fin 2, values (e (i, b)) :=
      Finset.prod_congr rfl fun _ _ => (Fin.prod_univ_two _).symm
    _ = ∏ p : Fin j × Fin 2, values (e p) :=
      (Fintype.prod_prod_type (fun p : Fin j × Fin 2 => values (e p))).symm
    _ = _ := Equiv.prod_comp e values

end Undec.SingleConstraint
