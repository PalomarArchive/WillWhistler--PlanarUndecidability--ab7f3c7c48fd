module

public import Undec.Statement.Defs

/-! Monic irreducible relations over an integrally closed coordinate ring. -/

@[expose] public section

namespace Undec.SingleConstraint

open Polynomial

variable {A L : Type*} [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [Field L]

/-- With faithful coefficients, a monic irreducible polynomial vanishing
at a field element divides every polynomial relation at that element. -/
theorem dvd_of_monic_irreducible_relation (f : A →+* L) (faithful : Function.Injective f)
    (x : L) {p q : Polynomial A} (monic : p.Monic) (prime : Irreducible p)
    (root : p.eval₂ f x = 0) (relation : q.eval₂ f x = 0) : p ∣ q := by
  let E := FractionRing A
  let intoE := algebraMap A E
  let lift : E →+* L := IsFractionRing.lift faithful
  let : Algebra E L := lift.toAlgebra
  have lift_intoE : (algebraMap E L).comp intoE = f := by
    ext z
    exact IsFractionRing.lift_algebraMap faithful z
  have eval (r : Polynomial A) : aeval x (r.map intoE) = r.eval₂ f x := by
    rw [aeval_def, eval₂_map, lift_intoE]
  have hp : Irreducible (p.map intoE) :=
    (monic.irreducible_iff_irreducible_map_fraction_map (K := E)).mp prime
  have hmin : p.map intoE = minpoly E x :=
    minpoly.eq_of_irreducible_of_monic hp ((eval p).trans root) (monic.map intoE)
  apply (map_dvd_map intoE (IsFractionRing.injective A E) monic).mp
  rw [hmin]
  exact minpoly.dvd E x ((eval q).trans relation)

/-- No nonzero relation has smaller degree than a monic irreducible one. -/
theorem eq_zero_of_smaller_monic_relation (f : A →+* L) (faithful : Function.Injective f)
    (x : L) {p q : Polynomial A} (monic : p.Monic) (prime : Irreducible p)
    (root : p.eval₂ f x = 0) (relation : q.eval₂ f x = 0) (smaller : q.natDegree < p.natDegree) :
    q = 0 := by
  by_contra nonzero
  have divides := dvd_of_monic_irreducible_relation f faithful x monic prime root relation
  exact (not_lt_of_ge (Polynomial.natDegree_le_of_dvd divides nonzero)) smaller

end Undec.SingleConstraint
