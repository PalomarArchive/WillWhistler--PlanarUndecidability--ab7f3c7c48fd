module

public import Undec.Core.Holant.Problem.PlanarPottsOrbitGraphValue
public import Mathlib.Algebra.Polynomial.Basic

/-!
# The one-state Potts point

One spin state leaves exactly one assignment on all vertex orbits.
Every graph edge, including a loop or parallel occurrence, therefore
contributes the same factor `1 + v`.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open scoped Classical BigOperators
open Polynomial

/-- The entire one-state spin polynomial is the binomial edge
product, before choosing any coefficient ring or fixed point. -/
theorem planarPottsQPolynomial_one
    (input : PlanarPottsInput) :
    planarPottsQPolynomial 1 input =
      (1 + X) ^ (planarPottsEdgeRepresentatives input.val).card := by
  classical
  unfold planarPottsQPolynomial
  have hrotation
      (colour : Fin input.val.dartCount → Fin 1) :
      ∀ dart, colour (input.val.rotation dart) = colour dart := by
    intro dart
    exact Subsingleton.elim _ _
  have hedge
      (colour : Fin input.val.dartCount → Fin 1)
      (dart : Fin input.val.dartCount) :
      planarPottsQEdgePolynomial 1 input.val colour dart = 1 + X := by
    have heq : colour (input.val.pairing dart) = colour dart :=
      Subsingleton.elim _ _
    simp [planarPottsQEdgePolynomial, heq]
  simp_rw [ite_eq_left (hrotation _), hedge]
  simp

/-- The zero-state polynomial is identically zero on the official
nonempty source. -/
theorem planarPottsQPolynomial_zero
    (input : PlanarPottsInput) :
    planarPottsQPolynomial 0 input = 0 := by
  classical
  unfold planarPottsQPolynomial
  let dart : Fin input.val.dartCount :=
    ⟨0, input.property.2.1⟩
  have hempty : IsEmpty (Fin input.val.dartCount → Fin 0) :=
    ⟨fun colour => Fin.elim0 (colour dart)⟩
  simp

/-- The one-state fixed-field Potts point is a single power of the
edge interaction. -/
theorem planarPottsOneStatePoint_eq_pow
    (K : Type*) [CommRing K]
    (v : K) (input : PlanarPottsInput) :
    planarPottsQPointValue K 1 v input =
      (1 + v) ^ (planarPottsEdgeRepresentatives input.val).card := by
  classical
  rw [planarPottsQPointValue_eq_vertexOrbitSum]
  have hfactor (spin : Permutation.OrbitQuotient
      (input.val.rotationPermutation input.property.1) → Fin 1)
      (dart : Fin input.val.dartCount) :
      pottsPointMatrix v (spin ⟦dart⟧)
        (spin ⟦input.val.pairing dart⟧) = 1 + v := by
    have heq : spin ⟦dart⟧ =
        spin ⟦input.val.pairing dart⟧ :=
      Subsingleton.elim _ _
    simp [pottsPointMatrix, heq]
  simp_rw [hfactor]
  simp

/-- The zero-state point vanishes on the official nonempty plane-map
source, regardless of its edge weight. -/
theorem planarPottsZeroStatePoint_eq_zero
    (K : Type*) [CommRing K]
    (v : K) (input : PlanarPottsInput) :
    planarPottsQPointValue K 0 v input = 0 := by
  classical
  rw [planarPottsQPointValue_eq_vertexOrbitSum]
  let dart : Fin input.val.dartCount :=
    ⟨0, input.property.2.1⟩
  have hempty : IsEmpty
      (Permutation.OrbitQuotient
        (input.val.rotationPermutation input.property.1) → Fin 0) :=
    ⟨fun spin => Fin.elim0 (spin ⟦dart⟧)⟩
  simp

end Undec.Core.Holant.Problem
