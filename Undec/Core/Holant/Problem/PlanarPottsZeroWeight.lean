module

public import Undec.Core.Holant.Problem.PlanarPottsCanonicalOrbitGraph

/-!
# The zero edge-weight Potts point

At edge weight zero every edge interaction is one, including loops and
parallel edges. The partition function is therefore the number of
independent spin assignments to rotation orbits.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open scoped Classical BigOperators

/-- The zero edge-weight point has one free `q`-state choice per
rotation orbit, over any commutative coefficient ring. -/
theorem planarPottsZeroWeightPoint_eq_pow
    (K : Type*) [CommRing K]
    (q : ℕ) (input : PlanarPottsInput) :
    planarPottsQPointValue K q 0 input =
      (q : K) ^ planarPottsCanonicalVertexCount input := by
  classical
  rw [planarPottsQPointValue_eq_vertexOrbitSum]
  have hfactor (first second : Fin q) :
      pottsPointMatrix (0 : K) first second = 1 := by
    by_cases h : first = second <;> simp [pottsPointMatrix, h]
  simp_rw [hfactor]
  simp only [Finset.prod_const_one, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one]
  have hcard : Fintype.card (PlanarPottsVertex input) =
      planarPottsCanonicalVertexCount input := by
    simpa only [PlanarPottsVertex, planarPottsCanonicalVertexCount,
      Fintype.card_fin] using Fintype.card_congr
        (canonicalOrbitEquiv
          (input.val.rotationPermutation input.property.1)).symm
  simp [Fintype.card_fin, hcard]

end Undec.Core.Holant.Problem
