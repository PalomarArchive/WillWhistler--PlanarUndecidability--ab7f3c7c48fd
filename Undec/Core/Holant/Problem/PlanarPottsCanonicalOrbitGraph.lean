module

public import Undec.Core.Holant.Problem.PlanarPottsOrbitGraphValue
public import Undec.Core.Holant.Source.PermutationCanonicalOrbitNumbering

/-!
# Potts value on the canonically numbered orbit graph

The graph vertices are numbered by the positions of the least-numbered
darts in the public rotation cycles. This removes the arbitrary finite
equivalence used by the first semantic orbit-graph comparison. A
standard-TM2 printer for these numeric graph rows is a further step.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open Undec.Core.Holant.Statement
open scoped Classical BigOperators

/-- The canonical vertex count of a public plane map. -/
noncomputable def planarPottsCanonicalVertexCount
    (input : PlanarPottsInput) : ℕ :=
  (canonicalOrbitSeeds
    (input.val.rotationPermutation input.property.1)).length

/-- The canonical graph edges, retaining every selected paired-dart
occurrence, including loops and parallel edges. -/
noncomputable def planarPottsCanonicalEdges
    (input : PlanarPottsInput) :
    List (Fin (planarPottsCanonicalVertexCount input) ×
      Fin (planarPottsCanonicalVertexCount input)) :=
  (planarPottsEdgeRepresentatives input.val).toList.map
    (fun dart =>
      (canonicalOrbitIndex
        (input.val.rotationPermutation input.property.1) dart,
       canonicalOrbitIndex
        (input.val.rotationPermutation input.property.1)
        (input.val.pairing dart)))

/-- The graph-matrix code using the canonical rotation-orbit numbers. -/
noncomputable def planarPottsCanonicalGraphCode
    (input : PlanarPottsInput) : GraphMatrix.Code :=
  GraphMatrix.ofEdges
    (planarPottsCanonicalVertexCount input)
    (planarPottsCanonicalEdges input)

private theorem planarPottsCanonicalEdges_weight_prod
    (K : Type*) [CommRing K]
    (q : ℕ) (v : K) (input : PlanarPottsInput)
    (assignment : Fin (planarPottsCanonicalVertexCount input) → Fin q) :
    (∏ edge : Fin (planarPottsCanonicalEdges input).length,
      pottsPointMatrix v
        (assignment ((planarPottsCanonicalEdges input)[edge].1))
        (assignment ((planarPottsCanonicalEdges input)[edge].2))) =
      ∏ dart ∈ planarPottsEdgeRepresentatives input.val,
        pottsPointMatrix v
          (assignment (canonicalOrbitIndex
            (input.val.rotationPermutation input.property.1) dart))
          (assignment (canonicalOrbitIndex
            (input.val.rotationPermutation input.property.1)
            (input.val.pairing dart))) := by
  classical
  let factor : Fin input.val.dartCount → K := fun dart =>
    pottsPointMatrix v
      (assignment (canonicalOrbitIndex
        (input.val.rotationPermutation input.property.1) dart))
      (assignment (canonicalOrbitIndex
        (input.val.rotationPermutation input.property.1)
        (input.val.pairing dart)))
  let edgeFactor :
      (Fin (planarPottsCanonicalVertexCount input) ×
        Fin (planarPottsCanonicalVertexCount input)) → K :=
    fun edge => pottsPointMatrix v
      (assignment edge.1) (assignment edge.2)
  simp_rw [Fin.getElem_fin]
  change (∏ edge : Fin (planarPottsCanonicalEdges input).length,
      edgeFactor ((planarPottsCanonicalEdges input)[edge.val])) =
    (planarPottsEdgeRepresentatives input.val).prod factor
  rw [Fin.prod_univ_fun_getElem]
  simp only [planarPottsCanonicalEdges, List.map_map]
  simpa only [factor, edgeFactor, Function.comp_def] using
    (Finset.prod_map_toList
      (planarPottsEdgeRepresentatives input.val) factor)

/-- The fixed-field Potts point equals the fixed interaction-matrix
value on the canonically numbered public orbit graph. -/
theorem planarPottsQPointValue_eq_canonicalGraphMatrix
    (K : Type*) [CommRing K]
    (q : ℕ) (v : K) (input : PlanarPottsInput) :
    planarPottsQPointValue K q v input =
      GraphMatrix.value (pottsPointMatrix (q := q) v)
        (planarPottsCanonicalGraphCode input) := by
  classical
  rw [planarPottsQPointValue_eq_vertexOrbitSum]
  unfold planarPottsCanonicalGraphCode
  rw [GraphMatrix.value_ofEdges]
  let e := (canonicalOrbitEquiv
    (input.val.rotationPermutation input.property.1)).symm
  let colouringEquiv :
      (PlanarPottsVertex input → Fin q) ≃
      (Fin (planarPottsCanonicalVertexCount input) → Fin q) :=
    Equiv.arrowCongr e (Equiv.refl (Fin q))
  apply Fintype.sum_equiv colouringEquiv
  intro spin
  rw [planarPottsCanonicalEdges_weight_prod]
  apply Finset.prod_congr rfl
  intro dart _
  change pottsPointMatrix v (spin ⟦dart⟧)
      (spin ⟦input.val.pairing dart⟧) =
    pottsPointMatrix v
      (spin (e.symm
        (canonicalOrbitIndex
          (input.val.rotationPermutation input.property.1) dart)))
      (spin (e.symm
        (canonicalOrbitIndex
          (input.val.rotationPermutation input.property.1)
          (input.val.pairing dart))))
  simp [e]

end Undec.Core.Holant.Problem
