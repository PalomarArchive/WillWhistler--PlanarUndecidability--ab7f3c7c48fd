module

public import Undec.Core.Holant.Problem.PlanarPottsFixedFieldPoint
public import Undec.Core.Holant.Problem.PlanarPottsOrbitColouring
public import Undec.Core.Holant.Problem.GraphMatrixCSP

/-!
# Potts point value on graph vertices

The map's vertex rotations identify its darts into spin sites. This
file transfers the fixed-field Potts value to independent assignments
on those rotation orbits, then identifies that sum with a fixed-matrix
graph value. Printing the quotient graph with a polynomial-time
program is a separate step.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open Undec.Core.Holant.Statement
open Polynomial
open scoped Classical BigOperators

/-- One fixed Potts edge interaction. -/
def pottsPointMatrix {K : Type*} [CommRing K]
    {q : ℕ} (v : K) (first second : Fin q) : K :=
  if first = second then 1 + v else 1

/-- The fixed-field Potts point is exactly a product of local matrix
weights summed over spins on vertex-rotation orbits. Parallel edges
remain separate factors, while loops contribute diagonal factors. -/
theorem planarPottsQPointValue_eq_vertexOrbitSum
    (K : Type*) [CommRing K]
    (q : ℕ) (v : K) (input : PlanarPottsInput) :
    planarPottsQPointValue K q v input =
      ∑ spin : Permutation.OrbitQuotient
          (input.val.rotationPermutation input.property.1) → Fin q,
        ∏ dart ∈ planarPottsEdgeRepresentatives input.val,
          pottsPointMatrix v
            (spin ⟦dart⟧)
            (spin ⟦input.val.pairing dart⟧) := by
  classical
  let rotation := input.val.rotationPermutation input.property.1
  have hfactor
      (colour : Fin input.val.dartCount → Fin q)
      (dart : Fin input.val.dartCount) :
      (planarPottsQEdgePolynomial q input.val colour dart).eval₂
        (Int.castRingHom K) v =
        pottsPointMatrix v (colour dart)
          (colour (input.val.pairing dart)) := by
    by_cases hmono :
        colour (input.val.pairing dart) = colour dart
    · have heq : colour dart = colour (input.val.pairing dart) :=
        hmono.symm
      simp only [planarPottsQEdgePolynomial, ite_eq_left hmono,
        Polynomial.eval₂_add, Polynomial.eval₂_one,
        Polynomial.eval₂_X, pottsPointMatrix, ite_eq_left heq]
    · have hneq : colour dart ≠ colour (input.val.pairing dart) :=
        Ne.symm hmono
      simp only [planarPottsQEdgePolynomial, ite_eq_right hmono,
        Polynomial.eval₂_one, pottsPointMatrix, ite_eq_right hneq]
  unfold planarPottsQPointValue planarPottsQPolynomial
  rw [Polynomial.eval₂_finsetSum]
  have hsum := Permutation.sum_invariant_eq_sum_orbits
    (β := Fin q) rotation
    (fun colour : Fin input.val.dartCount → Fin q =>
      ∏ dart ∈ planarPottsEdgeRepresentatives input.val,
        pottsPointMatrix v (colour dart)
          (colour (input.val.pairing dart)))
  calc
    (∑ colour : Fin input.val.dartCount → Fin q,
      (if ∀ dart, colour (input.val.rotation dart) = colour dart then
        ∏ dart ∈ planarPottsEdgeRepresentatives input.val,
          planarPottsQEdgePolynomial q input.val colour dart
      else 0 : Polynomial ℤ).eval₂ (Int.castRingHom K) v) =
      ∑ colour : Fin input.val.dartCount → Fin q,
        if ∀ dart, colour (rotation dart) = colour dart then
          ∏ dart ∈ planarPottsEdgeRepresentatives input.val,
            pottsPointMatrix v (colour dart)
              (colour (input.val.pairing dart))
        else 0 := by
          apply Finset.sum_congr rfl
          intro colour _
          by_cases hrotation :
              ∀ dart, colour (input.val.rotation dart) = colour dart
          · rw [ite_eq_left hrotation]
            have hrot : ∀ dart,
                colour (rotation dart) = colour dart := hrotation
            rw [ite_eq_left hrot, Polynomial.eval₂_finsetProd]
            apply Finset.prod_congr rfl
            intro dart _
            exact hfactor colour dart
          · rw [ite_eq_right hrotation]
            have hrot : ¬ ∀ dart,
                colour (rotation dart) = colour dart := hrotation
            simp [hrot]
    _ = _ := by
      convert hsum using 1
      apply Finset.sum_congr rfl
      intro colour _
      by_cases h : ∀ point,
          colour (rotation point) = colour point
      · simp [h]
      · simp [h]

/-- The finite vertex set of the public rotation map. -/
abbrev PlanarPottsVertex (input : PlanarPottsInput) :=
  Permutation.OrbitQuotient
    (input.val.rotationPermutation input.property.1)

/-- A fixed numeric numbering of the rotation orbits. It is only a
proof-side numbering here; a costed numeric printer is separate. -/
noncomputable def planarPottsVertexEquivFin
    (input : PlanarPottsInput) :
    PlanarPottsVertex input ≃ Fin (Fintype.card (PlanarPottsVertex input)) :=
  Fintype.equivFin (PlanarPottsVertex input)

/-- The ordered public graph edges induced by the selected map darts.
Each edge retains its original occurrence, including loops and
parallel edges. -/
noncomputable def planarPottsGraphEdges
    (input : PlanarPottsInput) :
    List (Fin (Fintype.card (PlanarPottsVertex input)) ×
      Fin (Fintype.card (PlanarPottsVertex input))) :=
  (planarPottsEdgeRepresentatives input.val).toList.map
    (fun dart =>
      (planarPottsVertexEquivFin input ⟦dart⟧,
       planarPottsVertexEquivFin input ⟦input.val.pairing dart⟧))

/-- The graph-matrix public code for the orbit graph. -/
noncomputable def planarPottsGraphCode
    (input : PlanarPottsInput) : GraphMatrix.Code :=
  GraphMatrix.ofEdges (Fintype.card (PlanarPottsVertex input))
    (planarPottsGraphEdges input)

private theorem planarPottsGraphEdges_weight_prod
    (K : Type*) [CommRing K]
    (q : ℕ) (v : K) (input : PlanarPottsInput)
    (assignment : Fin (Fintype.card (PlanarPottsVertex input)) → Fin q) :
    (∏ edge : Fin (planarPottsGraphEdges input).length,
      pottsPointMatrix v
        (assignment ((planarPottsGraphEdges input)[edge].1))
        (assignment ((planarPottsGraphEdges input)[edge].2))) =
      ∏ dart ∈ planarPottsEdgeRepresentatives input.val,
        pottsPointMatrix v
          (assignment (planarPottsVertexEquivFin input ⟦dart⟧))
          (assignment (planarPottsVertexEquivFin input
            ⟦input.val.pairing dart⟧)) := by
  classical
  let factor : Fin input.val.dartCount → K := fun dart =>
    pottsPointMatrix v
      (assignment (planarPottsVertexEquivFin input ⟦dart⟧))
      (assignment (planarPottsVertexEquivFin input
        ⟦input.val.pairing dart⟧))
  let edgeFactor :
      (Fin (Fintype.card (PlanarPottsVertex input)) ×
        Fin (Fintype.card (PlanarPottsVertex input))) → K :=
    fun edge => pottsPointMatrix v
      (assignment edge.1) (assignment edge.2)
  simp_rw [Fin.getElem_fin]
  change (∏ edge : Fin (planarPottsGraphEdges input).length,
      edgeFactor ((planarPottsGraphEdges input)[edge.val])) =
    (planarPottsEdgeRepresentatives input.val).prod factor
  rw [Fin.prod_univ_fun_getElem]
  simp only [planarPottsGraphEdges, List.map_map]
  simpa only [factor, edgeFactor, Function.comp_def] using
    (Finset.prod_map_toList
      (planarPottsEdgeRepresentatives input.val) factor)

/-- The fixed-field Potts point is literally a public fixed-matrix
graph-homomorphism value on the orbit graph. This statement retains
the plane-map certificate but does not yet print the quotient graph
in polynomial time. -/
theorem planarPottsQPointValue_eq_graphMatrix
    (K : Type*) [CommRing K]
    (q : ℕ) (v : K) (input : PlanarPottsInput) :
    planarPottsQPointValue K q v input =
      GraphMatrix.value (pottsPointMatrix (q := q) v)
        (planarPottsGraphCode input) := by
  classical
  rw [planarPottsQPointValue_eq_vertexOrbitSum]
  unfold planarPottsGraphCode
  rw [GraphMatrix.value_ofEdges]
  let e := planarPottsVertexEquivFin input
  let colouringEquiv :
      (PlanarPottsVertex input → Fin q) ≃
      (Fin (Fintype.card (PlanarPottsVertex input)) → Fin q) :=
    Equiv.arrowCongr e (Equiv.refl (Fin q))
  apply Fintype.sum_equiv colouringEquiv
  intro spin
  rw [planarPottsGraphEdges_weight_prod]
  apply Finset.prod_congr rfl
  intro dart _
  change pottsPointMatrix v (spin ⟦dart⟧)
      (spin ⟦input.val.pairing dart⟧) =
    pottsPointMatrix v
      (spin (e.symm (e ⟦dart⟧)))
      (spin (e.symm (e ⟦input.val.pairing dart⟧)))
  simp

end Undec.Core.Holant.Problem
