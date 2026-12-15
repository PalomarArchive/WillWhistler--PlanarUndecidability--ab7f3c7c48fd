module

public import Undec.Core.Holant.Algorithm.Pfaffian.RowComponentFaceCount
public import Undec.Core.Holant.Algorithm.Pfaffian.OddFaceOrientation

/-!
# Odd-face orientation from even local vertex counts

For each generated component of a row/flag rotation system, the
odd-face target sums to its number of faces plus its number of edge
rows modulo two. Componentwise Euler parity makes this zero when the
local vertex-orbit count is even. The incidence solver then produces a
single row-indexed orientation across all components. No planarity
hypothesis is needed for the odd-face equations themselves.
-/

@[expose] public section

namespace Undec.Core.Holant.Algorithm.Pfaffian

open Undec.Core.Holant.Source
open Undec.Core.Holant.Source.Permutation
open scoped Classical

noncomputable section

variable {E : Type*} [Fintype E]

/-- Faces belonging to one generated dart component. -/
def componentFaces
    (system : PermutationSystem (E × Fin 2))
    (hflag : ∀ row flag,
      system.right (row, flag) =
        (row, Equiv.swap 0 1 flag))
    (component : system.ComponentQuotient) :
    Finset (FaceOrbit system) :=
  Finset.univ.filter
    (fun face => dartComponentOfFace system hflag face = component)

/-- Each edge row contributes once to the base face count of exactly
its own generated component. -/
theorem sum_baseFaceParity_component
    (system : PermutationSystem (E × Fin 2))
    (hflag : ∀ row flag,
      system.right (row, flag) =
        (row, Equiv.swap 0 1 flag))
    (component : system.ComponentQuotient) :
    ∑ face ∈ componentFaces system hflag component,
      baseFaceParity system face =
        (Fintype.card (ComponentEdgeRows system component) : ZMod 2) := by
  unfold baseFaceParity
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq]
  rw [Fintype.card_subtype, Finset.card_eq_sum_ones]
  push_cast
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro row _
  simp [componentFaces, rowFaceSource,
    dartComponentOfFace_source]

/-- The local odd-face target sum is exactly local faces plus local
edge rows, interpreted modulo two. -/
theorem sum_oddFaceTarget_component
    (system : PermutationSystem (E × Fin 2))
    (hflag : ∀ row flag,
      system.right (row, flag) =
        (row, Equiv.swap 0 1 flag))
    (component : system.ComponentQuotient) :
    ∑ face ∈ componentFaces system hflag component,
      oddFaceTarget system face =
        ((Fintype.card {face : FaceOrbit system //
            dartComponentOfFace system hflag face = component} +
          Fintype.card (ComponentEdgeRows system component) : ℕ) : ZMod 2) := by
  unfold oddFaceTarget
  rw [Finset.sum_add_distrib,
    sum_baseFaceParity_component system hflag component]
  simp [componentFaces, Fintype.card_subtype, Nat.cast_add]

/-- Even local vertex-orbit counts give zero odd-face target sum on
each generated component. -/
theorem sum_oddFaceTarget_component_eq_zero
    (system : PermutationSystem (E × Fin 2))
    (hflag : ∀ row flag,
      system.right (row, flag) =
        (row, Equiv.swap 0 1 flag))
    (component : system.ComponentQuotient)
    (hvertices : Even (orbitCount (system.componentLeft component))) :
    ∑ face ∈ componentFaces system hflag component,
      oddFaceTarget system face = 0 := by
  rw [sum_oddFaceTarget_component system hflag component]
  exact ZMod.natCast_eq_zero_iff_even.mpr
    (even_faceCard_add_edgeRows_of_even_vertices
      system hflag component hvertices)

/-- A row/flag rotation system with even vertex-orbit count in each
generated component admits a row-indexed orientation with odd count on
every face. The statement is independent of genus and planarity. -/
theorem exists_oddFaceOrientation_of_even_componentVertices
    (system : PermutationSystem (E × Fin 2))
    (hflag : ∀ row flag,
      system.right (row, flag) =
        (row, Equiv.swap 0 1 flag))
    (hvertices : ∀ component : system.ComponentQuotient,
      Even (orbitCount (system.componentLeft component))) :
    ∃ flip : E → ZMod 2,
      ∀ face : FaceOrbit system,
        orientedFaceParity system flip face = 1 := by
  apply (exists_oddFaceOrientation_iff_componentParity system).mpr
  intro component
  let equiv := rowFaceComponentEquivDartComponent system hflag
  have hsum := sum_oddFaceTarget_component_eq_zero
    system hflag (equiv component) (hvertices (equiv component))
  convert hsum using 1
  apply Finset.sum_congr
  · ext face
    simp [componentFaces, dartComponentOfFace, equiv]
  · intro face _
    rfl

/-- The face-parity equations are solvable exactly when every
generated dart component has an even number of vertex orbits. This
criterion includes disconnected maps, parallel rows and loops. -/
theorem exists_oddFaceOrientation_iff_even_componentVertices
    (system : PermutationSystem (E × Fin 2))
    (hflag : ∀ row flag,
      system.right (row, flag) =
        (row, Equiv.swap 0 1 flag)) :
    (∃ flip : E → ZMod 2,
      ∀ face : FaceOrbit system,
        orientedFaceParity system flip face = 1) ↔
      ∀ component : system.ComponentQuotient,
        Even (orbitCount (system.componentLeft component)) := by
  constructor
  · intro hflip component
    have hparity :=
      (exists_oddFaceOrientation_iff_componentParity system).mp hflip
    let equiv := rowFaceComponentEquivDartComponent system hflag
    have hsum := hparity (equiv.symm component)
    have hsum' :
        ∑ face ∈ componentFaces system hflag component,
          oddFaceTarget system face = 0 := by
      convert hsum using 1
      apply Finset.sum_congr
      · ext face
        simp [componentFaces, dartComponentOfFace,
          ← Equiv.eq_symm_apply]
        rfl
      · intro face _
        rfl
    rw [sum_oddFaceTarget_component system hflag component] at hsum'
    exact even_vertices_of_even_faceCard_add_edgeRows
      system hflag component
      (ZMod.natCast_eq_zero_iff_even.mp hsum')
  · exact exists_oddFaceOrientation_of_even_componentVertices system hflag

end
end Undec.Core.Holant.Algorithm.Pfaffian
