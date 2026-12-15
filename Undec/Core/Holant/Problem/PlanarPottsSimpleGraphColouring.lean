module

public import Undec.Core.Holant.Problem.PlanarPottsOrbitColouring
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-!
# The named planar count as a simple-graph colouring count

The rotation orbits are graph vertices. A paired dart supplies an edge
between its endpoint orbits. Parallel map edges impose the same colouring
condition; a map loop makes the count zero. This separates the graph
colouring interface used by classical hardness sources from the public
connected plane-map encoding used by the Holant reduction.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.MapCode

open scoped Classical BigOperators

/-- A map edge returns to the same vertex rotation orbit. -/
def HasVertexLoop (code : MapCode) (hwell : code.WellFormed) : Prop :=
  ∃ dart : Fin code.dartCount,
    (⟦code.pairing dart⟧ :
      Permutation.OrbitQuotient (code.rotationPermutation hwell)) =
      ⟦dart⟧

/-- The simple graph underlying a well-formed map. Parallel edges are
collapsed and loop darts are omitted here; the zero-loop case is handled
separately in the exact count theorem. -/
def vertexSimpleGraph (code : MapCode) (hwell : code.WellFormed) :
    SimpleGraph
      (Permutation.OrbitQuotient (code.rotationPermutation hwell)) :=
  SimpleGraph.fromRel fun first second =>
    ∃ dart : Fin code.dartCount,
      first = ⟦dart⟧ ∧ second = ⟦code.pairing dart⟧

/-- In a loop-free map, every paired dart supplies one graph edge. -/
theorem vertexSimpleGraph_adj_pairing
    (code : MapCode) (hwell : code.WellFormed)
    (hloop : ¬ code.HasVertexLoop hwell)
    (dart : Fin code.dartCount) :
    (code.vertexSimpleGraph hwell).Adj
      ⟦dart⟧ ⟦code.pairing dart⟧ := by
  change ⟦dart⟧ ≠ ⟦code.pairing dart⟧ ∧
    ((∃ d, ⟦dart⟧ = ⟦d⟧ ∧
      ⟦code.pairing dart⟧ = ⟦code.pairing d⟧) ∨
      (∃ d, ⟦code.pairing dart⟧ = ⟦d⟧ ∧
        ⟦dart⟧ = ⟦code.pairing d⟧))
  refine ⟨?_, Or.inl ⟨dart, rfl, rfl⟩⟩
  intro heq
  exact hloop ⟨dart, heq.symm⟩

/-- The edge predicate of the simple graph is exactly the paired-dart
properness test, provided no map edge is a vertex loop. -/
theorem vertexSimpleGraph_proper_iff
    (code : MapCode) (hwell : code.WellFormed)
    (hloop : ¬ code.HasVertexLoop hwell)
    (spin : Permutation.OrbitQuotient
      (code.rotationPermutation hwell) → Fin 3) :
    (∀ dart : Fin code.dartCount,
        spin ⟦code.pairing dart⟧ ≠ spin ⟦dart⟧) ↔
      ∀ ⦃first second⦄,
        (code.vertexSimpleGraph hwell).Adj first second →
          spin first ≠ spin second := by
  constructor
  · intro hproper first second hadj
    obtain ⟨_, hdart⟩ := hadj
    rcases hdart with ⟨dart, rfl, rfl⟩ | ⟨dart, rfl, rfl⟩
    · exact (hproper dart).symm
    · exact hproper dart
  · intro hproper dart
    exact (hproper (code.vertexSimpleGraph_adj_pairing hwell hloop dart)).symm

end Undec.Core.Holant.Source.MapCode

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open scoped Classical BigOperators

/-- A vertex loop kills every proper three-colouring. -/
theorem planarThreeColouringCount_eq_zero_of_vertexLoop
    (input : PlanarPottsInput)
    (hloop : input.val.HasVertexLoop input.property.1) :
    planarThreeColouringCount input = 0 := by
  rw [planarThreeColouringCount_eq_vertexOrbitSum input]
  obtain ⟨dart, hdart⟩ := hloop
  apply Finset.sum_eq_zero
  intro spin _
  have hbad : ¬ ∀ dart : Fin input.val.dartCount,
      spin ⟦input.val.pairing dart⟧ ≠ spin ⟦dart⟧ := by
    intro h
    exact (h dart) (congrArg spin hdart)
  simp [hbad]

/-- For a loop-free plane map, the named anchor is literally the
number of proper Mathlib graph colourings on the rotation-orbit graph. -/
theorem planarThreeColouringCount_eq_card_simpleGraphColoring
    (input : PlanarPottsInput)
    (hloop : ¬ input.val.HasVertexLoop input.property.1) :
    planarThreeColouringCount input =
      Fintype.card
        ((input.val.vertexSimpleGraph input.property.1).Coloring
          (Fin 3)) := by
  classical
  let graph := input.val.vertexSimpleGraph input.property.1
  let proper :
      (Permutation.OrbitQuotient
        (input.val.rotationPermutation input.property.1) → Fin 3) → Prop :=
    fun spin => ∀ dart : Fin input.val.dartCount,
      spin ⟦input.val.pairing dart⟧ ≠ spin ⟦dart⟧
  let equivalence : {spin // proper spin} ≃ graph.Coloring (Fin 3) :=
    { toFun := fun spin =>
        SimpleGraph.Coloring.mk spin.val
          (by
            intro first second hadj
            exact ((input.val.vertexSimpleGraph_proper_iff
              input.property.1 hloop spin.val).mp spin.property) hadj)
      invFun := fun colouring =>
        ⟨colouring,
          (input.val.vertexSimpleGraph_proper_iff
            input.property.1 hloop colouring).mpr
            (fun _ _ hadj => colouring.valid hadj)⟩
      left_inv := by intro spin; apply Subtype.ext; rfl
      right_inv := by intro colouring; ext; rfl }
  rw [planarThreeColouringCount_eq_vertexOrbitSum input]
  calc
    (∑ spin : Permutation.OrbitQuotient
        (input.val.rotationPermutation input.property.1) → Fin 3,
      if ∀ dart : Fin input.val.dartCount,
          spin ⟦input.val.pairing dart⟧ ≠ spin ⟦dart⟧
        then 1 else 0) = Fintype.card {spin // proper spin} := by
          simp [Fintype.card_subtype, proper]
    _ = Fintype.card (graph.Coloring (Fin 3)) :=
      Fintype.card_congr equivalence

end Undec.Core.Holant.Problem
