module

public import Undec.Core.Holant.Problem.PlanarPottsSimpleGraphColouring
public import Mathlib.Combinatorics.SimpleGraph.Sum

/-!
# The isolated-vertex factor in graph-to-map colouring encodings

A dart map has no representation for an isolated graph vertex. When a
graph-to-map construction omits `k` isolated vertices, its exact
three-colouring count must be multiplied by `3^k`. This module proves
that correction at the ordinary finite-graph interface.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open scoped Classical

variable {V W : Type*} [Fintype V] [Fintype W]

/-- Colourings of a disjoint graph union split uniquely into independent
colourings of its two sides. -/
theorem card_threeColourings_sum
    (first : SimpleGraph V) (second : SimpleGraph W) :
    Fintype.card ((first ⊕g second).Coloring (Fin 3)) =
      Fintype.card (first.Coloring (Fin 3)) *
        Fintype.card (second.Coloring (Fin 3)) := by
  classical
  calc
    Fintype.card ((first ⊕g second).Coloring (Fin 3)) =
        Fintype.card
          (first.Coloring (Fin 3) × second.Coloring (Fin 3)) :=
      Fintype.card_congr (SimpleGraph.Coloring.sumEquiv)
    _ = _ := Fintype.card_prod _ _

/-- Every assignment of colours is a colouring of the edgeless graph. -/
def edgelessColoringEquiv (V : Type*) :
    (⊥ : SimpleGraph V).Coloring (Fin 3) ≃ (V → Fin 3) where
  toFun colouring := colouring
  invFun colours :=
    SimpleGraph.Coloring.mk colours (by
      intro first second hadj
      simp at hadj)
  left_inv colouring := by ext; rfl
  right_inv colours := rfl

/-- Exactly `3^k` colourings are lost when `k` isolated vertices are
omitted from a graph-to-dart-map construction. -/
theorem card_threeColourings_sum_isolates
    (graph : SimpleGraph V) (k : ℕ) :
    Fintype.card
      ((graph ⊕g (⊥ : SimpleGraph (Fin k))).Coloring (Fin 3)) =
      Fintype.card (graph.Coloring (Fin 3)) * 3 ^ k := by
  classical
  rw [card_threeColourings_sum]
  congr 1
  calc
    Fintype.card ((⊥ : SimpleGraph (Fin k)).Coloring (Fin 3)) =
        Fintype.card (Fin k → Fin 3) :=
      Fintype.card_congr (edgelessColoringEquiv (Fin k))
    _ = 3 ^ k := by simp

end Undec.Core.Holant.Problem
