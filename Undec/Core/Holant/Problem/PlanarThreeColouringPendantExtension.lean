module

public import Undec.Core.Holant.Problem.PlanarPottsBridgeConnectedification
public import Mathlib.Tactic

/-!
# A two-choice pendant vertex

Adjoining a leaf at any vertex doubles the proper three-colouring count.
The exact integer factor is useful for tracking independent Boolean
choices in graph-colouring reductions. These are graph-level statements;
a public plane-map writer still needs its own construction and proof.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open scoped Classical

variable {V : Type*}

/-- Add one new leaf at `root`. -/
def pendantExtension (graph : SimpleGraph V) (root : V) :
    SimpleGraph (V ⊕ Unit) :=
  bridgeGraph graph (⊥ : SimpleGraph Unit) root ()

private theorem unit_edgeless_threeColourings :
    Fintype.card ((⊥ : SimpleGraph Unit).Coloring (Fin 3)) = 3 := by
  calc
    _ = Fintype.card (Unit → Fin 3) :=
      Fintype.card_congr (edgelessColoringEquiv Unit)
    _ = 3 := by simp

/-- Each old proper colouring has precisely two choices for the new leaf. -/
theorem card_pendantExtension_colorings [Fintype V]
    (graph : SimpleGraph V) (root : V) :
    Fintype.card ((pendantExtension graph root).Coloring (Fin 3)) =
      2 * Fintype.card (graph.Coloring (Fin 3)) := by
  have h := three_mul_card_bridgeColorings graph
    (⊥ : SimpleGraph Unit) root ()
  rw [unit_edgeless_threeColourings] at h
  change 3 * Fintype.card ((pendantExtension graph root).Coloring (Fin 3)) =
    2 * Fintype.card (graph.Coloring (Fin 3)) * 3 at h
  omega

/-- A pendant extension of a connected graph is connected. -/
theorem pendantExtension_connected (graph : SimpleGraph V) (root : V)
    (hconnected : graph.Connected) :
    (pendantExtension graph root).Connected := by
  exact bridgeGraph_connected graph (⊥ : SimpleGraph Unit) root ()
    hconnected ((SimpleGraph.connected_bot_iff).mpr
      ⟨inferInstance, inferInstance⟩)

end Undec.Core.Holant.Problem
