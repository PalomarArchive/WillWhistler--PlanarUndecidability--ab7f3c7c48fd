module

public import Undec.Core.Holant.Problem.PlanarPottsBridgeConnectedification
public import Mathlib.Tactic

/-!
# A forced third-colour vertex

Attach one vertex to both endpoints of an existing edge. Every proper
three-colouring extends uniquely, so this graph operation has counting
factor one. It is a useful local planar gadget when the chosen edge lies
on the boundary of the face in which the vertex is inserted. The present
module proves the graph-level counting and connectedness statements;
the plane-map insertion and its public-word printer are separate work.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open scoped Classical

variable {V : Type*}

/-- Given distinct colours, the unique third colour. -/
def thirdColour (first second : Fin 3) : Fin 3 :=
  if first ≠ 0 ∧ second ≠ 0 then 0
  else if first ≠ 1 ∧ second ≠ 1 then 1 else 2

theorem thirdColour_comm (first second : Fin 3) :
    thirdColour first second = thirdColour second first := by
  fin_cases first <;> fin_cases second <;> decide

theorem thirdColour_ne_first (first second : Fin 3) (hne : first ≠ second) :
    thirdColour first second ≠ first := by
  fin_cases first <;> fin_cases second <;> simp_all [thirdColour]

theorem thirdColour_ne_second (first second : Fin 3) (hne : first ≠ second) :
    thirdColour first second ≠ second := by
  fin_cases first <;> fin_cases second <;> simp_all [thirdColour]

theorem thirdColour_unique (first second other : Fin 3)
    (hne : first ≠ second) (hfirst : other ≠ first) (hsecond : other ≠ second) :
    other = thirdColour first second := by
  fin_cases first <;> fin_cases second <;> fin_cases other <;>
    simp_all [thirdColour]

/-- Adjoin a vertex adjacent to both endpoints of an existing edge. -/
def triangleExtension (graph : SimpleGraph V) (first second : V) :
    SimpleGraph (V ⊕ Unit) :=
  ((graph ⊕g (⊥ : SimpleGraph Unit)) ⊔
    SimpleGraph.edge (.inl first) (.inr ())) ⊔
    SimpleGraph.edge (.inl second) (.inr ())

private theorem triangleExtension_adj_old (graph : SimpleGraph V)
    (first second : V) {u v : V} (hadj : graph.Adj u v) :
    (triangleExtension graph first second).Adj (.inl u) (.inl v) := by
  unfold triangleExtension
  exact (SimpleGraph.sup_adj ..).mpr <|
    Or.inl <| (SimpleGraph.sup_adj ..).mpr <|
      Or.inl <| (SimpleGraph.sum_adj_inl).mpr hadj

private theorem triangleExtension_adj_first (graph : SimpleGraph V)
    (first second : V) :
    (triangleExtension graph first second).Adj (.inl first) (.inr ()) := by
  unfold triangleExtension
  exact (SimpleGraph.sup_adj ..).mpr <|
    Or.inl <| (SimpleGraph.sup_adj ..).mpr <|
      Or.inr <| (SimpleGraph.edge_adj ..).mpr
        ⟨Or.inl ⟨rfl, rfl⟩, by simp⟩

private theorem triangleExtension_adj_second (graph : SimpleGraph V)
    (first second : V) :
    (triangleExtension graph first second).Adj (.inl second) (.inr ()) := by
  unfold triangleExtension
  exact (SimpleGraph.sup_adj ..).mpr <|
    Or.inr <| (SimpleGraph.edge_adj ..).mpr
      ⟨Or.inl ⟨rfl, rfl⟩, by simp⟩

/-- Restricting a colouring of the triangle extension to the old graph. -/
def triangleExtensionRestrict (graph : SimpleGraph V) (first second : V) :
    (triangleExtension graph first second).Coloring (Fin 3) →
      graph.Coloring (Fin 3) := fun colouring =>
  SimpleGraph.Coloring.mk (fun vertex => colouring (.inl vertex)) (by
    intro u v hadj
    exact colouring.valid (triangleExtension_adj_old graph first second hadj))

/-- Proper colourings extend uniquely across the new triangle vertex. -/
def triangleExtensionColoringEquiv (graph : SimpleGraph V)
    (first second : V) (hadj : graph.Adj first second) :
    (triangleExtension graph first second).Coloring (Fin 3) ≃
      graph.Coloring (Fin 3) where
  toFun := triangleExtensionRestrict graph first second
  invFun colouring :=
    SimpleGraph.Coloring.mk
      (fun vertex => match vertex with
        | .inl old => colouring old
        | .inr () => thirdColour (colouring first) (colouring second))
      (by
        intro u v huv
        change (((graph ⊕g (⊥ : SimpleGraph Unit)) ⊔
          SimpleGraph.edge (.inl first) (.inr ())) ⊔
          SimpleGraph.edge (.inl second) (.inr ())).Adj u v at huv
        rcases (SimpleGraph.sup_adj ..).mp huv with hbase | hsecond
        · rcases (SimpleGraph.sup_adj ..).mp hbase with hsum | hfirst
          · rcases u with u | ⟨⟩ <;> rcases v with v | ⟨⟩
            · exact colouring.valid ((SimpleGraph.sum_adj_inl).mp hsum)
            · simp [SimpleGraph.sum] at hsum
            · simp [SimpleGraph.sum] at hsum
            · simp [SimpleGraph.sum] at hsum
          · obtain ⟨hends, _⟩ := (SimpleGraph.edge_adj ..).mp hfirst
            rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact (thirdColour_ne_first _ _ (colouring.valid hadj)).symm
            · exact thirdColour_ne_first _ _ (colouring.valid hadj)
        · obtain ⟨hends, _⟩ := (SimpleGraph.edge_adj ..).mp hsecond
          rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (thirdColour_ne_second _ _ (colouring.valid hadj)).symm
          · exact thirdColour_ne_second _ _ (colouring.valid hadj))
  left_inv colouring := by
    ext vertex
    cases vertex with
    | inl old => rfl
    | inr endpoint =>
      cases endpoint
      have hthird := thirdColour_unique
        (colouring (.inl first)) (colouring (.inl second))
        (colouring (.inr ()))
        (colouring.valid (triangleExtension_adj_old graph first second hadj))
        (colouring.valid (triangleExtension_adj_first graph first second)).symm
        (colouring.valid (triangleExtension_adj_second graph first second)).symm
      simp [triangleExtensionRestrict, SimpleGraph.Coloring.mk, hthird]
  right_inv colouring := by
    ext vertex
    rfl

/-- Attaching the vertex to an existing edge preserves connectedness. -/
theorem triangleExtension_connected (graph : SimpleGraph V)
    (first second : V) (hconnected : graph.Connected) :
    (triangleExtension graph first second).Connected := by
  have hbridge :
      (((graph ⊕g (⊥ : SimpleGraph Unit)) ⊔
        SimpleGraph.edge (.inl first) (.inr ()))).Connected :=
    bridgeGraph_connected graph (⊥ : SimpleGraph Unit) first ()
      hconnected ((SimpleGraph.connected_bot_iff).mpr
        ⟨inferInstance, inferInstance⟩)
  exact hbridge.mono (by
    intro u v huv
    exact (SimpleGraph.sup_adj ..).mpr (Or.inl huv))

variable [Fintype V]

/-- Triangle extension has exact counting factor one. -/
theorem card_triangleExtension_colorings (graph : SimpleGraph V)
    (first second : V) (hadj : graph.Adj first second) :
    Fintype.card ((triangleExtension graph first second).Coloring (Fin 3)) =
      Fintype.card (graph.Coloring (Fin 3)) := by
  exact Fintype.card_congr (triangleExtensionColoringEquiv graph first second hadj)

end Undec.Core.Holant.Problem
