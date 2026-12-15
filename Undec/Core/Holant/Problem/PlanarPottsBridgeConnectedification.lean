module

public import Undec.Core.Holant.Problem.PlanarPottsIsolatedVertexCorrection
public import Mathlib.Combinatorics.SimpleGraph.Operations

/-!
# Joining two colouring components by one bridge

Adding one edge between two disjoint nonempty graph components preserves
planarity. This file calculates the exact correction in the proper
three-colouring count. The construction and proof here are graph level;
printing the joined rotation system as a public plane-map word is a
separate encoding task.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open scoped Classical

variable {V W : Type*}

/-- The disjoint graph union with one connecting edge. -/
def bridgeGraph (first : SimpleGraph V) (second : SimpleGraph W)
    (rootFirst : V) (rootSecond : W) : SimpleGraph (V ⊕ W) :=
  (first ⊕g second) ⊔
    SimpleGraph.edge (Sum.inl rootFirst) (Sum.inr rootSecond)

/-- A colouring of a joined graph is a pair of colourings whose
chosen root colours differ. -/
def bridgeColoringEquiv
    (first : SimpleGraph V) (second : SimpleGraph W)
    (rootFirst : V) (rootSecond : W) :
    (bridgeGraph first second rootFirst rootSecond).Coloring (Fin 3) ≃
      {pair : first.Coloring (Fin 3) × second.Coloring (Fin 3) //
        pair.1 rootFirst ≠ pair.2 rootSecond} where
  toFun colouring := by
    let left : first.Coloring (Fin 3) :=
      SimpleGraph.Coloring.mk (fun vertex => colouring (.inl vertex)) (by
        intro vertex next hadj
        have hbridge : (bridgeGraph first second rootFirst rootSecond).Adj
            (.inl vertex) (.inl next) := by
          unfold bridgeGraph
          exact (SimpleGraph.sup_adj ..).mpr
            (Or.inl ((SimpleGraph.sum_adj_inl).mpr hadj))
        exact colouring.valid hbridge)
    let right : second.Coloring (Fin 3) :=
      SimpleGraph.Coloring.mk (fun vertex => colouring (.inr vertex)) (by
        intro vertex next hadj
        have hbridge : (bridgeGraph first second rootFirst rootSecond).Adj
            (.inr vertex) (.inr next) := by
          unfold bridgeGraph
          exact (SimpleGraph.sup_adj ..).mpr
            (Or.inl ((SimpleGraph.sum_adj_inr).mpr hadj))
        exact colouring.valid hbridge)
    refine ⟨(left, right), ?_⟩
    have hbridge : (bridgeGraph first second rootFirst rootSecond).Adj
        (.inl rootFirst) (.inr rootSecond) := by
      unfold bridgeGraph
      exact (SimpleGraph.sup_adj ..).mpr
        (Or.inr ((SimpleGraph.edge_adj ..).mpr
          ⟨Or.inl ⟨rfl, rfl⟩, by simp⟩))
    exact colouring.valid hbridge
  invFun pair :=
    SimpleGraph.Coloring.mk
      (SimpleGraph.Coloring.sum pair.1.1 pair.1.2) (by
        intro firstVertex secondVertex hadj
        change ((first ⊕g second) ⊔
          SimpleGraph.edge (.inl rootFirst) (.inr rootSecond)).Adj
            firstVertex secondVertex at hadj
        rcases (SimpleGraph.sup_adj ..).mp hadj with hsum | hedge
        · exact (SimpleGraph.Coloring.sum pair.1.1 pair.1.2).valid hsum
        · obtain ⟨hroot, _⟩ := (SimpleGraph.edge_adj ..).mp hedge
          rcases hroot with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact pair.property
          · exact pair.property.symm)
  left_inv colouring := by
    ext (vertex | vertex) <;> rfl
  right_inv pair := by
    apply Subtype.ext
    apply Prod.ext <;> ext <;> rfl

/-- A bridge joins two connected graphs into a connected graph. -/
theorem bridgeGraph_connected
    (first : SimpleGraph V) (second : SimpleGraph W)
    (rootFirst : V) (rootSecond : W)
    (hfirst : first.Connected) (hsecond : second.Connected) :
    (bridgeGraph first second rootFirst rootSecond).Connected := by
  exact SimpleGraph.Connected.sum_sup_edge hfirst hsecond

variable [Fintype V] [Fintype W]

private noncomputable def rootColoringCount
    (graph : SimpleGraph W) (root : W) (colour : Fin 3) : ℕ :=
  Fintype.card {c : graph.Coloring (Fin 3) // c root = colour}

private theorem rootColoringCount_eq
    (graph : SimpleGraph W) (root : W) (first second : Fin 3) :
    rootColoringCount graph root first =
      rootColoringCount graph root second := by
  classical
  let swap := Equiv.swap first second
  let recolor := graph.recolorOfEquiv swap
  apply Fintype.card_congr
    (recolor.subtypeEquiv (fun c => ?_))
  change c root = first ↔ swap (c root) = second
  constructor
  · intro h
    simp [h, swap]
  · intro h
    apply swap.injective
    simpa [swap] using h

private theorem card_colorings_eq_three_mul_root
    (graph : SimpleGraph W) (root : W) :
    Fintype.card (graph.Coloring (Fin 3)) =
      3 * rootColoringCount graph root 0 := by
  classical
  let fibres : graph.Coloring (Fin 3) ≃
      Σ colour : Fin 3,
        {c : graph.Coloring (Fin 3) // c root = colour} :=
    { toFun := fun c => ⟨c root, c, rfl⟩
      invFun := fun p => p.2.val
      left_inv := by intro c; rfl
      right_inv := by
        rintro ⟨colour, c, h⟩
        cases h
        rfl }
  calc
    Fintype.card (graph.Coloring (Fin 3)) =
        Fintype.card
          (Σ colour : Fin 3,
            {c : graph.Coloring (Fin 3) // c root = colour}) :=
      Fintype.card_congr fibres
    _ = ∑ colour : Fin 3,
          rootColoringCount graph root colour := by
      simp [rootColoringCount]
    _ = 3 * rootColoringCount graph root 0 := by
      calc
        (∑ colour : Fin 3,
            rootColoringCount graph root colour) =
            ∑ _colour : Fin 3,
              rootColoringCount graph root 0 := by
          apply Finset.sum_congr rfl
          intro colour _
          exact rootColoringCount_eq graph root colour 0
        _ = _ := by simp

private theorem card_colorings_root_ne
    (graph : SimpleGraph W) (root : W) (colour : Fin 3) :
    Fintype.card
      {c : graph.Coloring (Fin 3) // colour ≠ c root} =
        2 * rootColoringCount graph root 0 := by
  classical
  have hne :
      Fintype.card
        {c : graph.Coloring (Fin 3) // colour ≠ c root} =
      Fintype.card
        {c : graph.Coloring (Fin 3) // ¬ c root = colour} := by
    apply Fintype.card_congr
    exact Equiv.subtypeEquivRight (fun c => ne_comm)
  rw [hne, Fintype.card_subtype_compl,
    card_colorings_eq_three_mul_root graph root]
  change 3 * rootColoringCount graph root 0 -
    rootColoringCount graph root colour =
      2 * rootColoringCount graph root 0
  rw [rootColoringCount_eq graph root colour 0]
  omega

private def goodPairsSigmaEquiv
    (first : SimpleGraph V) (second : SimpleGraph W)
    (rootFirst : V) (rootSecond : W) :
    {pair : first.Coloring (Fin 3) × second.Coloring (Fin 3) //
      pair.1 rootFirst ≠ pair.2 rootSecond} ≃
      Σ c : first.Coloring (Fin 3),
        {d : second.Coloring (Fin 3) //
          c rootFirst ≠ d rootSecond} where
  toFun pair := ⟨pair.1.1, pair.1.2, pair.2⟩
  invFun pair := ⟨(pair.1, pair.2.1), pair.2.2⟩
  left_inv := by rintro ⟨⟨c, d⟩, h⟩; rfl
  right_inv := by rintro ⟨c, ⟨d, h⟩⟩; rfl

/-- Exact colouring correction for connecting two graph components:
`3 · #joined = 2 · #left · #right`. This integer form needs no division
and remains valid when either component has zero proper colourings. -/
theorem three_mul_card_bridgeColorings
    (first : SimpleGraph V) (second : SimpleGraph W)
    (rootFirst : V) (rootSecond : W) :
    3 * Fintype.card
        ((bridgeGraph first second rootFirst rootSecond).Coloring (Fin 3)) =
      2 * Fintype.card (first.Coloring (Fin 3)) *
        Fintype.card (second.Coloring (Fin 3)) := by
  classical
  have hbridge :
      Fintype.card
        ((bridgeGraph first second rootFirst rootSecond).Coloring (Fin 3)) =
      Fintype.card (first.Coloring (Fin 3)) *
        (2 * rootColoringCount second rootSecond 0) := by
    calc
      _ = Fintype.card
          {pair : first.Coloring (Fin 3) × second.Coloring (Fin 3) //
            pair.1 rootFirst ≠ pair.2 rootSecond} :=
        Fintype.card_congr
          (bridgeColoringEquiv first second rootFirst rootSecond)
      _ = Fintype.card
          (Σ c : first.Coloring (Fin 3),
            {d : second.Coloring (Fin 3) //
              c rootFirst ≠ d rootSecond}) :=
        Fintype.card_congr
          (goodPairsSigmaEquiv first second rootFirst rootSecond)
      _ = ∑ c : first.Coloring (Fin 3),
          Fintype.card
            {d : second.Coloring (Fin 3) //
              c rootFirst ≠ d rootSecond} := by
        rw [Fintype.card_sigma]
      _ = ∑ _c : first.Coloring (Fin 3),
          2 * rootColoringCount second rootSecond 0 := by
        apply Finset.sum_congr rfl
        intro c _
        exact card_colorings_root_ne second rootSecond (c rootFirst)
      _ = _ := by simp
  rw [hbridge, card_colorings_eq_three_mul_root second rootSecond]
  ring

end Undec.Core.Holant.Problem
