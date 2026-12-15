module

public import Undec.Core.Holant.Problem.FiniteMultigraphRelativeOneEdge

/-!
# Graphic-rank bounds for finite edge-occurrence graphs

The selected-edge quotient loses at most one component when one edge
occurrence is added. This gives `ρ(A) ≤ |A|` and monotonicity of rank.
Loops and repeated endpoint pairs are allowed throughout.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.EdgeOccurrenceGraph

variable {V E : Type*}

private def joinFormula (background : Setoid V)
    (source target u v : V) : Prop :=
  background u v ∨
    (background u source ∧ background target v) ∨
    (background u target ∧ background source v)

private theorem joinFormula_trans (background : Setoid V)
    (source target a b c : V) :
    joinFormula background source target a b →
      joinFormula background source target b c →
      joinFormula background source target a c := by
  intro hab hbc
  have htrans : ∀ x y z : V,
      background x y → background y z → background x z :=
    fun _ _ _ hxy hyz => Setoid.trans hxy hyz
  have hsymm : ∀ x y : V,
      background x y → background y x :=
    fun _ _ hxy => Setoid.symm hxy
  unfold joinFormula at *
  grind

/-- Adding one edge can identify only its two old endpoint classes. -/
private theorem backgroundPlusEdgeSetoid_implies_joinFormula
    (background : Setoid V) (source target u v : V)
    (h : backgroundPlusEdgeSetoid background source target u v) :
    joinFormula background source target u v := by
  induction h with
  | rel a b hstep =>
      rcases hstep with hold | ⟨rfl, rfl⟩
      · exact Or.inl hold
      · exact Or.inr (Or.inl ⟨Setoid.refl _, Setoid.refl _⟩)
  | refl => exact Or.inl (Setoid.refl _)
  | symm a b _ ih =>
      have hsymm : ∀ x y : V,
          background x y → background y x :=
        fun _ _ hxy => Setoid.symm hxy
      unfold joinFormula at *
      grind
  | trans a b c _ _ ih₁ ih₂ =>
      exact joinFormula_trans background source target a b c ih₁ ih₂

/-- Joining two classes of a finite setoid lowers the quotient count
by at most one. The source class is omitted to obtain an injection of
all remaining old classes into the new quotient. -/
theorem setoidComponentCount_le_plusEdge_add_one
    [Fintype V] (background : Setoid V) (source target : V) :
    setoidComponentCount background ≤
      setoidComponentCount
        (backgroundPlusEdgeSetoid background source target) + 1 := by
  classical
  let joined := backgroundPlusEdgeSetoid background source target
  let oldSource : Quotient background := Quotient.mk _ source
  let forward : Quotient background → Quotient joined := fun q =>
    Quotient.liftOn q (fun v => Quotient.mk joined v) (by
      intro u v huv
      apply Quotient.sound
      exact Relation.EqvGen.rel _ _ (Or.inl huv))
  have hinj :
      ((Finset.univ : Finset (Quotient background)).erase oldSource :
        Set (Quotient background)).InjOn forward := by
    intro q hq r hr heq
    induction q using Quotient.inductionOn with
    | _ u =>
      induction r using Quotient.inductionOn with
      | _ v =>
        have hnotu : ¬background u source := by
          intro hu
          exact (Finset.mem_erase.mp hq).1 (Quotient.sound hu)
        have hnotv : ¬background v source := by
          intro hv
          exact (Finset.mem_erase.mp hr).1 (Quotient.sound hv)
        have hjoined : joined u v := Quotient.exact heq
        have hformula := backgroundPlusEdgeSetoid_implies_joinFormula
          background source target u v hjoined
        rcases hformula with hold | ⟨hsource, _⟩ | ⟨_, hsource⟩
        · exact Quotient.sound hold
        · exact False.elim (hnotu hsource)
        · exact False.elim (hnotv (background.iseqv.symm hsource))
  have hcard :
      ((Finset.univ : Finset (Quotient background)).erase oldSource).card ≤
        Fintype.card (Quotient joined) := by
    simpa using Finset.card_le_card_of_injOn forward
      (s := (Finset.univ : Finset (Quotient background)).erase oldSource)
      (t := (Finset.univ : Finset (Quotient joined)))
      (by intro q hq; simp) hinj
  have herase :
      ((Finset.univ : Finset (Quotient background)).erase oldSource).card =
        Fintype.card (Quotient background) - 1 := by
    simp [Finset.card_erase_of_mem]
  change Fintype.card (Quotient background) ≤
    Fintype.card (Quotient joined) + 1
  rw [herase] at hcard
  have hpos : 0 < Fintype.card (Quotient background) :=
    Fintype.card_pos_iff.mpr ⟨oldSource⟩
  omega

private theorem selectedStep_insert_iff
    [DecidableEq E]
    (graph : EdgeOccurrenceGraph V E) (selected : Finset E)
    (edge : E) (u v : V) :
    graph.selectedStep (insert edge selected) u v ↔
      graph.selectedStep selected u v ∨
        (u = graph.source edge ∧ v = graph.target edge) := by
  classical
  constructor
  · rintro ⟨candidate, hcandidate, rfl, rfl⟩
    rcases Finset.mem_insert.mp hcandidate with rfl | hselected
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨candidate, hselected, rfl, rfl⟩
  · rintro (⟨candidate, hselected, rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨candidate, Finset.mem_insert_of_mem hselected, rfl, rfl⟩
    · exact ⟨edge, Finset.mem_insert_self _ _, rfl, rfl⟩

/-- Inserting an edge occurrence has exactly the effect of joining
its two endpoint classes in the old selected-edge setoid. -/
theorem selectedSetoid_insert
    [DecidableEq E]
    (graph : EdgeOccurrenceGraph V E) (selected : Finset E)
    (edge : E) :
    graph.selectedSetoid (insert edge selected) =
      backgroundPlusEdgeSetoid (graph.selectedSetoid selected)
        (graph.source edge) (graph.target edge) := by
  classical
  apply Setoid.ext
  intro u v
  constructor
  · intro h
    apply (backgroundPlusEdge_generated_iff
      (graph.selectedStep selected) (graph.source edge)
      (graph.target edge) u v).mpr
    have hSub : Subrelation
        (graph.selectedStep (insert edge selected))
        (fun x y => graph.selectedStep selected x y ∨
          (x = graph.source edge ∧ y = graph.target edge)) := by
      intro x y hstep
      exact (selectedStep_insert_iff graph selected edge x y).mp hstep
    exact (Relation.EqvGen.eqvGen_mono
      (fun _ _ hstep => hSub hstep)) u v h
  · intro h
    have hraw := (backgroundPlusEdge_generated_iff
      (graph.selectedStep selected) (graph.source edge)
      (graph.target edge) u v).mp h
    have hSub : Subrelation
        (fun x y => graph.selectedStep selected x y ∨
          (x = graph.source edge ∧ y = graph.target edge))
        (graph.selectedStep (insert edge selected)) := by
      intro x y hstep
      exact (selectedStep_insert_iff graph selected edge x y).mpr hstep
    exact (Relation.EqvGen.eqvGen_mono
      (fun _ _ hstep => hSub hstep)) u v hraw

theorem componentCount_le_insert_add_one
    [Fintype V] [Fintype E] [DecidableEq E]
    (graph : EdgeOccurrenceGraph V E) (selected : Finset E)
    (edge : E) :
    graph.componentCount selected ≤
      graph.componentCount (insert edge selected) + 1 := by
  unfold componentCount
  rw [selectedSetoid_insert]
  exact setoidComponentCount_le_plusEdge_add_one
    (graph.selectedSetoid selected)
    (graph.source edge) (graph.target edge)

/-- A selected edge occurrence can raise graphic rank by at most one,
even when it is a loop or parallel to an earlier edge. -/
theorem graphicRank_le_selectedCard
    [Fintype V] [Fintype E] [DecidableEq E]
    (graph : EdgeOccurrenceGraph V E) (selected : Finset E) :
    graph.graphicRank selected ≤ selected.card := by
  classical
  induction selected using Finset.induction_on with
  | empty =>
      simp [graphicRank, componentCount_empty]
  | @insert edge old hnot ih =>
      have hmerge := graph.componentCount_le_insert_add_one old edge
      have hold := graph.componentCount_le_card old
      have hnew := graph.componentCount_le_card (insert edge old)
      rw [Finset.card_insert_of_notMem hnot]
      unfold graphicRank at ih ⊢
      omega

/-- Selecting more named edge occurrences can only merge components. -/
theorem componentCount_antitone
    [Fintype V] [Fintype E]
    (graph : EdgeOccurrenceGraph V E)
    {selected larger : Finset E} (hsub : selected ⊆ larger) :
    graph.componentCount larger ≤ graph.componentCount selected := by
  classical
  have hrel : ∀ u v : V,
      (graph.selectedSetoid selected) u v →
        (graph.selectedSetoid larger) u v := by
    intro u v h
    apply Relation.EqvGen.eqvGen_mono
      (r := graph.selectedStep selected)
      (r' := graph.selectedStep larger)
    · intro x y hstep
      obtain ⟨edge, hedge, hx, hy⟩ := hstep
      exact ⟨edge, hsub hedge, hx, hy⟩
    · exact h
  let forward : Quotient (graph.selectedSetoid selected) →
      Quotient (graph.selectedSetoid larger) := fun q =>
    Quotient.liftOn q (Quotient.mk _) (by
      intro u v huv
      exact Quotient.sound (hrel u v huv))
  have hsurj : Function.Surjective forward := by
    intro q
    induction q using Quotient.inductionOn with
    | _ vertex => exact ⟨Quotient.mk _ vertex, rfl⟩
  unfold componentCount
  exact Fintype.card_le_of_surjective forward hsurj

theorem graphicRank_mono
    [Fintype V] [Fintype E]
    (graph : EdgeOccurrenceGraph V E)
    {selected larger : Finset E} (hsub : selected ⊆ larger) :
    graph.graphicRank selected ≤ graph.graphicRank larger := by
  have hcomponents := graph.componentCount_antitone hsub
  have hsmall := graph.componentCount_le_card selected
  have hlarge := graph.componentCount_le_card larger
  unfold graphicRank
  omega

/-- The inequality needed to interpret the diagonal rank exponent
without truncation in `ℕ`. It holds for loops, bridges, parallel edges,
and disconnected multigraphs with isolated vertices. -/
theorem graphicRank_diagonalBound
    [Fintype V] [Fintype E] [DecidableEq E]
    (graph : EdgeOccurrenceGraph V E) (selected : Finset E) :
    2 * graph.graphicRank selected ≤
      graph.graphicRank Finset.univ + selected.card := by
  have hcard := graph.graphicRank_le_selectedCard selected
  have hmono := graph.graphicRank_mono
    (Finset.subset_univ selected)
  omega

end Undec.Core.Holant.Problem.EdgeOccurrenceGraph
