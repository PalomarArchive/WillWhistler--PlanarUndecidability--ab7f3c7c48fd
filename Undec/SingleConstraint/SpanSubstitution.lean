module

public import Undec.SingleConstraint.ThreeValues

/-! Simultaneous replacement of corollas by witnesses from an open planar span. -/

@[expose] public section

namespace Undec.SingleConstraint

open Undec.Core.Holant.Diagram
open Undec.Core.Holant.Diagram.OrderedGadget
open scoped BigOperators

variable {q : ℕ}

/-- Open planar values using two copies of the specified constraint and any equality vertices. -/
def pairedGadgetValues (F : Signature Qbar q) (w : ℕ) : Set ((Fin w → Fin q) → Qbar) :=
  {t | ∃ g : OrderedGadget Qbar q w, g.IsComponentwiseOuterPlane ∧
    ∃ extra : List (Signature Qbar q), (vertexContents g).Perm (List.replicate 2 F ++ extra) ∧
      (∀ E ∈ extra, E = equality Qbar q E.arity) ∧ g.evaluate = t}

private def gadgetStrip : {m : ℕ} → {width : Fin m → ℕ} →
    (∀ i, OrderedGadget Qbar q (width i)) → OrderedGadget Qbar q (∑ i, width i)
  | 0, _, _ => (OrderedGadget.empty Qbar q).castPortCount (by simp)
  | m + 1, width, g =>
      ((gadgetStrip (fun i : Fin m => g i.castSucc)).juxtapose (g (Fin.last m))).castPortCount
        (Fin.sum_univ_castSucc width).symm

private theorem gadgetStrip_planar {m : ℕ} {width : Fin m → ℕ}
    (g : ∀ i, OrderedGadget Qbar q (width i)) (h : ∀ i, (g i).IsComponentwiseOuterPlane) :
    (gadgetStrip g).IsComponentwiseOuterPlane := by
  induction m with
  | zero => exact castPortCount_isComponentwiseOuterPlane _ _ (empty_isComponentwiseOuterPlane Qbar q)
  | succ m ih =>
      apply castPortCount_isComponentwiseOuterPlane
      exact juxtapose_isComponentwiseOuterPlane _ _ (ih _ (fun i => h i.castSucc)) (h (Fin.last m))

private theorem gadgetStrip_corolla {m : ℕ} (sig : Fin m → Signature Qbar q) :
    gadgetStrip (fun i => vertexCorolla (sig i)) = corollaStrip sig := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [gadgetStrip, corollaStrip, ← ih (sig ∘ Fin.castSucc)]; rfl

private theorem evaluate_gadgetStrip {m : ℕ} {width : Fin m → ℕ}
    (g : ∀ i, OrderedGadget Qbar q (width i)) (a : Fin (∑ i, width i) → Fin q) :
    (gadgetStrip g).evaluate a = ∏ i, (g i).evaluate (fun j => a (finSigmaFinEquiv ⟨i, j⟩)) := by
  induction m with
  | zero => simp [gadgetStrip, evaluate_castPortCount]
  | succ m ih =>
      rw [gadgetStrip, evaluate_castPortCount, evaluate_juxtapose, ih, Fin.prod_univ_castSucc]
      simp only [Function.comp_apply, stripSlot_castSucc, stripSlot_last]
      rfl

private theorem gadgetStrip_contents {m : ℕ} {width : Fin m → ℕ} (F : Signature Qbar q)
    (g : ∀ i, OrderedGadget Qbar q (width i)) (extras : Fin m → List (Signature Qbar q))
    (h : ∀ i, (vertexContents (g i)).Perm (List.replicate 2 F ++ extras i)) :
    (vertexContents (gadgetStrip g)).Perm
      (List.replicate (2 * m) F ++ (List.ofFn extras).flatten) := by
  induction m with
  | zero => simp [gadgetStrip]
  | succ m ih =>
      rw [gadgetStrip, vertexContents_cast, vertexContents_juxtapose]
      have base := ih (fun i : Fin m => g i.castSucc) (extras ∘ Fin.castSucc) (fun i => h i.castSucc)
      refine (base.append (h (Fin.last m))).trans ?_
      rw [List.ofFn_succ_last, List.flatten_append, List.flatten_singleton, Nat.mul_succ, List.replicate_add]
      simp only [List.append_assoc]
      apply List.Perm.append_left
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.Perm.append_right _ List.perm_append_comm

private noncomputable def closeMultilinear {m : ℕ} (width : Fin m → ℕ)
    (sink : OrderedGadget Qbar q (∑ i, width i)) (wire : Wiring q (∑ i, width i)) :
    MultilinearMap Qbar (fun i => (Fin (width i) → Fin q) → Qbar) Qbar :=
  ∑ row, ∑ column : Fin (∑ i, width i) → Fin q,
    (wire.operatorMatrix row column * sink.evaluate row) •
      ((MultilinearMap.mkPiAlgebraFin Qbar m Qbar).compLinearMap fun i =>
        LinearMap.proj (fun j => (column ∘ Fin.revPerm) (finSigmaFinEquiv ⟨i, j⟩)))

private theorem closeMultilinear_value {m : ℕ} {width : Fin m → ℕ}
    (g : ∀ i, OrderedGadget Qbar q (width i)) (sink : OrderedGadget Qbar q (∑ i, width i))
    (wire : Wiring q (∑ i, width i)) :
    closeMultilinear width sink wire (fun i => (g i).evaluate) =
      (closeWith (gadgetStrip g) sink wire).evaluate Fin.elim0 := by
  rw [closeWith_value]
  simp only [closeMultilinear, sum_apply, smul_apply, smul_eq_mul, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebraFin_apply, LinearMap.proj_apply, List.prod_ofFn]
  change (∑ row, ∑ column, _) = ∑ row, (∑ column, (gadgetStrip g).evaluate (column ∘ Fin.revPerm) *
    wire.operatorMatrix row column) * sink.evaluate row
  apply Finset.sum_congr rfl
  intro row _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro column _
  rw [evaluate_gadgetStrip]
  ring

/-- A nonzero closed value from a strip of corollas and equality wiring survives
replacement by some choice of planar generators of the open spans. -/
theorem exists_span_substitution {k : ℕ} (F : Signature Qbar q) (sig : Fin k → Signature Qbar q)
    (hspan : ∀ i, (vertexCorolla (sig i)).evaluate ∈ Submodule.span Qbar (pairedGadgetValues F (sig i).arity))
    (sink : OrderedGadget Qbar q (totalArity sig)) (sinkPlane : sink.IsComponentwiseOuterPlane)
    (sinkEquality : ∀ E ∈ vertexContents sink, E = equality Qbar q E.arity)
    (wire : Wiring q (totalArity sig)) (wireEquality : EqualityWiring q wire)
    (nonzero : (closeWith (corollaStrip sig) sink wire).evaluate Fin.elim0 ≠ 0) :
    ∃ g : OrderedGadget Qbar q 0, g.IsComponentwiseOuterPlane ∧ g.evaluate Fin.elim0 ≠ 0 ∧
      ∃ extra : List (Signature Qbar q), (vertexContents g).Perm (List.replicate (2 * k) F ++ extra) ∧
        ∀ E ∈ extra, E = equality Qbar q E.arity := by
  classical
  let width (i : Fin k) := (sig i).arity
  let M := closeMultilinear width sink wire
  have input : M (fun i => (vertexCorolla (sig i)).evaluate) ≠ 0 := by
    rw [show M (fun i => (vertexCorolla (sig i)).evaluate) =
      (closeWith (corollaStrip sig) sink wire).evaluate Fin.elim0 from
      (closeMultilinear_value (fun i => vertexCorolla (sig i)) sink wire).trans
        (congrArg (fun g => (closeWith g sink wire).evaluate Fin.elim0) (gadgetStrip_corolla sig))]
    exact nonzero
  have finiteExpansion (i : Fin k) := (Submodule.mem_span_iff_exists_finset_subset).mp (hspan i)
  choose coeff terms subset coeffSupport expansion using finiteExpansion
  have inputExpansion : (fun i => (vertexCorolla (sig i)).evaluate) =
      fun i => ∑ t ∈ terms i, coeff i t • t := funext fun i => (expansion i).symm
  rw [inputExpansion, M.map_sum_finset (fun i t => coeff i t • t) terms] at input
  obtain ⟨selected, hselected, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero input
  have hM : M selected ≠ 0 := by
    intro zero
    apply hn
    rw [M.map_smul_univ, zero, smul_zero]
  have hm (i : Fin k) : selected i ∈ pairedGadgetValues F (width i) :=
    subset i ((Fintype.mem_piFinset.mp hselected) i)
  choose g plane extras contents eq value using hm
  let source := gadgetStrip g
  let closed := closeWith source sink wire
  have hClosed : closed.evaluate Fin.elim0 ≠ 0 := by
    have hs : (fun i => (g i).evaluate) = selected := funext value
    have he := closeMultilinear_value g sink wire
    rw [hs] at he
    exact he.symm.trans_ne hM
  let tail := vertexContents wire ++ vertexContents sink
  let extra := (List.ofFn extras).flatten ++ tail
  refine ⟨closed, closeWith_planar (gadgetStrip_planar g plane) sinkPlane wireEquality.planar, hClosed,
    extra, ?_, ?_⟩
  · rw [closeWith_contents]
    simpa only [source, extra, tail, List.append_assoc] using (gadgetStrip_contents F g extras contents).append_right tail
  · intro E hE
    rcases List.mem_append.mp hE with hE | hE
    · obtain ⟨row, hrow, hmem⟩ := List.mem_flatten.mp hE
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hrow
      exact eq i E hmem
    · exact (List.mem_append.mp hE).elim (wireEquality.vertexContents E) (sinkEquality E)

/-- A span replacement of a nonempty corolla strip gives a public network with
twice as many constraint vertices. -/
theorem hasNetwork_of_span_substitution {k : ℕ} (F : Signature Qbar q) (sig : Fin k → Signature Qbar q)
    (hspan : ∀ i, (vertexCorolla (sig i)).evaluate ∈ Submodule.span Qbar (pairedGadgetValues F (sig i).arity))
    (sink : OrderedGadget Qbar q (totalArity sig)) (sinkPlane : sink.IsComponentwiseOuterPlane)
    (sinkEquality : ∀ E ∈ vertexContents sink, E = equality Qbar q E.arity)
    (wire : Wiring q (totalArity sig)) (wireEquality : EqualityWiring q wire)
    (nonzero : (closeWith (corollaStrip sig) sink wire).evaluate Fin.elim0 ≠ 0) (positive : 1 ≤ k) :
    HasNetwork F (2 * k) := by
  obtain ⟨g, plane, ne, extra, contents, eq⟩ :=
    exists_span_substitution F sig hspan sink sinkPlane sinkEquality wire wireEquality nonzero
  exact hasNetwork_of_closedDiagram_perm F g plane ne extra contents eq (by omega)

end Undec.SingleConstraint
