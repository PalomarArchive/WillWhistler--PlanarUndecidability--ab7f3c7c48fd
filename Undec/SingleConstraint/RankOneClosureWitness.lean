module

public import Undec.SingleConstraint.ThreeValues

/-! Closed planar gadgets with an exact number of constraint copies. -/

@[expose] public section

namespace Undec.SingleConstraint.RankOneClosure

open Undec.Core.Holant.Diagram
open Undec.Core.Holant.Diagram.OrderedGadget

variable {q w v k r : ℕ} {F G : Signature Qbar q} {allowExtras : Bool}

/-- A gadget contains the designated copies of a constraint and only equality
tensors at its remaining vertices. -/
def HasCopies (g : OrderedGadget Qbar q w) (F : Signature Qbar q) (k : ℕ)
    (allowExtras : Bool := true) : Prop :=
  ∃ extras, (vertexContents g).Perm (List.replicate k F ++ extras) ∧
    ∀ t ∈ extras, allowExtras ∧ t = equality Qbar q t.arity

theorem HasCopies.exact {g : OrderedGadget Qbar q w} (copies : HasCopies g F k false) :
    vertexContents g = List.replicate k F := by
  obtain ⟨extras, perm, allowed⟩ := copies
  cases extras with
  | nil => simpa only [List.append_nil, List.perm_replicate] using perm
  | cons t rest => exact (Bool.false_ne_true (allowed t List.mem_cons_self).1).elim

/-- A closed planar gadget of nonzero value with exactly `k` copies of `F`. -/
def Closed (F : Signature Qbar q) (k : ℕ) : Prop :=
  ∃ g : OrderedGadget Qbar q 0,
    g.IsComponentwiseOuterPlane ∧ HasCopies g F k ∧ g.evaluate Fin.elim0 ≠ 0

/-- A planar gadget with `r` copies of `F` whose boundary tensor, read in reverse
order, is a nonzero scalar multiple of `G`. -/
def Realization (F G : Signature Qbar q) (r : ℕ) (allowExtras : Bool := true) : Prop :=
  ∃ g : OrderedGadget Qbar q G.arity, g.IsComponentwiseOuterPlane ∧ HasCopies g F r allowExtras ∧
    ∃ scalar : Qbar, scalar ≠ 0 ∧ ∀ x, g.evaluate x = scalar * G.table (x ∘ Fin.revPerm)

theorem HasCopies.corolla (F : Signature Qbar q) : HasCopies (vertexCorolla F) F 1 allowExtras := by
  exact ⟨[], by simp, by simp⟩

theorem HasCopies.equalityCorolla (F : Signature Qbar q) (a : ℕ) :
    HasCopies (vertexCorolla (equality Qbar q a)) F 0 := by
  exact ⟨[equality Qbar q a], by simp, by simp [equality]⟩

theorem HasCopies.of_contents_eq {g : OrderedGadget Qbar q w} {h : OrderedGadget Qbar q v}
    (copies : HasCopies g F k allowExtras) (contents : vertexContents h = vertexContents g) :
    HasCopies h F k allowExtras := by
  simpa only [HasCopies, contents] using copies

theorem HasCopies.cast {g : OrderedGadget Qbar q w} (copies : HasCopies g F k allowExtras) (h : w = v) :
    HasCopies (g.castPortCount h) F k allowExtras :=
  copies.of_contents_eq (vertexContents_cast g h)

theorem HasCopies.rotate {g : OrderedGadget Qbar q w} (copies : HasCopies g F k allowExtras) (steps : ℕ) :
    HasCopies (g.rotateExternalN steps) F k allowExtras :=
  copies.of_contents_eq (vertexContents_rotate g steps)

private theorem appendCopies {l l' : List (Signature Qbar q)}
    (left : ∃ xs, l.Perm (List.replicate k F ++ xs) ∧ ∀ t ∈ xs, allowExtras ∧ t = equality Qbar q t.arity)
    (right : ∃ ys, l'.Perm (List.replicate r F ++ ys) ∧ ∀ t ∈ ys, allowExtras ∧ t = equality Qbar q t.arity) :
    ∃ zs, (l ++ l').Perm (List.replicate (k + r) F ++ zs) ∧
      ∀ t ∈ zs, allowExtras ∧ t = equality Qbar q t.arity := by
  obtain ⟨xs, px, ex⟩ := left
  obtain ⟨ys, py, ey⟩ := right
  refine ⟨xs ++ ys, (px.append py).trans ?_, fun t ht => ?_⟩
  · simpa only [List.replicate_add, List.append_assoc] using
      ((List.perm_append_comm (l₁ := xs) (l₂ := List.replicate r F)).append_right ys).append_left
        (List.replicate k F)
  · exact (List.mem_append.mp ht).elim (ex t) (ey t)

theorem HasCopies.juxtapose {first : OrderedGadget Qbar q w} {second : OrderedGadget Qbar q v}
    (left : HasCopies first F k allowExtras) (right : HasCopies second F r allowExtras) :
    HasCopies (first.juxtapose second) F (k + r) allowExtras := by
  unfold HasCopies
  rw [vertexContents_juxtapose]
  exact appendCopies left right

theorem HasCopies.rectangular {a b c : ℕ} {first : OrderedGadget Qbar q (a + b)}
    {second : OrderedGadget Qbar q (b + c)}
    (left : HasCopies first F k allowExtras) (right : HasCopies second F r allowExtras) :
    HasCopies (first.rectangularVerticalCompose second) F (k + r) allowExtras := by
  unfold HasCopies
  rw [vertexContents_rectangular]
  exact appendCopies left right

theorem Closed.hasNetwork (closed : Closed F k) (positive : 1 ≤ k) : HasNetwork F k := by
  obtain ⟨g, plane, ⟨extras, contents, equalities⟩, value⟩ := closed
  exact hasNetwork_of_closedDiagram_perm F g plane value extras contents (fun t ht => (equalities t ht).2) positive

theorem Realization.toClosed (realizes : Realization F G r)
    (nullary : G.arity = 0) (nonzero : ∃ x, G.table x ≠ 0) : Closed F r := by
  obtain ⟨g, plane, copies, scalar, scalar_ne, value⟩ := realizes
  obtain ⟨state, state_ne⟩ := nonzero
  refine ⟨g.castPortCount nullary, castPortCount_isComponentwiseOuterPlane _ _ plane,
    copies.cast nullary, ?_⟩
  rw [evaluate_castPortCount, value]
  have eq : (Fin.elim0 ∘ (finCongr nullary) ∘ Fin.revPerm : Fin G.arity → Fin q) = state := by
    funext i
    exact Fin.elim0 (i.cast nullary)
  exact mul_ne_zero scalar_ne (eq.symm ▸ state_ne)

theorem Closed.ofNonzeroNullary (nullary : F.arity = 0) (nonzero : ∃ x, F.table x ≠ 0) :
    Closed F 1 := by
  apply Realization.toClosed (G := F) _ nullary nonzero
  exact ⟨vertexCorolla F, vertexCorolla_planar F, HasCopies.corolla F, 1, one_ne_zero,
    fun x => by simp⟩

end Undec.SingleConstraint.RankOneClosure
