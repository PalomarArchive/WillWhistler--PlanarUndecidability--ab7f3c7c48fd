module

public import Undec.SingleConstraint.PlanarRouting
public import Undec.Core.Holant.Diagram.OrderedGadgetRectangularVertical
public import Undec.Core.Holant.Diagram.OrderedGadgetCorolla

/-! The ordered list of vertex labels is preserved by wire gluing. -/

@[expose] public section

namespace Undec.SingleConstraint

open Undec.Core.Holant.Diagram
open Undec.Core.Holant.Diagram.OrderedGadget
open Undec.Core.Holant (Tensor)

variable {q m n : ℕ}

/-- Changing only the type-level boundary count does not change the shape. -/
theorem castPortCount_shape (g : OrderedGadget Qbar q m) (eq : m = n) :
    (g.castPortCount eq).shape = g.shape := by
  cases eq
  rfl

theorem closePair_shape_congr {g g' : OrderedGadget Qbar q n}
    (same : g.shape = g'.shape) (a b : Fin n) (different : a ≠ b) :
    (g.closePair a b different).shape = (g'.closePair a b different).shape := by
  cases g
  cases g'
  cases same
  rfl

private theorem middleFold_shape_congr {a b w : ℕ} {g g' : OrderedGadget Qbar q (a + w + w + b)}
    (same : g.shape = g'.shape) :
    (middleFold a b w g).shape = (middleFold a b w g').shape := by
  induction w with
  | zero => simpa only [middleFold, castPortCount_shape] using same
  | succ w ih =>
      apply ih
      simp only [middleStep, castPortCount_shape]
      exact closePair_shape_congr same _ _ _

/-- The geometry of a rectangular composition depends only on the two shapes. -/
theorem rectangularVerticalCompose_shape_congr {a b c : ℕ} {g g' : OrderedGadget Qbar q (a + b)}
    {h h' : OrderedGadget Qbar q (b + c)} (first : g.shape = g'.shape) (second : h.shape = h'.shape) :
    (g.rectangularVerticalCompose h).shape = (g'.rectangularVerticalCompose h').shape := by
  apply middleFold_shape_congr (a := a) (b := c) (w := b)
  simp only [castPortCount_shape]
  change g.shape.disjointUnion h.shape = g'.shape.disjointUnion h'.shape
  rw [first, second]

/-- The tensors at the internal vertices of a gadget, in their code order. -/
def vertexContents (gadget : OrderedGadget Qbar q n) : List (Undec.Signature Qbar q) :=
  List.ofFn fun v => ⟨gadget.shape.arity v, gadget.signature v⟩

@[simp] theorem vertexContents_length (gadget : OrderedGadget Qbar q n) :
    (vertexContents gadget).length = gadget.shape.vertexCount := List.length_ofFn

@[simp] theorem vertexContents_empty (q : ℕ) :
    vertexContents (OrderedGadget.empty Qbar q) = [] := rfl

@[simp] private theorem vertexContents_strand (q : ℕ) :
    vertexContents (OrderedGadget.strand Qbar q) = [] := rfl

@[simp] theorem vertexContents_cast (gadget : OrderedGadget Qbar q m) (h : m = n) :
    vertexContents (gadget.castPortCount h) = vertexContents gadget := by
  cases h
  rfl

@[simp] private theorem vertexContents_relabel (gadget : OrderedGadget Qbar q n)
    (permutation : Equiv.Perm (Fin n)) : vertexContents (gadget.relabel permutation) =
      vertexContents gadget := rfl

/-- Rotating the exposed boundary preserves the internal vertex labels. -/
@[simp] theorem vertexContents_rotate (gadget : OrderedGadget Qbar q n) (steps : ℕ) :
    vertexContents (gadget.rotateExternalN steps) = vertexContents gadget := by
  induction steps generalizing gadget with
  | zero => rfl
  | succ steps ih =>
      rw [rotateExternalN, ih, rotateExternal, vertexContents_relabel]

@[simp] private theorem vertexContents_closePair (gadget : OrderedGadget Qbar q n)
    (a b : Fin n) (different : a ≠ b) :
    vertexContents (gadget.closePair a b different) = vertexContents gadget := rfl

private theorem pack_cast {a b : ℕ} (h : b = a) (table : (Fin a → Fin q) → Qbar) :
    (⟨b, Tensor.castArity h table⟩ : Undec.Signature Qbar q) = ⟨a, table⟩ := by
  cases h
  rfl

@[simp] theorem vertexContents_juxtapose (first : OrderedGadget Qbar q m)
    (second : OrderedGadget Qbar q n) :
    vertexContents (first.juxtapose second) = vertexContents first ++ vertexContents second := by
  unfold vertexContents
  rw [← List.ofFn_fin_append]
  congr 1
  funext i
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · simp only [juxtapose, ShapeCode.disjointUnionSignature, Fin.addCases_left, Fin.append_left]
    exact pack_cast _ _
  · simp only [juxtapose, ShapeCode.disjointUnionSignature, Fin.addCases_right, Fin.append_right]
    exact pack_cast _ _

@[simp] private theorem vertexContents_horizontal (first : Wiring q m) (second : Wiring q n) :
    vertexContents (first.horizontalJuxtapose second) =
      vertexContents first ++ vertexContents second := by
  unfold horizontalJuxtapose
  simp

@[simp] private theorem vertexContents_verticalFold (width remaining : ℕ)
    (gadget : OrderedGadget Qbar q (width + remaining + remaining + width)) :
    vertexContents (verticalFold width remaining gadget) = vertexContents gadget := by
  induction remaining with
  | zero => simp [verticalFold]
  | succ remaining ih => rw [verticalFold, ih]; simp [verticalStep]

@[simp] private theorem vertexContents_vertical (first second : Wiring q n) :
    vertexContents (first.verticalCompose second) = vertexContents first ++ vertexContents second := by
  simp [verticalCompose]

@[simp] private theorem vertexContents_middleFold (left right remaining : ℕ)
    (gadget : OrderedGadget Qbar q (left + remaining + remaining + right)) :
    vertexContents (middleFold left right remaining gadget) = vertexContents gadget := by
  induction remaining with
  | zero => simp [middleFold]
  | succ remaining ih => rw [middleFold, ih]; simp [middleStep]

@[simp] theorem vertexContents_rectangular {a b c : ℕ}
    (first : OrderedGadget Qbar q (a + b)) (second : OrderedGadget Qbar q (b + c)) :
    vertexContents (first.rectangularVerticalCompose second) =
      vertexContents first ++ vertexContents second := by
  simp [rectangularVerticalCompose]

@[simp] private theorem vertexContents_identity (q n : ℕ) :
    vertexContents (OrderedGadget.identity Qbar q n) = [] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih]

/-- A wiring diagram has only equality tensors at its internal vertices. -/
theorem EqualityWiring.vertexContents {gadget : Wiring q n} (wire : EqualityWiring q (w := n) gadget) :
    ∀ sig ∈ SingleConstraint.vertexContents gadget, sig = Undec.equality Qbar q sig.arity := by
  induction wire with
  | identity w => simp
  | of_plane gadget _ tables =>
      intro sig hs
      obtain ⟨iv, rfl⟩ := List.mem_ofFn.mp hs
      exact congrArg (Undec.Signature.mk (gadget.shape.arity iv)) (tables iv)
  | block term h =>
      intro sig hs
      rw [SingleConstraint.vertexContents, List.mem_ofFn] at hs
      obtain ⟨iv, rfl⟩ := hs
      exact congrArg (Undec.Signature.mk ((partitionGadget Qbar q term h).shape.arity iv))
        (partitionGadget_signature Qbar q term h iv)
  | horizontal _ _ first second =>
      intro sig hs
      rw [vertexContents_horizontal, List.mem_append] at hs
      exact hs.elim (first sig) (second sig)
  | vertical _ _ first second =>
      intro sig hs
      rw [vertexContents_vertical, List.mem_append] at hs
      exact hs.elim (first sig) (second sig)

/-- A corolla whose input tensor is given in its vertex's cyclic order, with the
boundary read in reverse order. -/
def vertexCorolla (sig : Undec.Signature Qbar q) : OrderedGadget Qbar q sig.arity :=
  OrderedGadget.corolla q sig.arity fun state => sig.table (state ∘ Fin.revPerm)

@[simp] theorem vertexContents_corolla (sig : Undec.Signature Qbar q) :
    vertexContents (vertexCorolla sig) = [sig] := by
  change List.ofFn (fun _ : Fin 1 =>
    (⟨sig.arity, fun state => sig.table (fun i => state (Fin.rev (Fin.rev i)))⟩ :
      Undec.Signature Qbar q)) = [sig]
  simp only [List.ofFn_succ, List.ofFn_zero]
  have h : (⟨sig.arity, fun state => sig.table (fun i => state (Fin.rev (Fin.rev i)))⟩ :
      Undec.Signature Qbar q) = sig := by simp [Fin.rev_rev]
  exact congrArg (· :: []) h

@[simp] theorem evaluate_vertexCorolla (sig : Undec.Signature Qbar q)
    (state : Fin sig.arity → Fin q) :
    (vertexCorolla sig).evaluate state = sig.table (state ∘ Fin.revPerm) :=
  evaluate_corolla _ _ _ _

theorem vertexCorolla_planar (sig : Undec.Signature Qbar q) :
    (vertexCorolla sig).IsComponentwiseOuterPlane :=
  corolla_isComponentwiseOuterPlane _ _ _

end Undec.SingleConstraint
