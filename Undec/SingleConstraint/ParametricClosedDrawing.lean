module

public import Undec.SingleConstraint.ThreeValues

/-! A fixed planar drawing gives a fixed closed network and a scalar. -/

@[expose] public section

namespace Undec.SingleConstraint

open Undec.Core.Holant.Diagram
open Undec.Core.Holant.Source
open Undec.Network
open scoped Classical BigOperators

private abbrev gadgetTensor {q : ℕ} (g : OrderedGadget Qbar q 0) (v : Fin g.shape.vertexCount) :
    Signature Qbar q := ⟨g.shape.arity v, g.signature v⟩

private theorem split_signatures {q k : ℕ} (g : OrderedGadget Qbar q 0) (F : Signature Qbar q)
    (extra : List (Signature Qbar q)) (size : g.shape.vertexCount = k + extra.length)
    (contents : vertexContents g = List.replicate k F ++ extra)
    (equalities : ∀ t ∈ extra, t = equality Qbar q t.arity) :
    (∀ i : Fin k, gadgetTensor g ((Fin.castAdd extra.length i).cast size.symm) = F) ∧
      ∀ i : Fin extra.length,
        let v := (Fin.natAdd k i).cast size.symm
        gadgetTensor g v = equality Qbar q (g.shape.arity v) := by
  let left (i : Fin k) := gadgetTensor g ((Fin.castAdd extra.length i).cast size.symm)
  let right (i : Fin extra.length) := gadgetTensor g ((Fin.natAdd k i).cast size.symm)
  have split : List.ofFn left ++ List.ofFn right = List.replicate k F ++ extra :=
    (ofFn_split_at size (gadgetTensor g)).symm.trans contents
  have leftEq := List.append_inj_left split (by simp)
  have rightEq := List.append_inj_right split (by simp)
  constructor
  · intro i
    have entry := congrArg (fun l : List (Signature Qbar q) => l[i.val]?) leftEq
    simpa [left, i.isLt] using entry
  · intro i
    have mem : right i ∈ extra := rightEq ▸ List.mem_ofFn.mpr ⟨i, rfl⟩
    exact equalities _ mem

private theorem eval_same_shape {q k : ℕ} (base g : OrderedGadget Qbar q 0)
    (same : g.shape = base.shape) (plane : base.IsComponentwiseOuterPlane) (F : Signature Qbar q)
    (extra : List (Signature Qbar q)) (size : base.shape.vertexCount = k + extra.length)
    (contents : vertexContents g = List.replicate k F ++ extra)
    (equalities : ∀ t ∈ extra, t = equality Qbar q t.arity) :
    let map := diagramRotationMap base plane
    let left : List (List (Fin map.dartCount)) :=
      List.ofFn (fun i : Fin k => diagramPortRow base ((Fin.castAdd extra.length i).cast size.symm))
    let right : List (List (Fin map.dartCount)) :=
      List.ofFn (fun i : Fin extra.length => diagramPortRow base ((Fin.natAdd k i).cast size.symm))
    g.evaluate Fin.elim0 = (q : Qbar) ^ base.shape.circles *
      ∑ s : EqualityColouring map.pairing right q,
        ConstraintRows.constraintWeight F left s.val := by
  rcases base with ⟨shape, boundaryEq, well, baseSig⟩
  rcases g with ⟨shape', boundaryEq', well', sig⟩
  dsimp only at same
  cases same
  let g : OrderedGadget Qbar q 0 := ⟨shape, boundaryEq', well', sig⟩
  let base : OrderedGadget Qbar q 0 := ⟨shape, boundaryEq, well, baseSig⟩
  have gPlane : g.IsComponentwiseOuterPlane := plane
  obtain ⟨leftSig, rightSig⟩ := split_signatures g F extra size contents equalities
  exact value_of_closedDiagram_split F g gPlane (finCongr size.symm) leftSig rightSig

/-- A closed plane drawing with a fixed shape and fixed designated
constraint vertices can be encoded uniformly in the constraint table. -/
theorem exists_uniform_code_of_closedDrawing {q n k : ℕ}
    (G : ((Fin n → Fin q) → Qbar) → OrderedGadget Qbar q 0)
    (same : ∀ F, (G F).shape = (G 0).shape) (plane : (G 0).IsComponentwiseOuterPlane)
    (extra : List (Signature Qbar q))
    (contents : ∀ F, vertexContents (G F) = List.replicate k ⟨n, F⟩ ++ extra)
    (equalities : ∀ t ∈ extra, t = equality Qbar q t.arity) :
    ∃ c : Code, c.legs = [] ∧ c.IsPlane ∧ c.left.length = k ∧
      ∃ scalar : Qbar, ∀ F,
        c.WellFormed (cspPalette ⟨n, F⟩) ∧
        (G F).evaluate Fin.elim0 = scalar * holant (cspPalette ⟨n, F⟩) c := by
  let base := G 0
  let map := diagramRotationMap base plane
  have size : base.shape.vertexCount = k + extra.length := by
    simpa only [vertexContents_length, List.length_append, List.length_replicate] using
      congrArg List.length (contents 0)
  let left : List (List (Fin map.dartCount)) :=
    List.ofFn (fun i : Fin k => diagramPortRow base ((Fin.castAdd extra.length i).cast size.symm))
  let right : List (List (Fin map.dartCount)) :=
    List.ofFn (fun i : Fin extra.length => diagramPortRow base ((Fin.natAdd k i).cast size.symm))
  have rows : VertexRows map.rotation (right ++ left) := by
    have eq : List.ofFn (diagramPortRow base) = left ++ right :=
      ofFn_split_at size (diagramPortRow base)
    exact (eq ▸ closedDiagram_vertexRows base plane).perm List.perm_append_comm
  have arity : ∀ row ∈ left, row.length = n := by
    intro row hrow
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hrow
    have sig := (split_signatures base ⟨n, 0⟩ extra size (contents 0) equalities).1 i
    exact List.length_ofFn.trans (congrArg Signature.arity sig)
  obtain ⟨drawn, len, reads⟩ := ConstraintRows.of_planar_rows_uniform q map
    (diagramRotationMap_planar base plane) left right rows arity
  obtain ⟨c, closed, planar, count, scalar, codes⟩ := drawn.exists_uniform_code q
  refine ⟨c, closed, planar, count.trans (len.trans List.length_ofFn),
    (q : Qbar) ^ base.shape.circles * scalar, fun F => ?_⟩
  obtain ⟨well, codeValue⟩ := codes F
  refine ⟨well, ?_⟩
  have eval := eval_same_shape base (G F) (same F) plane ⟨n, F⟩ extra size (contents F) equalities
  change (G F).evaluate Fin.elim0 = (q : Qbar) ^ base.shape.circles *
    ∑ s : EqualityColouring map.pairing right q, ConstraintRows.constraintWeight ⟨n, F⟩ left s.val at eval
  rw [eval, ← reads F, codeValue, mul_assoc]

end Undec.SingleConstraint
