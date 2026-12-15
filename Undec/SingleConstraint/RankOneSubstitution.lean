module

public import Undec.SingleConstraint.RankOneClosureWitness
public import Undec.Core.Holant.Diagram.OrderedGadgetInsertionSum
import Undec.Core.Holant.Encoding.FinRemovalList

/-! Substitution at each designated vertex of a planar closure. -/

@[expose] public section

namespace Undec.SingleConstraint.RankOneClosure

open Undec.Core.Holant.Diagram
open Undec.Core.Holant.Diagram.OrderedGadget

variable {q w k r : ℕ} {F G : Signature Qbar q}

private abbrev atVertex (g : OrderedGadget Qbar q w) (i : Fin g.shape.vertexCount) :
    Signature Qbar q := ⟨g.shape.arity i, g.signature i⟩

private theorem pack_signature_cast {a b : ℕ} (h : b = a)
    (table : (Fin a → Fin q) → Qbar) :
    (⟨b, cast (congrArg (fun n => (Fin n → Fin q) → Qbar) h.symm) table⟩ : Signature Qbar q) =
      ⟨a, table⟩ := by
  cases h
  rfl

private theorem pack_tensor_cast {a b : ℕ} (h : b = a) (table : (Fin a → Fin q) → Qbar) :
    (⟨b, Undec.Core.Holant.Tensor.castArity h table⟩ : Signature Qbar q) = ⟨a, table⟩ := by
  cases h
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem contents_insert (host : OrderedGadget Qbar q w)
    (removed : Fin host.shape.vertexCount)
    (gadget : OrderedGadget Qbar q (host.shape.arity removed)) :
    vertexContents (host.insertVertex removed gadget) =
      (vertexContents host).eraseIdx removed.val ++ vertexContents gadget := by
  let prepared := ShapeCode.prepareSubstitution host.shape host.wellFormed removed
    gadget.shape.reverseBoundary (gadget.shape.reverseBoundary_wellFormed gadget.wellFormed)
    gadget.boundaryCount_eq
  let sig := ShapeCode.prepareReversedSubstitutionSignature host.shape host.wellFormed
    host.signature removed gadget.shape gadget.wellFormed gadget.signature gadget.boundaryCount_eq
  change List.ofFn (fun i => (⟨prepared.glueInterface.arity i,
    prepared.glueInterfaceSignature sig i⟩ : Signature Qbar q)) = _
  rw [List.ofFn_congr prepared.glueInterface_vertexCount]
  have labels : (fun i : Fin prepared.code.vertexCount => (⟨prepared.glueInterface.arity
      (i.cast prepared.glueInterface_vertexCount.symm),
      prepared.glueInterfaceSignature sig (i.cast prepared.glueInterface_vertexCount.symm)⟩ :
        Signature Qbar q)) = fun i => ⟨prepared.code.arity i, sig i⟩ := by
    funext i
    rw [ShapeCode.InterfaceCode.glueInterfaceSignature_eq_cast]
    refine (pack_signature_cast (prepared.glueInterface_arity _) _).trans ?_
    simp
  rw [labels]
  unfold vertexContents
  rw [← Undec.Core.Holant.Encoding.ofFn_removeOneEquivOfIndex_eraseIdx, ← List.ofFn_fin_append]
  congr 1
  funext i
  refine Fin.addCases (fun first => ?_) (fun second => ?_) i
  · simp only [sig, ShapeCode.prepareReversedSubstitutionSignature, ShapeCode.disjointUnionSignature,
      Fin.addCases_left, ShapeCode.exciseVertexSignature]
    change _ = Fin.append (fun j => atVertex host ((host.shape.survivingVertexEquiv removed).symm j).val)
      (atVertex gadget) (Fin.castAdd gadget.shape.vertexCount first)
    rw [Fin.append_left]
    exact pack_tensor_cast _ _
  · simp only [sig, ShapeCode.prepareReversedSubstitutionSignature, ShapeCode.disjointUnionSignature,
      Fin.addCases_right, Fin.append_right]
    exact pack_tensor_cast _ _

private theorem cast_realizes {a : ℕ} {table : (Fin a → Fin q) → Qbar}
    (label : (⟨a, table⟩ : Signature Qbar q) = G)
    (gadget : OrderedGadget Qbar q G.arity) (scalar : Qbar)
    (value : ∀ x, gadget.evaluate x = scalar * G.table (x ∘ Fin.revPerm))
    (ports : Fin a → Fin q) :
    (gadget.castPortCount (congrArg Signature.arity label).symm).evaluate (ports ∘ Fin.revPerm) =
      scalar * table ports := by
  subst G
  rw [evaluate_castPortCount, value]
  change scalar * table (((ports ∘ Fin.revPerm) ∘ Fin.cast rfl) ∘ Fin.revPerm) = scalar * table ports
  apply congrArg (fun x => scalar * table x)
  funext i
  simp

private theorem substitute_vertices (gadget : OrderedGadget Qbar q G.arity)
    (gadgetPlane : gadget.IsComponentwiseOuterPlane) (scalar : Qbar) (scalar_ne : scalar ≠ 0)
    (value : ∀ x, gadget.evaluate x = scalar * G.table (x ∘ Fin.revPerm))
    (k : ℕ) (other : List (Signature Qbar q)) (host : OrderedGadget Qbar q 0)
    (plane : host.IsComponentwiseOuterPlane) (nonzero : host.evaluate Fin.elim0 ≠ 0)
    (contents : (vertexContents host).Perm (List.replicate k G ++ other)) :
    ∃ closed : OrderedGadget Qbar q 0, closed.IsComponentwiseOuterPlane ∧
      closed.evaluate Fin.elim0 ≠ 0 ∧
      (vertexContents closed).Perm ((List.replicate k (vertexContents gadget)).flatten ++ other) := by
  induction k generalizing host other with
  | zero => exact ⟨host, plane, nonzero, contents⟩
  | succ k ih =>
      have mem : G ∈ vertexContents host := contents.mem_iff.mpr (by simp [List.replicate_succ])
      obtain ⟨removed, label : atVertex host removed = G⟩ := List.mem_ofFn.mp mem
      have erase : ((vertexContents host).eraseIdx removed.val).Perm
          (List.replicate k G ++ other) := by
        have index : (vertexContents host)[removed.val]? =
            (List.replicate (k + 1) G ++ other)[0]? := by
          rw [List.getElem?_eq_getElem (by simp)]
          simp [vertexContents, List.replicate_succ, ← label, atVertex]
        simpa only [List.replicate_succ, List.cons_append, List.eraseIdx_cons_zero] using
          contents.eraseIdx_of_getElem?_eq index
      let inserted := gadget.castPortCount (congrArg Signature.arity label).symm
      let next := host.insertVertex removed inserted
      have nextPlane : next.IsComponentwiseOuterPlane :=
        host.insertVertex_isComponentwiseOuterPlane _ _ plane
          (castPortCount_isComponentwiseOuterPlane _ _ gadgetPlane)
      have nextNonzero : next.evaluate Fin.elim0 ≠ 0 := by
        rw [host.evaluate_insertVertex_eq_mul_of_realizesSignature removed inserted scalar
          (cast_realizes label gadget scalar value)]
        exact mul_ne_zero scalar_ne nonzero
      have nextContents : (vertexContents next).Perm
          (List.replicate k G ++ (other ++ vertexContents gadget)) := by
        rw [contents_insert, vertexContents_cast, ← List.append_assoc]
        exact erase.append_right _
      obtain ⟨closed, closedPlane, closedNonzero, keep⟩ :=
        ih _ next nextPlane nextNonzero nextContents
      refine ⟨closed, closedPlane, closedNonzero, keep.trans ?_⟩
      simpa only [List.replicate_succ, List.flatten_cons, List.append_assoc] using
        (List.perm_append_comm (l₁ := (List.replicate k (vertexContents gadget)).flatten ++ other)
          (l₂ := vertexContents gadget))

private theorem repeat_contents {gadget : OrderedGadget Qbar q w} (copies : HasCopies gadget F r)
    (k : ℕ) : ∃ extra, ((List.replicate k (vertexContents gadget)).flatten).Perm
      (List.replicate (k * r) F ++ extra) ∧ ∀ t ∈ extra, t = equality Qbar q t.arity := by
  obtain ⟨extra, content, equalities⟩ := copies
  induction k with
  | zero => exact ⟨[], by simp, by simp⟩
  | succ k ih =>
      obtain ⟨others, perm, eqs⟩ := ih
      refine ⟨extra ++ others, ?_, fun t ht => (List.mem_append.mp ht).elim (fun h => (equalities t h).2) (eqs t)⟩
      rw [List.replicate_succ, List.flatten_cons, Nat.succ_mul, Nat.add_comm, List.replicate_add]
      apply (content.append perm).trans
      simpa only [List.append_assoc] using
        ((List.perm_append_comm (l₁ := extra) (l₂ := List.replicate (k * r) F)).append_right others)
          |>.append_left (List.replicate r F)

/-- Replace each of the `k` designated vertices by the same planar gadget.
The value remains nonzero and the number of copies is multiplied by `r`. -/
theorem Closed.substitute (closed : Closed G k) (localGadget : Realization F G r) :
    Closed F (k * r) := by
  obtain ⟨host, plane, ⟨other, contents, otherEq⟩, nonzero⟩ := closed
  obtain ⟨gadget, gadgetPlane, copies, scalar, scalar_ne, value⟩ := localGadget
  obtain ⟨out, outPlane, outNonzero, outContents⟩ :=
    substitute_vertices gadget gadgetPlane scalar scalar_ne value k other host plane nonzero contents
  obtain ⟨extra, extraContents, extraEq⟩ := repeat_contents copies k
  refine ⟨out, outPlane, ⟨extra ++ other, outContents.trans ?_, ?_⟩, outNonzero⟩
  · rw [← List.append_assoc]
    exact extraContents.append_right other
  · exact fun t ht => (List.mem_append.mp ht).elim (fun h => ⟨rfl, extraEq t h⟩) (otherEq t)

end Undec.SingleConstraint.RankOneClosure
