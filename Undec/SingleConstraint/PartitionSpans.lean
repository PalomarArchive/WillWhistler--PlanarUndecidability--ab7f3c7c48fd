module

public import Undec.SingleConstraint.EqualityBoundaryPartition
public import Undec.SingleConstraint.PartitionDrawings

/-! The operators of planar equality diagrams are the noncrossing partition span. -/

@[expose] public section

namespace Undec.SingleConstraint

open Undec.Core.Holant.Diagram Undec.Core.Holant.Diagram.OrderedGadget
open scoped Classical

/-- The indicator of assignments constant on each block of a boundary partition. -/
noncomputable def boundaryPartitionOperator (q : ℕ) {w : ℕ} {α : Type} [DecidableEq α]
    (blocks : Fin (w + w) → α) : RoutingMatrix q w :=
  fun row column => if ∀ i j, blocks i = blocks j →
    operatorAssignment w row column i = operatorAssignment w row column j then 1 else 0

/-- The linear combinations of the indicators of noncrossing boundary partitions.
Finite lists of indices can label the blocks of every partition of a finite set. -/
noncomputable def noncrossingPartitionSpan (q w : ℕ) : Submodule Qbar (RoutingMatrix q w) :=
  Submodule.span Qbar {M | ∃ (m : ℕ) (blocks : Fin (w + w) → List (Fin m)),
    NoncrossingLabels (List.ofFn blocks) ∧ boundaryPartitionOperator q blocks = M}

/-- An equality wiring has exactly the equality table at each vertex. -/
theorem EqualityWiring.all_equalities {q w : ℕ} {W : Wiring q w} (h : EqualityWiring q (w := w) W)
    (v : Fin W.shape.vertexCount) : W.signature v = (equality Qbar q (W.shape.arity v)).table := by
  let S : Signature Qbar q := ⟨W.shape.arity v, W.signature v⟩
  have mem : S ∈ SingleConstraint.vertexContents W := List.mem_ofFn.mpr ⟨v, rfl⟩
  let correct (T : Signature Qbar q) : Prop := T.table = (equality Qbar q T.arity).table
  exact (congrArg correct (h.vertexContents S mem)).mpr rfl

/-- A rectangular operator is a linear combination of planar equality wirings
exactly when it is a linear combination of noncrossing partition indicators. -/
theorem wiringSpan_eq_noncrossingPartitionSpan (q w : ℕ) :
    wiringSpan q w = noncrossingPartitionSpan q w := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro M ⟨W, hW, rfl⟩
    obtain ⟨m, blocks, scalar, plane, value⟩ := equalityDrawing_partition W hW.planar hW.all_equalities
    have formula : W.operatorMatrix = scalar • boundaryPartitionOperator q blocks := by
      ext row column
      simpa only [operatorMatrix_apply, Matrix.smul_apply, boundaryPartitionOperator, smul_eq_mul]
        using value (operatorAssignment w row column)
    rw [formula]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, blocks, plane, rfl⟩)
  · apply Submodule.span_le.mpr
    rintro M ⟨m, blocks, plane, rfl⟩
    change boundaryPartitionOperator q blocks ∈ wiringSpan q w
    unfold boundaryPartitionOperator
    exact noncrossing_partition_mem_wiringSpan (q := q) blocks plane

end Undec.SingleConstraint
