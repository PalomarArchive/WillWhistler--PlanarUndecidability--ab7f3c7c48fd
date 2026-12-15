module

public import Undec.SingleConstraint.InvariantContractions
public import Undec.SingleConstraint.PlanarClosure

/-! Uncrossing at the level of functions of the entire constraint table. -/

@[expose] public section

namespace Undec.SingleConstraint

open Undec.Core.Holant.Diagram
open Undec.Core.Holant.Diagram.OrderedGadget
open scoped BigOperators

abbrev copyWidth (n k : ℕ) := ∑ _ : Fin k, n

def copyStrip {q n k : ℕ} (F : TensorEntries q n) : OrderedGadget Qbar q (copyWidth n k) :=
  corollaStrip (fun _ : Fin k => ⟨n, F⟩)

private theorem copyStrip_shape {q n : ℕ} (k : ℕ) (F F' : TensorEntries q n) :
    (copyStrip (k := k) F).shape = (copyStrip (k := k) F').shape := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [copyStrip, corollaStrip, castPortCount_shape]
      change (copyStrip (k := k) F).shape.disjointUnion (ShapeCode.corolla n) =
        (copyStrip (k := k) F').shape.disjointUnion (ShapeCode.corolla n)
      exact congrArg (·.disjointUnion (ShapeCode.corolla n)) ih

/-- Changing the entries of the repeated constraint does not change the
closed drawing's underlying ordered shape. -/
theorem closeCopy_shape {q n k : ℕ} (F F' : TensorEntries q n)
    (sink : OrderedGadget Qbar q (copyWidth n k)) (wiring : Wiring q (copyWidth n k)) :
    (closeWith (copyStrip F) sink wiring).shape = (closeWith (copyStrip F') sink wiring).shape :=
  closeWith_shape (copyStrip_shape k F F') sink wiring

/-- The source-independent drawings used to close repeated copies of a table. -/
def copyDrawingValues (q n k : ℕ) : Set (TensorEntries q n → Qbar) :=
  {f | ∃ (sink : OrderedGadget Qbar q (copyWidth n k)) (wiring : Wiring q (copyWidth n k)),
    sink.IsComponentwiseOuterPlane ∧ (∀ S ∈ vertexContents sink, S = equality Qbar q S.arity) ∧
    EqualityWiring q (w := copyWidth n k) wiring ∧
    f = fun F => (closeWith (copyStrip F) sink wiring).evaluate Fin.elim0}

private noncomputable def pairingAllTables {q n k : ℕ} (sink : OrderedGadget Qbar q (copyWidth n k)) :
    RoutingMatrix q (copyWidth n k) →ₗ[Qbar] (TensorEntries q n → Qbar) where
  toFun M F := pairingMap (copyStrip F) sink M
  map_add' M N := funext fun F => (pairingMap (copyStrip F) sink).map_add M N
  map_smul' c M := funext fun F => (pairingMap (copyStrip F) sink).map_smul c M

/-- Applying one planar-operator linear combination yields a linear
combination of closed drawing values for every constraint table. -/
theorem pairingAllTables_mem_drawingSpan {q n k : ℕ}
    (sink : OrderedGadget Qbar q (copyWidth n k)) (plane : sink.IsComponentwiseOuterPlane)
    (equalities : ∀ S ∈ vertexContents sink, S = equality Qbar q S.arity)
    {M : RoutingMatrix q (copyWidth n k)} (operator : M ∈ wiringSpan q (copyWidth n k)) :
    (fun F => pairingMap (copyStrip F) sink M) ∈ Submodule.span Qbar (copyDrawingValues q n k) := by
  have h : wiringSpan q (copyWidth n k) ≤
      (Submodule.span Qbar (copyDrawingValues q n k)).comap (pairingAllTables sink) := by
    apply Submodule.span_le.mpr
    rintro M ⟨wiring, allowed, rfl⟩
    change (fun F => pairingMap (copyStrip F) sink wiring.operatorMatrix) ∈
      Submodule.span Qbar (copyDrawingValues q n k)
    exact Submodule.subset_span ⟨sink, wiring, plane, equalities, allowed,
      funext fun F => (closeWith_value (copyStrip F) sink wiring).symm⟩
  exact h operator

/-- On at most three values all equality contractions of repeated copies
are in the span of fixed closed planar drawings. -/
theorem copyContractionSpan_le_copyDrawingSpan {q n k : ℕ} (hq : q ≤ 3) :
    copyContractionSpan q n k ≤ Submodule.span Qbar (copyDrawingValues q n k) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨equalities, rfl⟩
  obtain ⟨sink, p, plane, sinkEq, reads⟩ :=
    equalityContraction_routed_uniform (q := q) (fun _ : Fin k => n) equalities
  have eq : (fun F => pairingMap (copyStrip F) sink (route q p)) =
      fun F => equalityContraction (copyWeight (k := k) F) equalities := by
    funext F
    rw [route_pairingMap]
    exact reads (fun _ => F)
  change (fun F => equalityContraction (copyWeight (k := k) F) equalities) ∈ _
  rw [← eq]
  exact pairingAllTables_mem_drawingSpan sink plane sinkEq (route_mem_wiringSpan hq p)

end Undec.SingleConstraint
