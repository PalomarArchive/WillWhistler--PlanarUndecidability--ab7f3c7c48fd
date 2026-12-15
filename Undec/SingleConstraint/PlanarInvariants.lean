module

public import Undec.SingleConstraint.InvariantDrawings
public import Undec.SingleConstraint.ParametricClosedDrawing
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! Uniform planar network expressions for homogeneous colour invariants. -/

@[expose] public section

namespace Undec.SingleConstraint

open scoped Classical BigOperators

/-- A fixed plane network with the specified number and arity of
constraint vertices, valid for every choice of their common table. -/
def UniformNetwork (q n k : ℕ) (c : Code) : Prop :=
  c.left.length = k ∧ ∀ F : TensorEntries q n, c.IsNetwork (cspPalette ⟨n, F⟩)

/-- The linear span of values of fixed planar networks, as functions of
the entire constraint table. -/
noncomputable def uniformNetworkSpan (q n k : ℕ) : Submodule Qbar (TensorEntries q n → Qbar) :=
  Submodule.span Qbar (Set.range fun c : {c : Code // UniformNetwork q n k c} =>
    fun F => holant (cspPalette ⟨n, F⟩) c.val)

/-- A fixed planar drawing gives a fixed planar network value up to a scalar. -/
theorem copyDrawingSpan_le_uniformNetworkSpan (q n k : ℕ) :
    Submodule.span Qbar (copyDrawingValues q n k) ≤ uniformNetworkSpan q n k := by
  apply Submodule.span_le.mpr
  rintro f ⟨sink, wiring, plane, equalities, allowed, rfl⟩
  let G (F : TensorEntries q n) := closeWith (copyStrip F) sink wiring
  let extra := vertexContents wiring ++ vertexContents sink
  have Gplane : (G 0).IsComponentwiseOuterPlane :=
    closeWith_planar (corollaStrip_planar _) plane allowed.planar
  have contents (F : TensorEntries q n) : vertexContents (G F) = List.replicate k ⟨n, F⟩ ++ extra := by
    simp only [G, closeWith_contents, copyStrip, corollaStrip_contents, List.ofFn_const, extra]
  have extras (t : Signature Qbar q) (ht : t ∈ extra) : t = equality Qbar q t.arity :=
    (List.mem_append.mp ht).elim (allowed.vertexContents t) (equalities t)
  obtain ⟨c, closed, isPlane, count, scalar, values⟩ :=
    exists_uniform_code_of_closedDrawing G (fun F => closeCopy_shape F 0 sink wiring)
      Gplane extra contents extras
  let code : {c : Code // UniformNetwork q n k c} :=
    ⟨c, count, fun F => ⟨closed, (values F).1, isPlane⟩⟩
  let eval (F : TensorEntries q n) := holant (cspPalette ⟨n, F⟩) code.val
  have fam : (fun F => (G F).evaluate Fin.elim0) = scalar • eval :=
    funext fun F => (values F).2
  change (fun F => (G F).evaluate Fin.elim0) ∈ uniformNetworkSpan q n k
  rw [fam]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨code, rfl⟩)

theorem homogeneousInvariant_mem_uniformNetworkSpan {q n k : ℕ} (hq : q ≤ 3)
    (P : MvPolynomial (Fin n → Fin q) Qbar) (homogeneous : P.IsHomogeneous k)
    (invariant : ∀ (g : Equiv.Perm (Fin q)) (F : TensorEntries q n),
      MvPolynomial.eval (fun a => F (g ∘ a)) P = MvPolynomial.eval F P) :
    (fun F => MvPolynomial.eval F P) ∈ uniformNetworkSpan q n k :=
  copyDrawingSpan_le_uniformNetworkSpan q n k (copyContractionSpan_le_copyDrawingSpan hq
    (homogeneousInvariant_mem_copyContractionSpan P homogeneous invariant))

/-- Extract the finite coefficients and fixed networks from a uniform span membership. -/
theorem eq_sum_of_mem_uniformNetworkSpan {q n k : ℕ} {f : TensorEntries q n → Qbar}
    (member : f ∈ uniformNetworkSpan q n k) :
    ∃ (s : ℕ) (codes : Fin s → Code) (coefficients : Fin s → Qbar),
      (∀ i, UniformNetwork q n k (codes i)) ∧
      ∀ F : TensorEntries q n, f F = ∑ i, coefficients i * holant (cspPalette ⟨n, F⟩) (codes i) := by
  let I := {c : Code // UniformNetwork q n k c}
  let eval (c : I) (F : TensorEntries q n) := holant (cspPalette ⟨n, F⟩) c.val
  have mem : f ∈ Submodule.span Qbar (Set.range eval) := member
  obtain ⟨α, expression⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp mem
  let e : Fin α.support.card ≃ α.support :=
    (finCongr (Fintype.card_coe α.support).symm).trans (Fintype.equivFin α.support).symm
  refine ⟨α.support.card, fun i => (e i).val.val, fun i => α (e i).val, fun i => (e i).val.property, fun F => ?_⟩
  symm
  calc
    _ = ∑ i : α.support, α i.val * eval i.val F :=
      Equiv.sum_comp e (fun i : α.support => α i.val * eval i.val F)
    _ = ∑ i ∈ α.support, α i * eval i F := by
      simpa only [Finset.attach_eq_univ] using Finset.sum_attach α.support (fun i => α i * eval i F)
    _ = _ := by
      have point := congrFun expression F
      simpa only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using point

/-- On at most three values every homogeneous colour invariant of degree
`k` is a fixed linear combination of closed plane networks with `k`
constraint vertices. The same codes and coefficients work for all tables. -/
theorem homogeneousInvariant_eq_sum_planar_networks {q n k : ℕ} (hq : q ≤ 3)
    (P : MvPolynomial (Fin n → Fin q) Qbar) (homogeneous : P.IsHomogeneous k)
    (invariant : ∀ (g : Equiv.Perm (Fin q)) (F : TensorEntries q n),
      MvPolynomial.eval (fun a => F (g ∘ a)) P = MvPolynomial.eval F P) :
    ∃ (s : ℕ) (codes : Fin s → Code) (coefficients : Fin s → Qbar),
      (∀ i, UniformNetwork q n k (codes i)) ∧
      ∀ F : TensorEntries q n, MvPolynomial.eval F P =
        ∑ i, coefficients i * holant (cspPalette ⟨n, F⟩) (codes i) :=
  eq_sum_of_mem_uniformNetworkSpan (homogeneousInvariant_mem_uniformNetworkSpan hq P homogeneous invariant)

end Undec.SingleConstraint
