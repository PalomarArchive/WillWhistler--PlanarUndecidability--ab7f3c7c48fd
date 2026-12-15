module

public import Undec.Network.Presentations
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! Exact coefficient fields containing a palette and a fixed finite vocabulary. -/

@[expose] public section

namespace Undec.Presentation

variable {q : ℕ}

private def entries (tensors : List (Signature Qbar q)) : Set Qbar :=
  Set.range fun x : Σ i : Fin tensors.length, Fin (tensors.get i).arity → Fin q =>
    (tensors.get x.1).table x.2

/-- A finite palette and finitely many additional constants have a common exact presentation. -/
theorem exists_with_constants {ι : Type} [Finite ι] (p : Palette Qbar q) (constant : ι → Qbar) :
    ∃ P : Presentation q, P.denotation = p ∧ ∃ values : ι → P.K, ∀ i, P.intoQbar (values i) = constant i := by
  classical
  let coefficients := entries p.left ∪ entries p.right ∪ Set.range constant
  have finite : coefficients.Finite :=
    ((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _)
  let : Fintype coefficients := finite.fintype
  let F := IntermediateField.adjoin ℚ coefficients
  let : FiniteDimensional ℚ F :=
    IntermediateField.finiteDimensional_adjoin fun x _ =>
      (Algebra.IsAlgebraic.isIntegral (K := ℚ) (A := Qbar)).isIntegral x
  let liftList (tensors : List (Signature Qbar q)) (incl : entries tensors ⊆ coefficients) : List (Signature F q) :=
    List.ofFn fun i => ⟨(tensors.get i).arity, fun x => ⟨(tensors.get i).table x,
      IntermediateField.subset_adjoin ℚ _ (incl ⟨⟨i, x⟩, rfl⟩)⟩⟩
  have liftMap (tensors : List (Signature Qbar q)) (incl : entries tensors ⊆ coefficients) :
      (liftList tensors incl).map (Signature.map F.val.toRingHom) = tensors := by
    dsimp only [liftList]
    rw [List.map_ofFn]
    exact List.ofFn_get tensors
  let left := liftList p.left fun _ x => Or.inl (Or.inl x)
  let right := liftList p.right fun _ x => Or.inl (Or.inr x)
  let P := Presentation.ofFiniteDimensional F.val (⟨left, right, p.equalities⟩ : Palette F q)
  refine ⟨P, ?_, (fun x => ⟨constant x, IntermediateField.subset_adjoin ℚ _ (Or.inr ⟨x, rfl⟩)⟩), fun _ => rfl⟩
  change (⟨left.map (Signature.map F.val.toRingHom), right.map (Signature.map F.val.toRingHom),
    p.equalities⟩ : Palette Qbar q) = p
  have hleft : left.map (Signature.map F.val.toRingHom) = p.left := liftMap p.left fun _ x => Or.inl (Or.inl x)
  have hright : right.map (Signature.map F.val.toRingHom) = p.right := liftMap p.right fun _ x => Or.inl (Or.inr x)
  rw [hleft, hright]

end Undec.Presentation
