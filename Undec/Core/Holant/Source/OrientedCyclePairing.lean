module

public import Undec.Core.Holant.Source.PermutationSigmaOrbit

/-!
# The orientation-compatible pairing of two cyclic interfaces

This module isolates the finite cyclic-order identity behind
reversed-boundary substitution.  On two copies of `Fin n`:

* `separateInterfaceRotation` is cyclic predecessor on each copy;
* `orientedCutSwap` pairs the first copy with a one-step shifted reflection
  of the second;
* `orientedPairRotation` pairs position `i` on the first copy with reflected
  position `i.rev` on the second.

The principal identity is

```text
orientedCutSwap * separateInterfaceRotation
  = orientedPairRotation.
```

Thus the orientation-compatible operation replaces two displayed cyclic
vertices by `n` displayed two-dart vertices.  A later module will expose
`orientedCutSwap` as one cross-component merge followed by rotation-cycle
splits and feed that trace to the neutral Euler-surgery theorem.

There is no map, pairing involution, diagram, substitution, genus,
planarity, or colouring declaration here.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.Permutation

/-- Exchange two summands through an equivalence.  The result is an
involution consisting exactly of the cross-summand pairs
`inl point ↔ inr (equivalence point)`. -/
def crossEquiv {α β : Type*}
    (equivalence : α ≃ β) :
    Equiv.Perm (α ⊕ β) where
  toFun
    | .inl point =>
        .inr (equivalence point)
    | .inr point =>
        .inl (equivalence.symm point)
  invFun
    | .inl point =>
        .inr (equivalence point)
    | .inr point =>
        .inl (equivalence.symm point)
  left_inv := by
    intro point
    cases point <;> simp
  right_inv := by
    intro point
    cases point <;> simp

@[simp]
theorem crossEquiv_inl
    {α β : Type*}
    (equivalence : α ≃ β)
    (point : α) :
    crossEquiv equivalence (.inl point) =
      .inr (equivalence point) :=
  rfl

@[simp]
theorem crossEquiv_inr
    {α β : Type*}
    (equivalence : α ≃ β)
    (point : β) :
    crossEquiv equivalence (.inr point) =
      .inl (equivalence.symm point) :=
  rfl

@[simp]
theorem crossEquiv_symm
    {α β : Type*}
    (equivalence : α ≃ β) :
    (crossEquiv equivalence).symm =
      crossEquiv equivalence :=
  rfl

/-- Reflection conjugates cyclic successor to cyclic predecessor. -/
theorem revPerm_mul_finRotate_mul_revPerm
    (n : ℕ) :
    Fin.revPerm * finRotate n * Fin.revPerm =
      (finRotate n).symm := by
  apply Equiv.ext
  intro point
  cases n with
  | zero =>
      exact Fin.elim0 point
  | succ n =>
      simp only [Equiv.Perm.mul_apply,
        Fin.revPerm_apply]
      apply Fin.ext
      rw [Fin.val_rev, coe_finRotate]
      by_cases hreverseLast :
          point.rev = Fin.last n
      · rw [ite_eq_left hreverseLast]
        have hpointZero :
            point = 0 := by
          apply Fin.rev_injective
          simpa using hreverseLast
        subst point
        simp
      · rw [ite_eq_right hreverseLast]
        have hreverseLess :
            point.rev.val < n :=
          Fin.val_lt_last hreverseLast
        rw [coe_finRotate_symm_of_ne_zero]
        · rw [Fin.val_rev]
          omega
        · intro hpointZero
          subst point
          simp at hreverseLast

/-- Equivalently, predecessor-reflection-predecessor is reflection. -/
theorem finRotateSymm_mul_revPerm_mul_finRotateSymm
    (n : ℕ) :
    (finRotate n).symm * Fin.revPerm *
        (finRotate n).symm =
      Fin.revPerm := by
  have hreverseSelf :
      (Fin.revPerm : Equiv.Perm (Fin n)) *
          Fin.revPerm =
        1 := by
    apply Equiv.ext
    intro point
    simp [Equiv.Perm.mul_apply]
  have hrotateInverse :
      (finRotate n).symm * finRotate n =
        1 := by
    apply Equiv.ext
    intro point
    exact (finRotate n).symm_apply_apply point
  calc
    _ =
        (Fin.revPerm * finRotate n *
            Fin.revPerm) *
          Fin.revPerm *
          (Fin.revPerm * finRotate n *
            Fin.revPerm) := by
      rw [revPerm_mul_finRotate_mul_revPerm]
    _ =
        Fin.revPerm * finRotate n *
          (Fin.revPerm * Fin.revPerm *
            Fin.revPerm) *
          finRotate n * Fin.revPerm := by
      group
    _ = Fin.revPerm := by
      rw [hreverseSelf]
      simp only [one_mul]
      rw [revPerm_mul_finRotate_mul_revPerm,
        hrotateInverse, one_mul]

/-- Shifted reflection sends the cyclic predecessor of a position to the
unshifted reflection of that position. -/
theorem finRotate_trans_revPerm_apply_finRotate_symm
    (n : ℕ) (position : Fin n) :
    ((finRotate n).trans Fin.revPerm)
        ((finRotate n).symm position) =
      position.rev := by
  change
    Fin.revPerm
        (finRotate n
          ((finRotate n).symm position)) =
      Fin.revPerm position
  rw [(finRotate n).apply_symm_apply]

/-- Cyclic predecessor after reflection is shifted reflection before
predecessor.  This pointwise form is the second step in the explicit
orientation-compatible surgery trace. -/
theorem finRotate_symm_apply_rev
    (n : ℕ) (position : Fin n) :
    (finRotate n).symm position.rev =
      (finRotate n position).rev := by
  have happly :=
    congrArg
      (fun permutation :
          Equiv.Perm (Fin n) =>
        permutation position.rev)
      (revPerm_mul_finRotate_mul_revPerm
        n)
  simpa [Equiv.Perm.mul_apply] using
    happly.symm

/-- Cyclic predecessor on two separate copies of the same interface. -/
def separateInterfaceRotation
    (n : ℕ) :
    Equiv.Perm (Fin n ⊕ Fin n) :=
  Equiv.sumCongr
    (finRotate n).symm
    (finRotate n).symm

/-- The final two-dart rotation pairs the first position `i` with reflected
second position `i.rev`. -/
def orientedPairRotation
    (n : ℕ) :
    Equiv.Perm (Fin n ⊕ Fin n) :=
  crossEquiv Fin.revPerm

/-- The cross-summand involution whose left multiplication converts the
two separate cyclic interfaces into the orientation-compatible two-dart
rotation. -/
def orientedCutSwap
    (n : ℕ) :
    Equiv.Perm (Fin n ⊕ Fin n) :=
  crossEquiv
    ((finRotate n).trans Fin.revPerm)

@[simp]
theorem orientedPairRotation_inl
    (n : ℕ) (position : Fin n) :
    orientedPairRotation n (.inl position) =
      .inr position.rev :=
  rfl

@[simp]
theorem orientedPairRotation_inr
    (n : ℕ) (position : Fin n) :
    orientedPairRotation n (.inr position) =
      .inl position.rev :=
  rfl

@[simp]
theorem orientedCutSwap_inl
    (n : ℕ) (position : Fin n) :
    orientedCutSwap n (.inl position) =
      .inr ((finRotate n position).rev) :=
  rfl

/-- **Oriented cycle-pairing identity.**  A reflected one-step cross cut
turns the two separate predecessor cycles into the reflected family of
two-dart cycles. -/
theorem orientedCutSwap_mul_separateInterfaceRotation
    (n : ℕ) :
    orientedCutSwap n *
        separateInterfaceRotation n =
      orientedPairRotation n := by
  apply Equiv.ext
  intro point
  cases point with
  | inl position =>
      apply congrArg Sum.inr
      change
        Fin.revPerm
            (finRotate n
              ((finRotate n).symm position)) =
          Fin.revPerm position
      rw [(finRotate n).apply_symm_apply]
  | inr position =>
      apply congrArg Sum.inl
      change
        ((finRotate n).trans Fin.revPerm).symm
            ((finRotate n).symm position) =
          position.rev
      have happly :=
        congrArg
          (fun permutation :
              Equiv.Perm (Fin n) =>
            permutation position)
          (finRotateSymm_mul_revPerm_mul_finRotateSymm
            n)
      simpa [Equiv.Perm.mul_apply] using happly

end Undec.Core.Holant.Source.Permutation
