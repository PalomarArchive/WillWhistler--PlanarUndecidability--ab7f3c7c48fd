module

public import Undec.Core.Holant.Diagram.Glue
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Canonical iterated interface gluing

This module closes two equally ordered interface blocks one pair at a time.
An input boundary has the form

`OuterBoundary ⊕ (Fin interfaceArity ⊕ Fin interfaceArity)`.

At every recursive step the two last interface positions are glued and the
surviving positions are relabelled back to the same shape with arity one
smaller.  The result therefore has boundary `OuterBoundary`.

This structural module proves no evaluation, source, code, effectivity, size,
or complexity claim.  The construction is the canonical semantic fold used
by vertex substitution.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.HalfEdge

universe u

variable {R : Type u} {domainCardinality : ℕ}
variable {OuterBoundary : Type}
variable [Fintype OuterBoundary] [DecidableEq OuterBoundary]

/-- Boundary shape for an outer boundary and two equally ordered interface
blocks. -/
abbrev InterfaceBoundary (OuterBoundary : Type)
    (interfaceArity : ℕ) :=
  OuterBoundary ⊕ (Fin interfaceArity ⊕ Fin interfaceArity)

/-- A position in the left interface block. -/
def leftInterfaceBoundary {interfaceArity : ℕ}
    (port : Fin interfaceArity) :
    InterfaceBoundary OuterBoundary interfaceArity :=
  Sum.inr (Sum.inl port)

/-- A position in the right interface block. -/
def rightInterfaceBoundary {interfaceArity : ℕ}
    (port : Fin interfaceArity) :
    InterfaceBoundary OuterBoundary interfaceArity :=
  Sum.inr (Sum.inr port)

omit [Fintype OuterBoundary] [DecidableEq OuterBoundary] in
@[simp]
theorem leftInterfaceBoundary_ne_rightInterfaceBoundary
    {interfaceArity : ℕ}
    (leftPort rightPort : Fin interfaceArity) :
    (leftInterfaceBoundary
        (OuterBoundary := OuterBoundary) leftPort) ≠
      rightInterfaceBoundary
        (OuterBoundary := OuterBoundary) rightPort := by
  simp [leftInterfaceBoundary, rightInterfaceBoundary]

/-- Removing the final position of `Fin (n + 1)` leaves `Fin n`, in its
original order. -/
def removeLastEquiv (n : ℕ) :
    {port : Fin (n + 1) // port ≠ Fin.last n} ≃ Fin n where
  toFun port := ⟨port.val, Fin.val_lt_last port.prop⟩
  invFun port := ⟨port.castSucc, Fin.castSucc_ne_last port⟩
  left_inv port := by
    apply Subtype.ext
    exact Fin.ext rfl
  right_inv port := Fin.ext rfl

@[simp]
theorem removeLastEquiv_castSucc (n : ℕ) (port : Fin n) :
    removeLastEquiv n ⟨port.castSucc, Fin.castSucc_ne_last port⟩ =
      port :=
  Fin.ext rfl

/-- The empty pair of interface blocks carries no information. -/
def interfaceNilEquiv :
    InterfaceBoundary OuterBoundary 0 ≃ OuterBoundary where
  toFun
    | Sum.inl outer => outer
    | Sum.inr (Sum.inl port) => Fin.elim0 port
    | Sum.inr (Sum.inr port) => Fin.elim0 port
  invFun outer := Sum.inl outer
  left_inv boundary := by
    cases boundary with
    | inl outer => rfl
    | inr interface =>
        cases interface with
        | inl port => exact Fin.elim0 port
        | inr port => exact Fin.elim0 port
  right_inv _ := rfl

/-- Remove the last left and right interface positions from the surviving boundary. -/
def compressInterfaceBoundary (n : ℕ) :
    SurvivingBoundary
        (InterfaceBoundary OuterBoundary (n + 1))
        (leftInterfaceBoundary
          (OuterBoundary := OuterBoundary) (Fin.last n))
        (rightInterfaceBoundary
          (OuterBoundary := OuterBoundary) (Fin.last n)) →
      InterfaceBoundary OuterBoundary n
  | ⟨Sum.inl outer, _⟩ => Sum.inl outer
  | ⟨Sum.inr (Sum.inl port), hsurvives⟩ =>
      Sum.inr
        (Sum.inl
          (removeLastEquiv n
            ⟨port, fun hport =>
              hsurvives.1 (by
                subst port
                rfl)⟩))
  | ⟨Sum.inr (Sum.inr port), hsurvives⟩ =>
      Sum.inr
        (Sum.inr
          (removeLastEquiv n
            ⟨port, fun hport =>
              hsurvives.2 (by
                subst port
                rfl)⟩))

/-- Include the remaining interface positions in the surviving boundary. -/
def expandInterfaceBoundary (n : ℕ) :
    InterfaceBoundary OuterBoundary n →
      SurvivingBoundary
        (InterfaceBoundary OuterBoundary (n + 1))
        (leftInterfaceBoundary
          (OuterBoundary := OuterBoundary) (Fin.last n))
        (rightInterfaceBoundary
          (OuterBoundary := OuterBoundary) (Fin.last n))
  | Sum.inl outer =>
      ⟨Sum.inl outer, by
        constructor <;>
          simp [leftInterfaceBoundary, rightInterfaceBoundary]⟩
  | Sum.inr (Sum.inl port) =>
      ⟨leftInterfaceBoundary
          (OuterBoundary := OuterBoundary) port.castSucc,
        by
          constructor
          · intro heq
            exact Fin.castSucc_ne_last port
              (Sum.inl.inj (Sum.inr.inj heq))
          · exact
              leftInterfaceBoundary_ne_rightInterfaceBoundary
                port.castSucc (Fin.last n)⟩
  | Sum.inr (Sum.inr port) =>
      ⟨rightInterfaceBoundary
          (OuterBoundary := OuterBoundary) port.castSucc,
        by
          constructor
          · intro heq
            exact
              leftInterfaceBoundary_ne_rightInterfaceBoundary
                (Fin.last n) port.castSucc heq.symm
          · intro heq
            exact Fin.castSucc_ne_last port
              (Sum.inr.inj (Sum.inr.inj heq))⟩

/-- Relabelling after gluing the last left/right interface pair.  It keeps
the outer boundary fixed and preserves the order of both remaining blocks. -/
def interfaceStepEquiv (n : ℕ) :
    SurvivingBoundary
        (InterfaceBoundary OuterBoundary (n + 1))
        (leftInterfaceBoundary
          (OuterBoundary := OuterBoundary) (Fin.last n))
        (rightInterfaceBoundary
          (OuterBoundary := OuterBoundary) (Fin.last n)) ≃
      InterfaceBoundary OuterBoundary n where
  toFun := compressInterfaceBoundary n
  invFun := expandInterfaceBoundary n
  left_inv boundary := by
    rcases boundary with ⟨boundary, hsurvives⟩
    cases boundary with
    | inl outer => rfl
    | inr interface =>
        cases interface with
        | inl port =>
            apply Subtype.ext
            change
              leftInterfaceBoundary
                  (OuterBoundary := OuterBoundary)
                  ((removeLastEquiv n).symm
                    (removeLastEquiv n
                      ⟨port, _⟩)).val =
                leftInterfaceBoundary
                  (OuterBoundary := OuterBoundary) port
            rw [(removeLastEquiv n).symm_apply_apply]
        | inr port =>
            apply Subtype.ext
            change
              rightInterfaceBoundary
                  (OuterBoundary := OuterBoundary)
                  ((removeLastEquiv n).symm
                    (removeLastEquiv n
                      ⟨port, _⟩)).val =
                rightInterfaceBoundary
                  (OuterBoundary := OuterBoundary) port
            rw [(removeLastEquiv n).symm_apply_apply]
  right_inv boundary := by
    cases boundary with
    | inl outer => rfl
    | inr interface =>
        cases interface with
        | inl port =>
            change
              Sum.inr
                  (Sum.inl
                    (removeLastEquiv n
                      ((removeLastEquiv n).symm port))) =
                Sum.inr (Sum.inl port)
            rw [(removeLastEquiv n).apply_symm_apply]
        | inr port =>
            change
              Sum.inr
                  (Sum.inr
                    (removeLastEquiv n
                      ((removeLastEquiv n).symm port))) =
                Sum.inr (Sum.inr port)
            rw [(removeLastEquiv n).apply_symm_apply]

omit [Fintype OuterBoundary] [DecidableEq OuterBoundary] in
@[simp]
theorem interfaceStepEquiv_outer (n : ℕ)
    (outer : OuterBoundary) :
    interfaceStepEquiv (OuterBoundary := OuterBoundary) n
        (expandInterfaceBoundary n (Sum.inl outer)) =
      Sum.inl outer :=
  by
    change
      interfaceStepEquiv (OuterBoundary := OuterBoundary) n
          ((interfaceStepEquiv
            (OuterBoundary := OuterBoundary) n).symm (Sum.inl outer)) =
        Sum.inl outer
    exact
      (interfaceStepEquiv
        (OuterBoundary := OuterBoundary) n).apply_symm_apply _

omit [Fintype OuterBoundary] [DecidableEq OuterBoundary] in
@[simp]
theorem interfaceStepEquiv_left (n : ℕ) (port : Fin n) :
    interfaceStepEquiv (OuterBoundary := OuterBoundary) n
        (expandInterfaceBoundary n
          (Sum.inr (Sum.inl port))) =
      Sum.inr (Sum.inl port) :=
  by
    change
      interfaceStepEquiv (OuterBoundary := OuterBoundary) n
          ((interfaceStepEquiv
            (OuterBoundary := OuterBoundary) n).symm
              (Sum.inr (Sum.inl port))) =
        Sum.inr (Sum.inl port)
    exact
      (interfaceStepEquiv
        (OuterBoundary := OuterBoundary) n).apply_symm_apply _

omit [Fintype OuterBoundary] [DecidableEq OuterBoundary] in
@[simp]
theorem interfaceStepEquiv_right (n : ℕ) (port : Fin n) :
    interfaceStepEquiv (OuterBoundary := OuterBoundary) n
        (expandInterfaceBoundary n
          (Sum.inr (Sum.inr port))) =
      Sum.inr (Sum.inr port) :=
  by
    change
      interfaceStepEquiv (OuterBoundary := OuterBoundary) n
          ((interfaceStepEquiv
            (OuterBoundary := OuterBoundary) n).symm
              (Sum.inr (Sum.inr port))) =
        Sum.inr (Sum.inr port)
    exact
      (interfaceStepEquiv
        (OuterBoundary := OuterBoundary) n).apply_symm_apply _

omit [Fintype OuterBoundary] [DecidableEq OuterBoundary] in
@[simp]
theorem interfaceStepEquiv_outer_survivor
    (n : ℕ) (outer : OuterBoundary)
    (hsurvives :
      (Sum.inl outer :
        InterfaceBoundary OuterBoundary (n + 1)) ≠
          leftInterfaceBoundary
            (OuterBoundary := OuterBoundary) (Fin.last n) ∧
      (Sum.inl outer :
        InterfaceBoundary OuterBoundary (n + 1)) ≠
          rightInterfaceBoundary
            (OuterBoundary := OuterBoundary) (Fin.last n)) :
    interfaceStepEquiv (OuterBoundary := OuterBoundary) n
        ⟨Sum.inl outer, hsurvives⟩ =
      Sum.inl outer :=
  rfl

omit [Fintype OuterBoundary] [DecidableEq OuterBoundary] in
@[simp]
theorem interfaceStepEquiv_left_castSucc
    (n : ℕ) (port : Fin n)
    (hsurvives :
      leftInterfaceBoundary
          (OuterBoundary := OuterBoundary) port.castSucc ≠
        leftInterfaceBoundary
          (OuterBoundary := OuterBoundary) (Fin.last n) ∧
      leftInterfaceBoundary
          (OuterBoundary := OuterBoundary) port.castSucc ≠
        rightInterfaceBoundary
          (OuterBoundary := OuterBoundary) (Fin.last n)) :
    interfaceStepEquiv (OuterBoundary := OuterBoundary) n
        ⟨leftInterfaceBoundary
            (OuterBoundary := OuterBoundary) port.castSucc,
          hsurvives⟩ =
      Sum.inr (Sum.inl port) := by
  change
    Sum.inr
        (Sum.inl
          (removeLastEquiv n
            ⟨port.castSucc, _⟩)) =
      Sum.inr (Sum.inl port)
  rw [removeLastEquiv_castSucc]

omit [Fintype OuterBoundary] [DecidableEq OuterBoundary] in
@[simp]
theorem interfaceStepEquiv_right_castSucc
    (n : ℕ) (port : Fin n)
    (hsurvives :
      rightInterfaceBoundary
          (OuterBoundary := OuterBoundary) port.castSucc ≠
        leftInterfaceBoundary
          (OuterBoundary := OuterBoundary) (Fin.last n) ∧
      rightInterfaceBoundary
          (OuterBoundary := OuterBoundary) port.castSucc ≠
        rightInterfaceBoundary
          (OuterBoundary := OuterBoundary) (Fin.last n)) :
    interfaceStepEquiv (OuterBoundary := OuterBoundary) n
        ⟨rightInterfaceBoundary
            (OuterBoundary := OuterBoundary) port.castSucc,
          hsurvives⟩ =
      Sum.inr (Sum.inr port) := by
  change
    Sum.inr
        (Sum.inr
          (removeLastEquiv n
            ⟨port.castSucc, _⟩)) =
      Sum.inr (Sum.inr port)
  rw [removeLastEquiv_castSucc]

/-- Close two equally ordered interface blocks by recursively gluing their
last positions. -/
noncomputable def glueInterface :
    (interfaceArity : ℕ) →
      HalfEdge R domainCardinality
        (InterfaceBoundary OuterBoundary interfaceArity) →
      HalfEdge R domainCardinality OuterBoundary
  | 0, diagram =>
      diagram.relabel
        (interfaceNilEquiv (OuterBoundary := OuterBoundary))
  | n + 1, diagram =>
      glueInterface n
        ((diagram.gluePair
            (leftInterfaceBoundary
              (OuterBoundary := OuterBoundary) (Fin.last n))
            (rightInterfaceBoundary
              (OuterBoundary := OuterBoundary) (Fin.last n))
            (leftInterfaceBoundary_ne_rightInterfaceBoundary
              (OuterBoundary := OuterBoundary)
              (Fin.last n) (Fin.last n))).relabel
          (interfaceStepEquiv
            (OuterBoundary := OuterBoundary) n))

theorem glueInterface_zero
    (diagram :
      HalfEdge R domainCardinality
        (InterfaceBoundary OuterBoundary 0)) :
    glueInterface 0 diagram =
      diagram.relabel
        (interfaceNilEquiv (OuterBoundary := OuterBoundary)) :=
  rfl

theorem glueInterface_succ (n : ℕ)
    (diagram :
      HalfEdge R domainCardinality
        (InterfaceBoundary OuterBoundary (n + 1))) :
    glueInterface (n + 1) diagram =
      glueInterface n
        ((diagram.gluePair
            (leftInterfaceBoundary
              (OuterBoundary := OuterBoundary) (Fin.last n))
            (rightInterfaceBoundary
              (OuterBoundary := OuterBoundary) (Fin.last n))
            (leftInterfaceBoundary_ne_rightInterfaceBoundary
              (OuterBoundary := OuterBoundary)
              (Fin.last n) (Fin.last n))).relabel
          (interfaceStepEquiv
            (OuterBoundary := OuterBoundary) n)) :=
  rfl

end Undec.Core.Holant.Diagram.HalfEdge
