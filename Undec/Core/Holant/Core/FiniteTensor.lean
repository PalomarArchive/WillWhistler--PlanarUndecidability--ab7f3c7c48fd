module

public import Mathlib.Data.Fin.Basic

/-!
# Finite-domain tensors

Canonical finite domains, assignments, and tensors for CSP and Holant.
The domain cardinality and tensor arity are explicit natural-number indices.
All arguments of a tensor range over the same finite domain.
-/

@[expose] public section

namespace Undec.Core.Holant

universe u v

/-- The canonical finite domain of the given cardinality. -/
abbrev Domain (cardinality : ℕ) := Fin cardinality

/-- An assignment of values from a canonical finite domain to `arity`
ordered positions. -/
abbrev Assignment (domainCardinality arity : ℕ) :=
  Fin arity → Domain domainCardinality

/-- A finite-domain tensor of fixed domain cardinality and arity. -/
abbrev Tensor (R : Type u) (domainCardinality arity : ℕ) :=
  Assignment domainCardinality arity → R

/-- A signature is a finite-domain tensor viewed as a constraint function. -/
abbrev Signature (R : Type u) (domainCardinality arity : ℕ) :=
  Tensor R domainCardinality arity

namespace Tensor

variable {R : Type u} {S : Type v} {domainCardinality arity : ℕ}

/-- Tensors are equal when they agree on every assignment. -/
@[ext]
theorem ext {f g : Tensor R domainCardinality arity}
    (h : ∀ assignment, f assignment = g assignment) :
    f = g :=
  funext h

/-- The constant tensor. -/
def const (value : R) : Tensor R domainCardinality arity :=
  fun _ => value

/-- Apply a function pointwise to the values of a tensor. -/
def map (f : R → S) (tensor : Tensor R domainCardinality arity) :
    Tensor S domainCardinality arity :=
  fun assignment => f (tensor assignment)

/-- Transport a tensor to an equal arity.

The equality is oriented from the target arity to the source arity, matching
dependent tables whose lookup theorem identifies a computed target index
with an original source index. -/
def castArity {sourceArity targetArity : ℕ}
    (harity : targetArity = sourceArity)
    (tensor : Tensor R domainCardinality sourceArity) :
    Tensor R domainCardinality targetArity :=
  fun assignment =>
    tensor
      (fun port =>
        assignment (Fin.cast harity.symm port))

/-- Transporting an assignment along the same arity equality used to cast a
tensor leaves evaluation unchanged. -/
@[simp]
theorem castArity_apply_cast
    {sourceArity targetArity : ℕ}
    (harity : targetArity = sourceArity)
    (tensor : Tensor R domainCardinality sourceArity)
    (assignment : Assignment domainCardinality sourceArity) :
    castArity harity tensor
        (fun port =>
          assignment (Fin.cast harity port)) =
      tensor assignment := by
  unfold castArity
  congr 1

@[simp]
theorem const_apply (value : R)
    (assignment : Assignment domainCardinality arity) :
    const value assignment = value :=
  rfl

@[simp]
theorem map_apply (f : R → S)
    (tensor : Tensor R domainCardinality arity)
    (assignment : Assignment domainCardinality arity) :
    map f tensor assignment = f (tensor assignment) :=
  rfl

end Tensor

end Undec.Core.Holant
