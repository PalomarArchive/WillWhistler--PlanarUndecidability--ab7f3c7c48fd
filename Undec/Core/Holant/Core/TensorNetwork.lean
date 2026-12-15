module

public import Undec.Core.Holant.Core.FiniteTensor
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Fintype.BigOperators

/-!
# Finite tensor-network semantics

A common semantic model for finite CSP and Holant instances. An open instance
has finitely many constraint vertices, finitely many internal variables, and a
canonically ordered boundary. Each ordered vertex port refers either to an
internal variable or to a boundary position.

Repeated references express variable identification. Consequently this layer
is general enough for CSP factor graphs; later Holant and diagram layers add
degree, pairing, embedding, and encoding invariants without changing the
partition-function semantics.
-/

@[expose] public section

namespace Undec.Core.Holant

open scoped BigOperators

universe u

/-- A finite open tensor-network instance over a homogeneous finite domain.

The boundary is ordered by `Fin boundaryArity`. Internal variables are summed
over, while boundary values remain free in `OpenInstance.tensor`. -/
structure OpenInstance (R : Type u) (domainCardinality boundaryArity : ℕ) where
  /-- Constraint vertices. -/
  Vertex : Type
  /-- Variables summed over during contraction. -/
  InternalVariable : Type
  /-- The vertex set is finite. -/
  [vertexFintype : Fintype Vertex]
  /-- The internal-variable set is finite. -/
  [internalVariableFintype : Fintype InternalVariable]
  /-- Equality of internal variables is effective. -/
  [internalVariableDecidableEq : DecidableEq InternalVariable]
  /-- Number of ordered ports at each vertex. -/
  arity : Vertex → ℕ
  /-- Tensor placed at each vertex. -/
  signature :
    (vertex : Vertex) → Signature R domainCardinality (arity vertex)
  /-- Variable or boundary position incident with each ordered port. -/
  variableAt :
    (vertex : Vertex) →
      Fin (arity vertex) → InternalVariable ⊕ Fin boundaryArity

namespace OpenInstance

universe x

variable {R : Type u} {domainCardinality boundaryArity : ℕ}

/-- Product over the internal variables of an instance. -/
def internalProduct {S : Type x} [CommMonoid S]
    (network : OpenInstance R domainCardinality boundaryArity)
    (value : network.InternalVariable → S) : S :=
  letI : Fintype network.InternalVariable :=
    network.internalVariableFintype
  ∏ internalVariable, value internalVariable

/-- Sum over the internal variables of an instance. -/
def internalSum {S : Type x} [AddCommMonoid S]
    (network : OpenInstance R domainCardinality boundaryArity)
    (value : network.InternalVariable → S) : S :=
  letI : Fintype network.InternalVariable :=
    network.internalVariableFintype
  ∑ internalVariable, value internalVariable

/-- The ordered input seen by one vertex under internal and boundary
assignments. -/
def localAssignment
    (network : OpenInstance R domainCardinality boundaryArity)
    (internalAssignment : network.InternalVariable →
      Domain domainCardinality)
    (boundaryAssignment : Assignment domainCardinality boundaryArity)
    (vertex : network.Vertex) :
    Assignment domainCardinality (network.arity vertex) :=
  fun port =>
    (network.variableAt vertex port).elim internalAssignment boundaryAssignment

/-- The product of all vertex weights for fixed internal and boundary
assignments. -/
def assignmentWeight [CommMonoid R]
    (network : OpenInstance R domainCardinality boundaryArity)
    (internalAssignment : network.InternalVariable →
      Domain domainCardinality)
    (boundaryAssignment : Assignment domainCardinality boundaryArity) : R :=
  letI : Fintype network.Vertex := network.vertexFintype
  ∏ vertex : network.Vertex,
      network.signature vertex
        (network.localAssignment internalAssignment boundaryAssignment vertex)

/-- Contract every internal variable, leaving the ordered boundary as a
tensor. -/
def tensor [CommSemiring R]
    (network : OpenInstance R domainCardinality boundaryArity) :
    Tensor R domainCardinality boundaryArity :=
  letI : Fintype network.InternalVariable :=
    network.internalVariableFintype
  letI : DecidableEq network.InternalVariable :=
    network.internalVariableDecidableEq
  fun boundaryAssignment =>
    ∑ internalAssignment :
        network.InternalVariable → Domain domainCardinality,
      network.assignmentWeight internalAssignment boundaryAssignment

/-- Regard a tensor as a one-vertex open instance with no internal
variables. -/
def ofTensor {arity : ℕ} (value : Tensor R domainCardinality arity) :
    OpenInstance R domainCardinality arity where
  Vertex := Unit
  InternalVariable := Fin 0
  arity := fun _ => arity
  signature := fun _ => value
  variableAt := fun _ port => Sum.inr port

/-- Contracting the one-vertex presentation of a tensor returns the original
tensor. -/
@[simp]
theorem tensor_ofTensor [CommSemiring R] {arity : ℕ}
    (value : Tensor R domainCardinality arity) :
    (ofTensor value).tensor = value := by
  ext boundaryAssignment
  unfold tensor assignmentWeight localAssignment ofTensor
  simp

end OpenInstance

/-- A closed finite tensor-network instance. -/
abbrev Instance (R : Type u) (domainCardinality : ℕ) :=
  OpenInstance R domainCardinality 0

namespace Instance

variable {R : Type u} {domainCardinality : ℕ}

/-- The unique assignment to an empty boundary. -/
def emptyBoundary : Assignment domainCardinality 0 :=
  Fin.elim0

/-- The partition function of a closed instance. -/
def evaluate [CommSemiring R]
    (network : Instance R domainCardinality) : R :=
  network.tensor emptyBoundary

/-- A closed one-vertex instance whose ports are distinct internal
variables. -/
def ofTensor {arity : ℕ} (value : Tensor R domainCardinality arity) :
    Instance R domainCardinality where
  Vertex := Unit
  InternalVariable := Fin arity
  arity := fun _ => arity
  signature := fun _ => value
  variableAt := fun _ port => Sum.inl port

/-- The partition function of a one-vertex closed instance is the sum of all
entries of its tensor. -/
@[simp]
theorem evaluate_ofTensor [CommSemiring R] {arity : ℕ}
    (value : Tensor R domainCardinality arity) :
    evaluate (ofTensor value) = ∑ assignment, value assignment := by
  unfold evaluate OpenInstance.tensor OpenInstance.assignmentWeight
    OpenInstance.localAssignment ofTensor
  simp

end Instance

end Undec.Core.Holant
