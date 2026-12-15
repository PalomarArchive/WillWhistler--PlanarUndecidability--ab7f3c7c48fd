module

public import Undec.Core.Holant.Problem.EdgeCSP

/-!
# Holant presentations

This module gives ordinary and bipartite Holant their native finite-graph
semantics and proves that their partition functions agree exactly with the
common tensor-network semantics.  Ports are ordered, parallel edges are
allowed, and an ordinary Holant edge has total port-degree two.  In the
bipartite presentation every edge occurs once on each side.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.Holant

open scoped BigOperators

universe u

/-- A closed weighted Holant instance.  Every edge occupies exactly two
ordered vertex ports; the two ports may belong to the same vertex. -/
structure WeightedInstance (R : Type u) (domainCardinality : ℕ) where
  /-- Constraint vertices. -/
  Vertex : Type
  /-- Graph edges, whose values are summed over. -/
  Edge : Type
  /-- The vertex set is finite. -/
  [vertexFintype : Fintype Vertex]
  /-- The edge set is finite. -/
  [edgeFintype : Fintype Edge]
  /-- Edge equality is decidable. -/
  [edgeDecidableEq : DecidableEq Edge]
  /-- Ordered arity of each vertex signature. -/
  arity : Vertex → ℕ
  /-- Signature placed at each vertex. -/
  signature :
    (vertex : Vertex) →
      Signature R domainCardinality (arity vertex)
  /-- Edge occupying each ordered vertex port. -/
  edgeAt :
    (vertex : Vertex) →
      Fin (arity vertex) → Edge
  /-- Every edge occupies exactly two ports. -/
  edgeIncidence : EdgeCSP.HasDegreeTwo arity edgeAt

attribute [instance] WeightedInstance.vertexFintype
  WeightedInstance.edgeFintype
  WeightedInstance.edgeDecidableEq

namespace WeightedInstance

variable {R : Type u} {domainCardinality : ℕ}

/-- Regard a weighted edge-CSP instance as an ordinary Holant instance. -/
def ofEdgeCSP
    (problem : EdgeCSP.WeightedInstance R domainCardinality) :
    WeightedInstance R domainCardinality where
  Vertex := problem.toCSP.Constraint
  Edge := problem.toCSP.Variable
  arity := problem.toCSP.arity
  signature := problem.toCSP.signature
  edgeAt := problem.toCSP.variableAt
  edgeIncidence := problem.edgeIncidence

/-- Ordered local assignment seen by one Holant vertex. -/
def localAssignment
    (problem : WeightedInstance R domainCardinality)
    (assignment : problem.Edge → Domain domainCardinality)
    (vertex : problem.Vertex) :
    Assignment domainCardinality (problem.arity vertex) :=
  fun port => assignment (problem.edgeAt vertex port)

/-- Product of all vertex weights under one edge assignment. -/
def assignmentWeight [CommMonoid R]
    (problem : WeightedInstance R domainCardinality)
    (assignment : problem.Edge → Domain domainCardinality) : R :=
  ∏ vertex : problem.Vertex,
    problem.signature vertex
      (problem.localAssignment assignment vertex)

/-- Native weighted-Holant partition function. -/
def partitionFunction [CommSemiring R]
    (problem : WeightedInstance R domainCardinality) : R :=
  ∑ assignment : problem.Edge → Domain domainCardinality,
    problem.assignmentWeight assignment

/-- Regard a Holant instance as a degree-two weighted CSP. -/
def toEdgeCSP
    (problem : WeightedInstance R domainCardinality) :
    EdgeCSP.WeightedInstance R domainCardinality where
  toCSP :=
    { Variable := problem.Edge
      Constraint := problem.Vertex
      arity := problem.arity
      signature := problem.signature
      variableAt := problem.edgeAt }
  edgeIncidence := problem.edgeIncidence

/-- Converting an edge-CSP to Holant and back recovers it exactly. -/
@[simp]
theorem toEdgeCSP_ofEdgeCSP
    (problem : EdgeCSP.WeightedInstance R domainCardinality) :
    (ofEdgeCSP problem).toEdgeCSP = problem := by
  rfl

/-- Translate a weighted Holant instance into the common closed
tensor-network semantics. -/
def toTensorNetwork
    (problem : WeightedInstance R domainCardinality) :
    Undec.Core.Holant.Instance R domainCardinality :=
  problem.toEdgeCSP.toTensorNetwork

/-- Conversion to edge-CSP preserves the native assignment weight. -/
theorem assignmentWeight_toEdgeCSP [CommMonoid R]
    (problem : WeightedInstance R domainCardinality)
    (assignment : problem.Edge → Domain domainCardinality) :
    problem.toEdgeCSP.toCSP.assignmentWeight assignment =
      problem.assignmentWeight assignment := by
  rfl

/-- Conversion to edge-CSP preserves the native partition function. -/
theorem partitionFunction_toEdgeCSP [CommSemiring R]
    (problem : WeightedInstance R domainCardinality) :
    problem.toEdgeCSP.partitionFunction =
      problem.partitionFunction := by
  rfl

/-- The common tensor-network evaluation is exactly the weighted-Holant
partition function. -/
theorem evaluate_toTensorNetwork [CommSemiring R]
    (problem : WeightedInstance R domainCardinality) :
    Undec.Core.Holant.Instance.evaluate problem.toTensorNetwork =
      problem.partitionFunction := by
  exact problem.toEdgeCSP.evaluate_toTensorNetwork

end WeightedInstance

/-- A closed weighted bipartite Holant instance.  Each edge occupies exactly
one ordered port on the left and one ordered port on the right. -/
structure BipartiteWeightedInstance
    (R : Type u) (domainCardinality : ℕ) where
  /-- Left-side constraint vertices. -/
  LeftVertex : Type
  /-- Right-side constraint vertices. -/
  RightVertex : Type
  /-- Bipartite graph edges, whose values are summed over. -/
  Edge : Type
  /-- The left vertex set is finite. -/
  [leftVertexFintype : Fintype LeftVertex]
  /-- The right vertex set is finite. -/
  [rightVertexFintype : Fintype RightVertex]
  /-- The edge set is finite. -/
  [edgeFintype : Fintype Edge]
  /-- Edge equality is decidable. -/
  [edgeDecidableEq : DecidableEq Edge]
  /-- Ordered arity of each left signature. -/
  leftArity : LeftVertex → ℕ
  /-- Ordered arity of each right signature. -/
  rightArity : RightVertex → ℕ
  /-- Signature placed at each left vertex. -/
  leftSignature :
    (vertex : LeftVertex) →
      Signature R domainCardinality (leftArity vertex)
  /-- Signature placed at each right vertex. -/
  rightSignature :
    (vertex : RightVertex) →
      Signature R domainCardinality (rightArity vertex)
  /-- Edge occupying each ordered left port. -/
  leftEdgeAt :
    (vertex : LeftVertex) →
      Fin (leftArity vertex) → Edge
  /-- Edge occupying each ordered right port. -/
  rightEdgeAt :
    (vertex : RightVertex) →
      Fin (rightArity vertex) → Edge
  /-- Every edge occurs at exactly one left port. -/
  leftIncidence :
    ∀ edge,
      EdgeCSP.incidenceDegree leftArity leftEdgeAt edge = 1
  /-- Every edge occurs at exactly one right port. -/
  rightIncidence :
    ∀ edge,
      EdgeCSP.incidenceDegree rightArity rightEdgeAt edge = 1

attribute [instance] BipartiteWeightedInstance.leftVertexFintype
  BipartiteWeightedInstance.rightVertexFintype
  BipartiteWeightedInstance.edgeFintype
  BipartiteWeightedInstance.edgeDecidableEq

namespace BipartiteWeightedInstance

variable {R : Type u} {domainCardinality : ℕ}

/-- Weight contributed by all left vertices under one edge assignment. -/
def leftAssignmentWeight [CommMonoid R]
    (problem : BipartiteWeightedInstance R domainCardinality)
    (assignment : problem.Edge → Domain domainCardinality) : R :=
  ∏ vertex : problem.LeftVertex,
    problem.leftSignature vertex
      (fun port => assignment (problem.leftEdgeAt vertex port))

/-- Weight contributed by all right vertices under one edge assignment. -/
def rightAssignmentWeight [CommMonoid R]
    (problem : BipartiteWeightedInstance R domainCardinality)
    (assignment : problem.Edge → Domain domainCardinality) : R :=
  ∏ vertex : problem.RightVertex,
    problem.rightSignature vertex
      (fun port => assignment (problem.rightEdgeAt vertex port))

/-- Product of the left and right weights under one edge assignment. -/
def assignmentWeight [CommMonoid R]
    (problem : BipartiteWeightedInstance R domainCardinality)
    (assignment : problem.Edge → Domain domainCardinality) : R :=
  problem.leftAssignmentWeight assignment *
    problem.rightAssignmentWeight assignment

/-- Native weighted bipartite-Holant partition function. -/
def partitionFunction [CommSemiring R]
    (problem : BipartiteWeightedInstance R domainCardinality) : R :=
  ∑ assignment : problem.Edge → Domain domainCardinality,
    problem.assignmentWeight assignment

/-- Arity of a vertex in the combined ordinary-Holant presentation. -/
def combinedArity
    (problem : BipartiteWeightedInstance R domainCardinality) :
    problem.LeftVertex ⊕ problem.RightVertex → ℕ
  | Sum.inl vertex => problem.leftArity vertex
  | Sum.inr vertex => problem.rightArity vertex

/-- Signature of a vertex in the combined ordinary-Holant presentation. -/
def combinedSignature
    (problem : BipartiteWeightedInstance R domainCardinality) :
    (vertex : problem.LeftVertex ⊕ problem.RightVertex) →
      Signature R domainCardinality (problem.combinedArity vertex)
  | Sum.inl vertex => problem.leftSignature vertex
  | Sum.inr vertex => problem.rightSignature vertex

/-- Edge at a port in the combined ordinary-Holant presentation. -/
def combinedEdgeAt
    (problem : BipartiteWeightedInstance R domainCardinality) :
    (vertex : problem.LeftVertex ⊕ problem.RightVertex) →
      Fin (problem.combinedArity vertex) → problem.Edge
  | Sum.inl vertex => problem.leftEdgeAt vertex
  | Sum.inr vertex => problem.rightEdgeAt vertex

/-- Every edge has degree two after forgetting the bipartition. -/
theorem combinedEdgeIncidence
    (problem : BipartiteWeightedInstance R domainCardinality) :
    EdgeCSP.HasDegreeTwo problem.combinedArity problem.combinedEdgeAt := by
  intro edge
  unfold EdgeCSP.incidenceDegree
  rw [Fintype.sum_sum_type]
  change
    EdgeCSP.incidenceDegree problem.leftArity problem.leftEdgeAt edge +
      EdgeCSP.incidenceDegree problem.rightArity problem.rightEdgeAt edge = 2
  rw [problem.leftIncidence edge, problem.rightIncidence edge]

/-- Forget the bipartition and obtain an ordinary Holant instance. -/
def toWeightedInstance
    (problem : BipartiteWeightedInstance R domainCardinality) :
    WeightedInstance R domainCardinality where
  Vertex := problem.LeftVertex ⊕ problem.RightVertex
  Edge := problem.Edge
  arity := problem.combinedArity
  signature := problem.combinedSignature
  edgeAt := problem.combinedEdgeAt
  edgeIncidence := problem.combinedEdgeIncidence

/-- Translate a bipartite Holant instance into the common tensor-network
semantics after forgetting the vertex bipartition. -/
def toTensorNetwork
    (problem : BipartiteWeightedInstance R domainCardinality) :
    Undec.Core.Holant.Instance R domainCardinality :=
  problem.toWeightedInstance.toTensorNetwork

/-- Forgetting the bipartition preserves the weight of every edge
assignment. -/
theorem assignmentWeight_toWeightedInstance [CommMonoid R]
    (problem : BipartiteWeightedInstance R domainCardinality)
    (assignment : problem.Edge → Domain domainCardinality) :
    problem.toWeightedInstance.assignmentWeight assignment =
      problem.assignmentWeight assignment := by
  unfold WeightedInstance.assignmentWeight assignmentWeight
    leftAssignmentWeight rightAssignmentWeight
  change
    (∏ vertex : problem.LeftVertex ⊕ problem.RightVertex,
      problem.combinedSignature vertex
        (fun port => assignment (problem.combinedEdgeAt vertex port))) =
      (∏ vertex : problem.LeftVertex,
        problem.leftSignature vertex
          (fun port => assignment (problem.leftEdgeAt vertex port))) *
      ∏ vertex : problem.RightVertex,
        problem.rightSignature vertex
          (fun port => assignment (problem.rightEdgeAt vertex port))
  rw [Fintype.prod_sum_type]
  rfl

/-- Forgetting the bipartition preserves the partition function. -/
theorem partitionFunction_toWeightedInstance [CommSemiring R]
    (problem : BipartiteWeightedInstance R domainCardinality) :
    problem.toWeightedInstance.partitionFunction =
      problem.partitionFunction := by
  unfold WeightedInstance.partitionFunction partitionFunction
  apply Finset.sum_congr rfl
  intro assignment _
  exact problem.assignmentWeight_toWeightedInstance assignment

/-- The common tensor-network evaluation is exactly the weighted
bipartite-Holant partition function. -/
theorem evaluate_toTensorNetwork [CommSemiring R]
    (problem : BipartiteWeightedInstance R domainCardinality) :
    Undec.Core.Holant.Instance.evaluate problem.toTensorNetwork =
      problem.partitionFunction := by
  change
    Undec.Core.Holant.Instance.evaluate problem.toWeightedInstance.toTensorNetwork =
      problem.partitionFunction
  calc
    _ = problem.toWeightedInstance.partitionFunction :=
      problem.toWeightedInstance.evaluate_toTensorNetwork
    _ = problem.partitionFunction :=
      problem.partitionFunction_toWeightedInstance

end BipartiteWeightedInstance

end Undec.Core.Holant.Problem.Holant
