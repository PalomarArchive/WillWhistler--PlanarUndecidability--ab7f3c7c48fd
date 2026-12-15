module

public import Undec.Core.Holant.Problem.CSP

/-!
# Edge-CSP presentations

An edge-CSP instance is a weighted CSP in which every variable has total
port-degree two.  Keeping this as a proof-carrying refinement preserves the
native source condition while reusing the common partition semantics.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.EdgeCSP

open scoped BigOperators

universe u

/-- Number of ordered ports carrying one variable in finite incidence data. -/
def incidenceDegree
    {Vertex Variable : Type}
    [Fintype Vertex] [DecidableEq Variable]
    (arity : Vertex → ℕ)
    (variableAt : (vertex : Vertex) → Fin (arity vertex) → Variable)
    (v : Variable) : ℕ :=
  ∑ vertex : Vertex,
    Fintype.card
      { port : Fin (arity vertex) //
        variableAt vertex port = v }

/-- Every variable in finite incidence data has the prescribed total
port-degree. -/
def HasDegree
    {Vertex Variable : Type}
    [Fintype Vertex] [DecidableEq Variable]
    (arity : Vertex → ℕ)
    (variableAt : (vertex : Vertex) → Fin (arity vertex) → Variable)
    (degree : ℕ) :
    Prop :=
  ∀ v, incidenceDegree arity variableAt v = degree

/-- Every variable in finite incidence data has total port-degree two. -/
def HasDegreeTwo
    {Vertex Variable : Type}
    [Fintype Vertex] [DecidableEq Variable]
    (arity : Vertex → ℕ)
    (variableAt : (vertex : Vertex) → Fin (arity vertex) → Variable) :
    Prop :=
  HasDegree arity variableAt 2

/-- Number of constraint ports occupied by one variable. -/
def variableDegree
    {R : Type u} {domainCardinality : ℕ}
    (problem : CSP.WeightedInstance R domainCardinality)
    (v : problem.Variable) : ℕ :=
  incidenceDegree problem.arity problem.variableAt v

/-- A weighted CSP has edge incidence when every variable occurs at exactly
two ordered constraint ports. -/
def HasEdgeIncidence
    {R : Type u} {domainCardinality : ℕ}
    (problem : CSP.WeightedInstance R domainCardinality) : Prop :=
  HasDegreeTwo problem.arity problem.variableAt

/-- Number of relational-constraint ports occupied by one variable. -/
def decisionVariableDegree
    {domainCardinality : ℕ}
    (problem : CSP.DecisionInstance domainCardinality)
    (v : problem.Variable) : ℕ :=
  incidenceDegree problem.arity problem.variableAt v

/-- A relational decision CSP has edge incidence when every variable occurs
at exactly two ordered constraint ports. -/
def HasDecisionEdgeIncidence
    {domainCardinality : ℕ}
    (problem : CSP.DecisionInstance domainCardinality) : Prop :=
  HasDegreeTwo problem.arity problem.variableAt

/-- A proof-carrying weighted edge-CSP instance. -/
structure WeightedInstance (R : Type u) (domainCardinality : ℕ) where
  /-- Underlying weighted CSP data. -/
  toCSP : CSP.WeightedInstance R domainCardinality
  /-- Every variable is an edge, hence has degree two. -/
  edgeIncidence : HasEdgeIncidence toCSP

namespace WeightedInstance

variable {R : Type u} {domainCardinality : ℕ}

/-- Native edge-CSP partition function. -/
def partitionFunction [CommSemiring R]
    (problem : WeightedInstance R domainCardinality) : R :=
  problem.toCSP.partitionFunction

/-- Edge-CSP translates to the common tensor-network semantics through its
underlying CSP. -/
def toTensorNetwork
    (problem : WeightedInstance R domainCardinality) :
    Undec.Core.Holant.Instance R domainCardinality :=
  problem.toCSP.toTensorNetwork

/-- The edge-CSP translation preserves the partition function exactly. -/
theorem evaluate_toTensorNetwork [CommSemiring R]
    (problem : WeightedInstance R domainCardinality) :
    Undec.Core.Holant.Instance.evaluate problem.toTensorNetwork =
      problem.partitionFunction :=
  problem.toCSP.evaluate_toTensorNetwork

end WeightedInstance

/-- A proof-carrying relational decision edge-CSP instance. -/
structure DecisionInstance (domainCardinality : ℕ) where
  /-- Underlying relational decision-CSP data. -/
  toCSP : CSP.DecisionInstance domainCardinality
  /-- Every variable is an edge, hence has degree two. -/
  edgeIncidence : HasDecisionEdgeIncidence toCSP

namespace DecisionInstance

variable {domainCardinality : ℕ}

/-- Native decision edge-CSP satisfiability predicate. -/
def IsSatisfiable
    (problem : DecisionInstance domainCardinality) : Prop :=
  problem.toCSP.IsSatisfiable

/-- Exact number of satisfying assignments of a decision edge-CSP. -/
def solutionCount
    (problem : DecisionInstance domainCardinality) : ℕ :=
  problem.toCSP.solutionCount

/-- A relational decision edge-CSP translates to the natural-valued common
tensor-network semantics through relation indicators. -/
def toTensorNetwork
    (problem : DecisionInstance domainCardinality) :
    Undec.Core.Holant.Instance ℕ domainCardinality :=
  problem.toCSP.toTensorNetwork

/-- The natural tensor-network partition function is exactly the decision
edge-CSP solution count. -/
theorem evaluate_toTensorNetwork
    (problem : DecisionInstance domainCardinality) :
    Undec.Core.Holant.Instance.evaluate problem.toTensorNetwork =
      problem.solutionCount :=
  problem.toCSP.evaluate_toTensorNetwork

/-- A decision edge-CSP is satisfiable exactly when its solution count is
non-zero. -/
theorem isSatisfiable_iff_solutionCount_ne_zero
    (problem : DecisionInstance domainCardinality) :
    problem.IsSatisfiable ↔ problem.solutionCount ≠ 0 :=
  problem.toCSP.isSatisfiable_iff_solutionCount_ne_zero

end DecisionInstance

end Undec.Core.Holant.Problem.EdgeCSP
