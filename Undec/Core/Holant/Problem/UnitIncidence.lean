module

public import Undec.Core.Holant.Problem.EdgeCSP

/-!
# Unit-incidence data as a bijection

If every variable occurs at exactly one ordered port, the map from dependent
vertex-port positions to variables is bijective. This turns a port table into
an equivalence without choosing an arbitrary inverse or reordering ports.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.EdgeCSP

variable {Vertex Variable : Type}
variable [Fintype Vertex] [DecidableEq Variable]
variable (arity : Vertex → ℕ)
variable (variableAt : (vertex : Vertex) → Fin (arity vertex) → Variable)

/-- The edge label at an ordered vertex-port position. -/
def portIncidenceMap : (Σ vertex : Vertex, Fin (arity vertex)) → Variable
  | ⟨vertex, port⟩ => variableAt vertex port

private def fiberEquiv (edge : Variable) :
    {position : Σ vertex : Vertex, Fin (arity vertex) //
      portIncidenceMap arity variableAt position = edge} ≃
    Σ vertex : Vertex,
      {port : Fin (arity vertex) // variableAt vertex port = edge} where
  toFun position := ⟨position.1.1, ⟨position.1.2, position.2⟩⟩
  invFun position := ⟨⟨position.1, position.2.1⟩, position.2.2⟩
  left_inv := by rintro ⟨⟨vertex, port⟩, h⟩; rfl
  right_inv := by rintro ⟨vertex, ⟨port, h⟩⟩; rfl

private theorem fiber_card_eq_degree (edge : Variable) :
    Fintype.card {position : Σ vertex : Vertex, Fin (arity vertex) //
      portIncidenceMap arity variableAt position = edge} =
      incidenceDegree arity variableAt edge := by
  rw [Fintype.card_congr (fiberEquiv arity variableAt edge)]
  simp only [Fintype.card_sigma, incidenceDegree]

/-- Double-counting ordered incidences gives the sum of all variable
degrees, with no regularity assumption. -/
theorem sum_incidenceDegree_eq_sum_arity
    [Fintype Variable] :
    (∑ edge : Variable,
      incidenceDegree arity variableAt edge) =
        ∑ vertex : Vertex, arity vertex := by
  classical
  calc
    (∑ edge : Variable,
      incidenceDegree arity variableAt edge) =
        ∑ edge : Variable,
          Fintype.card {position : Σ vertex : Vertex,
            Fin (arity vertex) //
              portIncidenceMap arity variableAt position = edge} := by
      apply Finset.sum_congr rfl
      intro edge _
      exact (fiber_card_eq_degree arity variableAt edge).symm
    _ = Fintype.card
        (Σ edge : Variable,
          {position : Σ vertex : Vertex,
            Fin (arity vertex) //
              portIncidenceMap arity variableAt position = edge}) := by
      rw [Fintype.card_sigma]
    _ = Fintype.card
        (Σ vertex : Vertex, Fin (arity vertex)) :=
      Fintype.card_congr
        (Equiv.sigmaFiberEquiv (portIncidenceMap arity variableAt))
    _ = ∑ vertex : Vertex, arity vertex := by
      simp [Fintype.card_sigma]

/-- Unit incidence says precisely that ordered port positions enumerate the
variables without repetition or omission. -/
theorem portIncidenceMap_bijective_of_hasDegree_one
    (hdegree : HasDegree arity variableAt 1) :
    Function.Bijective (portIncidenceMap arity variableAt) := by
  have hcard (edge : Variable) :
      Fintype.card {position : Σ vertex : Vertex, Fin (arity vertex) //
        portIncidenceMap arity variableAt position = edge} = 1 := by
    rw [fiber_card_eq_degree]
    exact hdegree edge
  constructor
  · intro first second heq
    obtain ⟨unique, hunique⟩ := Fintype.card_eq_one_iff.mp
      (hcard (portIncidenceMap arity variableAt first))
    have hfirst :
        (⟨first, rfl⟩ : {position //
          portIncidenceMap arity variableAt position =
            portIncidenceMap arity variableAt first}) = unique := hunique _
    have hsecond :
        (⟨second, heq.symm⟩ : {position //
          portIncidenceMap arity variableAt position =
            portIncidenceMap arity variableAt first}) = unique := hunique _
    exact congrArg Subtype.val (hfirst.trans hsecond.symm)
  · intro edge
    obtain ⟨position, _⟩ := Fintype.card_eq_one_iff.mp (hcard edge)
    exact ⟨position.1, position.2⟩

/-- Unit incidence makes the total number of ordered ports equal the
number of variables. -/
theorem sum_arity_eq_card_of_hasDegree_one
    [Fintype Variable]
    (hdegree : HasDegree arity variableAt 1) :
    (∑ vertex : Vertex, arity vertex) = Fintype.card Variable := by
  classical
  let equivalence : (Σ vertex : Vertex, Fin (arity vertex)) ≃ Variable :=
    Equiv.ofBijective (portIncidenceMap arity variableAt)
      (portIncidenceMap_bijective_of_hasDegree_one
        arity variableAt hdegree)
  calc
    (∑ vertex : Vertex, arity vertex) =
        Fintype.card (Σ vertex : Vertex, Fin (arity vertex)) := by
      simp [Fintype.card_sigma]
    _ = Fintype.card Variable := Fintype.card_congr equivalence

end Undec.Core.Holant.Problem.EdgeCSP
