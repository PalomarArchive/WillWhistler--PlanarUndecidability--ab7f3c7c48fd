module

public import Undec.Core.Holant.Bridge.ChallengeVertex

/-!
# Vertex colourings and uniform incidence colourings

Each edge label occurs once among a side's ordered ports. If every row
has at least one port, a colouring of edge labels that is constant
within each row is equivalent to one colour per row. This is the
incidence bookkeeping used by spin-model Holant reductions.
-/

@[expose] public section

namespace Undec.Core.Holant

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Bridge
open scoped Classical

variable {α : Type*} {e : ℕ}

/-- A colour of edge labels is constant on each ordered vertex row. -/
def UniformOnRows (rows : List (Row e))
    (assignment : Fin e → α) : Prop :=
  ∀ row : Fin rows.length,
    ∀ first second : Fin (rows.get row).ports.length,
      assignment ((rows.get row).ports.get first) =
        assignment ((rows.get row).ports.get second)

/-- Give an edge the colour of the unique vertex row containing its
left incidence port. -/
def edgeColourOfVertices
    (rows : List (Row e))
    (hcount : ∀ edge : Fin e, (sidePorts rows).count edge = 1)
    (vertexColour : Fin rows.length → α) :
    Fin e → α :=
  fun edge => vertexColour
    (((sidePortEquiv rows hcount).symm edge).1)

theorem edgeColourOfVertices_at_port
    (rows : List (Row e))
    (hcount : ∀ edge : Fin e, (sidePorts rows).count edge = 1)
    (vertexColour : Fin rows.length → α)
    (row : Fin rows.length)
    (port : Fin (rows.get row).ports.length) :
    edgeColourOfVertices rows hcount vertexColour
        ((rows.get row).ports.get port) =
      vertexColour row := by
  have hposition :
      (sidePortEquiv rows hcount).symm
        ((rows.get row).ports.get port) =
      (⟨row, port⟩ : RowPort rows) := by
    exact Equiv.symm_apply_apply (sidePortEquiv rows hcount)
      ⟨row, port⟩
  unfold edgeColourOfVertices
  rw [hposition]

theorem edgeColourOfVertices_uniform
    (rows : List (Row e))
    (hcount : ∀ edge : Fin e, (sidePorts rows).count edge = 1)
    (vertexColour : Fin rows.length → α) :
    UniformOnRows rows
      (edgeColourOfVertices rows hcount vertexColour) := by
  intro row first second
  rw [edgeColourOfVertices_at_port,
    edgeColourOfVertices_at_port]

/-- Read one colour from the first port of each nonempty row. -/
def vertexColourOfEdges
    (rows : List (Row e))
    (hnonempty : ∀ row : Fin rows.length,
      0 < (rows.get row).ports.length)
    (assignment : Fin e → α) :
    Fin rows.length → α :=
  fun row => assignment
    ((rows.get row).ports.get ⟨0, hnonempty row⟩)

@[simp] theorem vertexColourOfEdges_edgeColourOfVertices
    (rows : List (Row e))
    (hcount : ∀ edge : Fin e, (sidePorts rows).count edge = 1)
    (hnonempty : ∀ row : Fin rows.length,
      0 < (rows.get row).ports.length)
    (vertexColour : Fin rows.length → α) :
    vertexColourOfEdges rows hnonempty
      (edgeColourOfVertices rows hcount vertexColour) =
      vertexColour := by
  funext row
  exact edgeColourOfVertices_at_port rows hcount
    vertexColour row ⟨0, hnonempty row⟩

theorem edgeColourOfVertices_vertexColourOfEdges
    (rows : List (Row e))
    (hcount : ∀ edge : Fin e, (sidePorts rows).count edge = 1)
    (hnonempty : ∀ row : Fin rows.length,
      0 < (rows.get row).ports.length)
    (assignment : Fin e → α)
    (huniform : UniformOnRows rows assignment) :
    edgeColourOfVertices rows hcount
      (vertexColourOfEdges rows hnonempty assignment) =
      assignment := by
  funext edge
  let position := (sidePortEquiv rows hcount).symm edge
  have hedge : edgeAt rows position = edge := by
    change (sidePortEquiv rows hcount) position = edge
    exact Equiv.apply_symm_apply (sidePortEquiv rows hcount) edge
  have hrow : vertexColourOfEdges rows hnonempty assignment
      position.1 = assignment (edgeAt rows position) := by
    rcases position with ⟨row, port⟩
    exact huniform row ⟨0, hnonempty row⟩ port
  calc
    edgeColourOfVertices rows hcount
        (vertexColourOfEdges rows hnonempty assignment) edge =
      vertexColourOfEdges rows hnonempty assignment position.1 := rfl
    _ = assignment (edgeAt rows position) := hrow
    _ = assignment edge := by rw [hedge]

/-- A bijection between ordinary row spins and uniform incidence
colourings. Isolated zero-port rows are excluded because their spins
have no incidence edge on which to appear. -/
def vertexColouringEquiv
    (rows : List (Row e))
    (hcount : ∀ edge : Fin e, (sidePorts rows).count edge = 1)
    (hnonempty : ∀ row : Fin rows.length,
      0 < (rows.get row).ports.length) :
    (Fin rows.length → α) ≃
      {assignment : Fin e → α // UniformOnRows rows assignment} where
  toFun vertexColour :=
    ⟨edgeColourOfVertices rows hcount vertexColour,
      edgeColourOfVertices_uniform rows hcount vertexColour⟩
  invFun assignment :=
    vertexColourOfEdges rows hnonempty assignment.val
  left_inv := vertexColourOfEdges_edgeColourOfVertices
    rows hcount hnonempty
  right_inv assignment := by
    apply Subtype.ext
    exact edgeColourOfVertices_vertexColourOfEdges
      rows hcount hnonempty assignment.val assignment.property

/-- Summing only uniform incidence colours is the same as summing one
spin per vertex row. The rows must be nonempty so that isolated spins
do not introduce an extra domain-size factor. -/
theorem sum_uniformOnRows_eq_sum_vertexColours
    [Fintype α] {K : Type*} [AddCommMonoid K]
    (rows : List (Row e))
    (hcount : ∀ edge : Fin e, (sidePorts rows).count edge = 1)
    (hnonempty : ∀ row : Fin rows.length,
      0 < (rows.get row).ports.length)
    (value : (Fin e → α) → K) :
    (∑ assignment : Fin e → α,
      if UniformOnRows rows assignment then value assignment else 0) =
    ∑ vertexColour : Fin rows.length → α,
      value (edgeColourOfVertices rows hcount vertexColour) := by
  classical
  calc
    _ = ∑ assignment ∈ (Finset.univ : Finset (Fin e → α)).filter
          (UniformOnRows rows), value assignment := by
      rw [Finset.sum_filter]
    _ = ∑ assignment : {a : Fin e → α // UniformOnRows rows a},
          value assignment.1 := by
      rw [← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
    _ = _ := by
      exact (Equiv.sum_comp
        (vertexColouringEquiv rows hcount hnonempty)
        (fun assignment => value assignment.1)).symm

end Undec.Core.Holant
