module

public import Undec.Core.Holant.Problem.BipartiteChargePalette
public import Undec.Core.Holant.Core.UnitIncidenceColouring

/-!
# Three-state Potts interactions as bipartite Holant signatures

Graph vertices carry equality signatures. A degree-two right vertex
carries the interaction weight `1 + t` for equal endpoint colours and
`1` otherwise. This file proves the local incidence sum for a finite
list of permitted vertex degrees; constructing a plane-preserving code
from an arbitrary planar graph is a separate reduction step.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.Potts

open Undec.Core.Holant.Statement
open scoped Classical BigOperators

noncomputable section

/-- All ordered ports of a graph vertex have the same spin. -/
def IsUniform {arity : ℕ} (colours : Fin arity → Fin 3) : Prop :=
  ∀ first second, colours first = colours second

/-- Equality at a vertex of any prescribed degree, including zero. -/
def equalitySignature {K : Type} [CommSemiring K]
    (arity : ℕ) : Statement.Signature K 3 where
  arity := arity
  table colours := if IsUniform colours then 1 else 0

/-- One three-state spin edge with temperature parameter `weight`. -/
def interactionSignature {K : Type} [CommSemiring K]
    (weight : K) : Statement.Signature K 3 where
  arity := 2
  table colours :=
    if colours 0 = colours 1 then 1 + weight else 1

/-- A finite incidence palette with allowed graph-vertex degrees and
one fixed edge-interaction weight. -/
def palette {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weight : K) : Palette K 3 where
  left := degrees.map equalitySignature
  right := [interactionSignature weight]

/-- The spins read in one ordered row of the bipartite code. -/
def rowColours {e : ℕ} (assignment : Fin e → Fin 3)
    (row : Row e) : Fin row.ports.length → Fin 3 :=
  fun port => assignment (row.ports.get port)

/-- Read the two incidence spins of a valid edge row. -/
def interactionFactor {K : Type} [CommSemiring K]
    {e : ℕ} (weight : K)
    (assignment : Fin e → Fin 3)
    (row : Row e) (htwo : row.ports.length = 2) : K :=
  if assignment (row.ports.get ⟨0, by omega⟩) =
      assignment (row.ports.get ⟨1, by omega⟩) then
    1 + weight
  else 1

/-- The right table of the incidence palette is exactly the edge
Boltzmann factor, with the label and arity checked by the code. -/
theorem rowValue_interaction {K : Type} [CommSemiring K]
    {e : ℕ} (weight : K)
    (assignment : Fin e → Fin 3)
    (row : Row e)
    (hvalid : row.Valid [interactionSignature weight]) :
    ∃ htwo : row.ports.length = 2,
      rowValue [interactionSignature weight] assignment row =
        interactionFactor weight assignment row htwo := by
  rcases row with ⟨label, ports⟩
  have hlabel : label = 0 := by
    have h := hvalid.1
    simp at h
    omega
  subst label
  have htwo : ports.length = 2 := by
    simpa [Row.Valid, interactionSignature,
      List.get_eq_getElem] using hvalid.2
  refine ⟨htwo, ?_⟩
  simp [rowValue, interactionFactor,
    interactionSignature, htwo,
    List.get_eq_getElem, List.getElem_cons_zero]

/-- Every right row of a valid Potts incidence code has two ports. -/
theorem rightRow_length_two {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weight : K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weight))
    (row : Fin code.right.length) :
    (code.right.get row).ports.length = 2 := by
  have hvalid := hcode.2.1 (code.right.get row)
    (List.get_mem code.right row)
  rcases hvalid with ⟨hlabel, hlength⟩
  have hzero : (code.right.get row).label = 0 := by
    simpa [palette] using hlabel
  simpa [palette, hzero, interactionSignature]
    using hlength

/-- The local right-row contribution is its concrete two-spin factor. -/
theorem rightRow_value_eq_factor {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weight : K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weight))
    (assignment : Fin code.edgeCount → Fin 3)
    (row : Fin code.right.length) :
    rowValue (palette degrees weight).right assignment
        (code.right.get row) =
      interactionFactor weight assignment
        (code.right.get row)
        (rightRow_length_two degrees weight code hcode row) := by
  obtain ⟨htwo, hvalue⟩ :=
    rowValue_interaction weight assignment (code.right.get row)
      (hcode.2.1 (code.right.get row)
        (List.get_mem code.right row))
  exact hvalue

/-- The left vertex table returns one exactly when its incidence
spins agree. -/
theorem rowValue_equality {K : Type} [CommSemiring K]
    {e : ℕ} (degrees : List ℕ) (assignment : Fin e → Fin 3)
    (row : Row e)
    (hvalid : row.Valid
      (degrees.map (equalitySignature (K := K)))) :
    rowValue (degrees.map (equalitySignature (K := K)))
        assignment row =
      if IsUniform (rowColours assignment row) then 1 else 0 := by
  induction degrees generalizing row with
  | nil =>
      simp [Row.Valid] at hvalid
  | cons degree rest ih =>
      rcases row with ⟨label, ports⟩
      cases label with
      | zero =>
          have hlength : ports.length = degree := by
            simpa [Row.Valid, List.get_eq_getElem,
              List.getElem_cons_zero, equalitySignature]
              using hvalid.2
          subst degree
          simp [rowValue, equalitySignature,
            List.get_eq_getElem, List.getElem_cons_zero]
          rfl
      | succ label =>
          have htail : (⟨label, ports⟩ : Row e).Valid
              (rest.map (equalitySignature (K := K))) := by
            rcases hvalid with ⟨hl, ha⟩
            refine ⟨by simpa using hl, ?_⟩
            simpa [List.get_eq_getElem,
              List.getElem_cons_succ] using ha
          have hstep :
              rowValue
                ((equalitySignature (K := K) degree) ::
                  rest.map equalitySignature)
                assignment ⟨label + 1, ports⟩ =
              rowValue (rest.map equalitySignature)
                assignment ⟨label, ports⟩ := by
            simp [rowValue, List.get_eq_getElem,
              List.getElem_cons_succ]
          rw [List.map_cons, hstep]
          exact ih ⟨label, ports⟩ htail

/-- For a well-formed code over this palette, the actual Holant sum
is the three-state spin sum over incidence-edge assignments satisfying
vertex equality. The right local tables are the Potts factors. -/
theorem holant_eq_uniformIncidenceSum {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weight : K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weight)) :
    holant (palette degrees weight) code =
      ∑ assignment : Fin code.edgeCount → Fin 3,
        if ∀ row ∈ code.left,
            IsUniform (rowColours assignment row) then
          (code.right.map
            (rowValue (palette degrees weight).right assignment)).prod
        else 0 := by
  classical
  unfold holant
  apply Finset.sum_congr rfl
  intro assignment _
  by_cases hleft : ∀ row ∈ code.left,
      IsUniform (rowColours assignment row)
  · have hprod :
        (code.left.map
          (rowValue (palette degrees weight).left assignment)).prod = 1 := by
      apply List.prod_eq_one
      intro value hvalue
      obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hvalue
      rw [show (palette degrees weight).left =
        degrees.map equalitySignature by rfl]
      rw [rowValue_equality degrees assignment row
        (hcode.1 row hrow)]
      simp [hleft row hrow]
    rw [ite_eq_left hleft, hprod, one_mul]
  · have hnot : ∃ row ∈ code.left,
        ¬IsUniform (rowColours assignment row) := by
      push Not at hleft
      exact hleft
    obtain ⟨row, hrow, hnonuniform⟩ := hnot
    have hprod :
        (code.left.map
          (rowValue (palette degrees weight).left assignment)).prod = 0 := by
      apply List.prod_eq_zero
      apply List.mem_map.mpr
      refine ⟨row, hrow, ?_⟩
      rw [show (palette degrees weight).left =
        degrees.map equalitySignature by rfl]
      rw [rowValue_equality degrees assignment row
        (hcode.1 row hrow)]
      simp [hnonuniform]
    rw [ite_eq_right (by
      intro hall
      exact hnonuniform (hall row hrow)), hprod]
    simp

/-- The actual Holant value is a sum over three-state incidence
colourings. Vertex equality is explicit and each graph edge contributes
its exact Potts interaction factor. -/
theorem holant_eq_spinIncidenceSum {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weight : K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weight)) :
    holant (palette degrees weight) code =
      ∑ assignment : Fin code.edgeCount → Fin 3,
        if ∀ row ∈ code.left,
            IsUniform (rowColours assignment row) then
          ∏ row : Fin code.right.length,
            interactionFactor weight assignment
              (code.right.get row)
              (rightRow_length_two degrees weight code hcode row)
        else 0 := by
  rw [holant_eq_uniformIncidenceSum degrees weight code hcode]
  apply Finset.sum_congr rfl
  intro assignment _
  have hright :
      (code.right.map
        (rowValue (palette degrees weight).right assignment)).prod =
        ∏ row : Fin code.right.length,
          interactionFactor weight assignment
            (code.right.get row)
            (rightRow_length_two degrees weight code hcode row) := by
    rw [← Fin.prod_univ_fun_getElem]
    apply Finset.prod_congr rfl
    intro row _
    exact rightRow_value_eq_factor degrees weight code hcode
      assignment row
  split_ifs <;> simp [hright]

/-- The left equality condition in the incidence sum is precisely
uniformity on the ordered rows of the underlying code. -/
theorem allRowsUniform_iff {e : ℕ}
    (rows : List (Row e)) (assignment : Fin e → Fin 3) :
    (∀ row ∈ rows, IsUniform (rowColours assignment row)) ↔
      UniformOnRows rows assignment := by
  simpa only [UniformOnRows, IsUniform, rowColours] using
    (List.forall_mem_iff_get (l := rows)
      (p := fun row => IsUniform (rowColours assignment row)))

/-- For a valid Potts incidence code with no isolated left rows,
the Holant value is the ordinary three-state vertex-spin partition
sum. Every right row contributes its two-endpoint interaction. -/
theorem holant_eq_vertexSpinSum {K : Type} [CommSemiring K]
    (degrees : List ℕ) (weight : K) (code : RawCode)
    (hcode : code.WellFormed (palette degrees weight))
    (hnonempty : ∀ row : Fin code.left.length,
      0 < (code.left.get row).ports.length) :
    holant (palette degrees weight) code =
      ∑ vertexColour : Fin code.left.length → Fin 3,
        ∏ row : Fin code.right.length,
          interactionFactor weight
            (edgeColourOfVertices code.left hcode.2.2.1 vertexColour)
            (code.right.get row)
            (rightRow_length_two degrees weight code hcode row) := by
  calc
    holant (palette degrees weight) code =
        ∑ assignment : Fin code.edgeCount → Fin 3,
          if UniformOnRows code.left assignment then
            ∏ row : Fin code.right.length,
              interactionFactor weight assignment
                (code.right.get row)
                (rightRow_length_two degrees weight code hcode row)
          else 0 := by
      rw [holant_eq_spinIncidenceSum degrees weight code hcode]
      apply Finset.sum_congr rfl
      intro assignment _
      by_cases huniform : UniformOnRows code.left assignment
      · rw [ite_eq_left ((allRowsUniform_iff code.left assignment).2 huniform),
          ite_eq_left huniform]
      · rw [ite_eq_right (fun hall =>
          huniform ((allRowsUniform_iff code.left assignment).1 hall)),
          ite_eq_right huniform]
    _ = _ := sum_uniformOnRows_eq_sum_vertexColours
      code.left hcode.2.2.1 hnonempty
      (fun assignment => ∏ row : Fin code.right.length,
        interactionFactor weight assignment
          (code.right.get row)
          (rightRow_length_two degrees weight code hcode row))

/-- The two endpoint colours of an interaction row are different. -/
def EndpointColoursDiffer {e : ℕ}
    (assignment : Fin e → Fin 3)
    (row : Row e) (htwo : row.ports.length = 2) : Prop :=
  assignment (row.ports.get ⟨0, by omega⟩) ≠
    assignment (row.ports.get ⟨1, by omega⟩)

theorem interactionFactor_neg_one {e : ℕ}
    (assignment : Fin e → Fin 3)
    (row : Row e) (htwo : row.ports.length = 2) :
    interactionFactor (-1 : ℤ) assignment row htwo =
      if EndpointColoursDiffer assignment row htwo then 1 else 0 := by
  by_cases h : assignment (row.ports.get ⟨0, by omega⟩) =
      assignment (row.ports.get ⟨1, by omega⟩)
  · simp only [List.get_eq_getElem] at h
    simp [interactionFactor, EndpointColoursDiffer,
      List.get_eq_getElem, h]
  · simp only [List.get_eq_getElem] at h
    simp [interactionFactor, EndpointColoursDiffer,
      List.get_eq_getElem, h]

/-- Count proper three-colourings of the graph represented by a valid
incidence code. The left rows are graph vertices, the right rows are
graph edges, and the repeated incidence of a loop is retained. -/
def properIncidenceVertexColouringCount
    (degrees : List ℕ) (code : RawCode)
    (hcode : code.WellFormed (palette degrees (-1 : ℤ))) : ℕ :=
  ∑ vertexColour : Fin code.left.length → Fin 3,
    if ∀ row : Fin code.right.length,
        EndpointColoursDiffer
          (edgeColourOfVertices code.left hcode.2.2.1 vertexColour)
          (code.right.get row)
          (rightRow_length_two degrees (-1 : ℤ) code hcode row)
      then 1 else 0

/-- At zero temperature, the incidence Holant is exactly the integer
count of proper three-colourings of its graph, assuming every graph
vertex has a port. -/
theorem holant_neg_one_eq_properIncidenceColouringCount
    (degrees : List ℕ) (code : RawCode)
    (hcode : code.WellFormed (palette degrees (-1 : ℤ)))
    (hnonempty : ∀ row : Fin code.left.length,
      0 < (code.left.get row).ports.length) :
    holant (palette degrees (-1 : ℤ)) code =
      (properIncidenceVertexColouringCount degrees code hcode : ℤ) := by
  rw [holant_eq_vertexSpinSum degrees (-1 : ℤ) code hcode hnonempty]
  unfold properIncidenceVertexColouringCount
  rw [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro vertexColour _
  let assignment :=
    edgeColourOfVertices code.left hcode.2.2.1 vertexColour
  have hfactor (row : Fin code.right.length) :
      interactionFactor (-1 : ℤ) assignment
          (code.right.get row)
          (rightRow_length_two degrees (-1 : ℤ) code hcode row) =
        if EndpointColoursDiffer assignment
            (code.right.get row)
            (rightRow_length_two degrees (-1 : ℤ) code hcode row)
        then 1 else 0 :=
    interactionFactor_neg_one assignment (code.right.get row)
      (rightRow_length_two degrees (-1 : ℤ) code hcode row)
  have hprod :
      (∏ row : Fin code.right.length,
        interactionFactor (-1 : ℤ) assignment
          (code.right.get row)
          (rightRow_length_two degrees (-1 : ℤ) code hcode row)) =
      ∏ row : Fin code.right.length,
        if EndpointColoursDiffer assignment
            (code.right.get row)
            (rightRow_length_two degrees (-1 : ℤ) code hcode row)
        then (1 : ℤ) else 0 := by
    apply Finset.prod_congr rfl
    intro row _
    exact hfactor row
  rw [hprod]
  by_cases hproper : ∀ row : Fin code.right.length,
      EndpointColoursDiffer assignment (code.right.get row)
        (rightRow_length_two degrees (-1 : ℤ) code hcode row)
  · rw [ite_eq_left hproper]
    apply Finset.prod_eq_one
    intro row _
    exact ite_eq_left (by simpa only [List.get_eq_getElem] using hproper row)
  · rw [ite_eq_right hproper]
    push Not at hproper
    obtain ⟨row, hbad⟩ := hproper
    apply Finset.prod_eq_zero (Finset.mem_univ row)
    exact ite_eq_right (by simpa only [List.get_eq_getElem] using hbad)

end

end Undec.Core.Holant.Problem.Potts
