module

public import Undec.Core.Holant.Bridge.PottsCanonicalGraphEdgeRowsProgram
public import Undec.Core.Holant.Complexity.Structured.FixedProgramList
public import Undec.Core.Holant.Complexity.Structured.UnaryBoundedConversion
public import Undec.Core.Holant.Complexity.Structured.OfPolytime

/-!
# Source-paid public graph code for a Potts map

The canonical vertex-root row pays for the graph's unary vertex
count. The source-paid edge row pays for every binary graph constraint.
The writer is total as a raw program and returns a checked public
graph on certified planar Potts inputs.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Problem
open Undec.Core.Holant.Problem.CSP
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured

local notation "N" => natBitEncoding
local notation "NN" => prodBitEncoding N N
local notation "C" => RawConstraint.bitEncoding
local notation "CL" => listBitEncoding C
local notation "F" => prodBitEncoding unaryNatBitEncoding CL

/-- One numeric edge row as a binary graph constraint. -/
def pottsCanonicalGraphConstraint (edge : ℕ × ℕ) : RawConstraint :=
  { label := 0, scope := [edge.1, edge.2] }

/-- The standard TM2 that writes one binary graph constraint. -/
noncomputable def pottsCanonicalGraphConstraintProgram :
    Program (ℕ × ℕ) RawConstraint NN C := by
  let first : Program _ _ NN N := projectFirst N N
  let second : Program _ _ NN N := projectSecond N N
  let scopes : Program _ _ NN (listBitEncoding N) :=
    listFixedPrograms NN N [first, second]
  let fields := (constant NN N 0).fanout scopes
  let fieldEncoding := prodBitEncoding N (listBitEncoding N)
  refine {
    run := pottsCanonicalGraphConstraint
    outputSize := ?_
    polytime := ?_
  }
  · apply PolynomialOutputSize.transport_encoding
      (inputMap := id)
      (function := pottsCanonicalGraphConstraint)
      (raw := fields.outputSize)
    · intro _; rfl
    · intro edge
      change fieldEncoding.encode (fields.run edge) =
        (C).encode (pottsCanonicalGraphConstraint edge)
      simp [fields, scopes, first, second,
        pottsCanonicalGraphConstraint]
      rfl
  · apply PolytimeComputable.transport_encoding
      (inputMap := id)
      (function := pottsCanonicalGraphConstraint)
      (raw := fields.polytime)
    · intro _; rfl
    · intro edge
      change fieldEncoding.encode (fields.run edge) =
        (C).encode (pottsCanonicalGraphConstraint edge)
      simp [fields, scopes, first, second,
        pottsCanonicalGraphConstraint]
      rfl

@[simp] theorem pottsCanonicalGraphConstraintProgram_run
    (edge : ℕ × ℕ) :
    pottsCanonicalGraphConstraintProgram.run edge =
      pottsCanonicalGraphConstraint edge := rfl

/-- Raw graph code made from the public, source-paid vertex roots
and the selected ordered edge rows. -/
noncomputable def pottsCanonicalGraphRawCode
    (input : PlanarPottsInput) : RawInstance :=
  { variableCount :=
      (pottsSourceVertexRepresentativesProgram.run input).length
    constraints :=
      (pottsCanonicalGraphEdgeRowsProgram.run input).map
        pottsCanonicalGraphConstraint }

/-- Standard TM2 for the complete raw graph code. -/
noncomputable def pottsCanonicalGraphRawCodeProgram :
    Program PlanarPottsInput RawInstance
      pottsInputBitEncoding RawInstance.complexityBitEncoding := by
  let count : Program _ _ pottsInputBitEncoding
      unaryNatBitEncoding :=
    (framedListLengthUnary N).comp
      pottsSourceVertexRepresentativesProgram
  let constraints : Program _ _ pottsInputBitEncoding CL :=
    (mapFramedList pottsCanonicalGraphConstraintProgram).comp
      pottsCanonicalGraphEdgeRowsProgram
  let fields := count.fanout constraints
  refine {
    run := pottsCanonicalGraphRawCode
    outputSize := ?_
    polytime := ?_
  }
  · apply PolynomialOutputSize.transport_encoding
      (inputMap := id)
      (function := pottsCanonicalGraphRawCode)
      (raw := fields.outputSize)
    · intro _; rfl
    · intro input
      change (F).encode (fields.run input) =
        RawInstance.complexityBitEncoding.encode
          (pottsCanonicalGraphRawCode input)
      simp [fields, count, constraints,
        pottsCanonicalGraphRawCode]
      rfl
  · apply PolytimeComputable.transport_encoding
      (inputMap := id)
      (function := pottsCanonicalGraphRawCode)
      (raw := fields.polytime)
    · intro _; rfl
    · intro input
      change (F).encode (fields.run input) =
        RawInstance.complexityBitEncoding.encode
          (pottsCanonicalGraphRawCode input)
      simp [fields, count, constraints,
        pottsCanonicalGraphRawCode]
      rfl

@[simp] theorem pottsCanonicalGraphRawCodeProgram_run
    (input : PlanarPottsInput) :
    pottsCanonicalGraphRawCodeProgram.run input =
      pottsCanonicalGraphRawCode input := rfl

theorem pottsCanonicalGraphVertexCount_eq
    (input : PlanarPottsInput) :
    (pottsSourceVertexRepresentativesProgram.run input).length =
      planarPottsCanonicalVertexCount input := by
  rw [pottsSourceVertexRepresentativesProgram_certificate]
  simp [planarPottsCanonicalVertexCount]

/-- Every printed endpoint is below the declared vertex count. -/
theorem pottsCanonicalGraphEdgeRowsProgram_bounded
    (input : PlanarPottsInput)
    (edge : ℕ × ℕ)
    (hmem : edge ∈ pottsCanonicalGraphEdgeRowsProgram.run input) :
    edge.1 < (pottsSourceVertexRepresentativesProgram.run input).length ∧
      edge.2 < (pottsSourceVertexRepresentativesProgram.run input).length := by
  have hcanon : edge ∈
      (planarPottsCanonicalEdges input).map
        (fun pair => (pair.1.val, pair.2.val)) :=
    (pottsCanonicalGraphEdgeRowsProgram_perm_canonical input).mem_iff.mp hmem
  obtain ⟨bounded, _, rfl⟩ := List.mem_map.mp hcanon
  rw [pottsCanonicalGraphVertexCount_eq]
  exact ⟨bounded.1.isLt, bounded.2.isLt⟩

/-- The printed raw code has the exact one-binary-relation graph
format on every certified public map. -/
theorem pottsCanonicalGraphRawCode_wellFormed
    (input : PlanarPottsInput) :
    (pottsCanonicalGraphRawCode input).WellFormed
      GraphMatrix.binaryFamily := by
  constructor
  intro item hitem
  obtain ⟨edge, hedge, rfl⟩ := List.mem_map.mp hitem
  have hbound :=
    pottsCanonicalGraphEdgeRowsProgram_bounded input edge hedge
  refine ⟨by simp [GraphMatrix.binaryFamily,
      pottsCanonicalGraphConstraint],
    by simp [GraphMatrix.binaryFamily,
      pottsCanonicalGraphConstraint], ?_⟩
  intro value hvalue
  simp only [pottsCanonicalGraphConstraint, List.mem_cons,
    List.not_mem_nil, or_false] at hvalue
  rcases hvalue with hfirst | hsecond
  · subst value
    exact hbound.1
  · subst value
    exact hbound.2

/-- The checked public graph represented by the costed raw writer. -/
noncomputable def pottsCanonicalGraphCheckedCode
    (input : PlanarPottsInput) : GraphMatrix.Code :=
  ⟨pottsCanonicalGraphRawCode input,
    pottsCanonicalGraphRawCode_wellFormed input⟩

/-- The same standard TM2 writes the checked graph code, since its
validation proof carries no output bits. -/
noncomputable def pottsCanonicalGraphCheckedCodeProgram :
    Program PlanarPottsInput GraphMatrix.Code
      pottsInputBitEncoding GraphMatrix.bitEncoding := by
  let raw := pottsCanonicalGraphRawCodeProgram
  have hpoly : PolytimeComputable pottsInputBitEncoding
      GraphMatrix.bitEncoding pottsCanonicalGraphCheckedCode := by
    apply PolytimeComputable.transport_encoding
      (inputMap := id)
      (function := pottsCanonicalGraphCheckedCode)
      (raw := raw.polytime)
    · intro _; rfl
    · intro _; rfl
  exact Program.ofPolytime pottsInputBitEncoding
    GraphMatrix.bitEncoding pottsCanonicalGraphCheckedCode hpoly

@[simp] theorem pottsCanonicalGraphCheckedCodeProgram_run
    (input : PlanarPottsInput) :
    pottsCanonicalGraphCheckedCodeProgram.run input =
      pottsCanonicalGraphCheckedCode input := rfl

end Undec.Core.Holant.Bridge
