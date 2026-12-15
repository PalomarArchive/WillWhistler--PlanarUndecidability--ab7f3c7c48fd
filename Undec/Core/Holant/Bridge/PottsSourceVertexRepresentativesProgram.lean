module

public import Undec.Core.Holant.Source.NumericMapVertexRepresentativesProgram
public import Undec.Core.Holant.Bridge.PottsBitizedSourceTablesProgram

/-!
# Source-paid vertex seeds from the official planar map word

This program composes the already checked public-word parser with a
framed rotation-orbit scan. It emits each vertex orbit's least dart
once. The later ordered-port constructor can grow one cyclic port row
from each seed; that row traversal remains a separate machine.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Problem
open Undec.Core.Holant.Problem.Potts
open Undec.Core.Holant.Source
open Undec.Core.Holant.Algorithm.Pfaffian
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured

local notation "N" => natBitEncoding
local notation "NL" => listBitEncoding N
private abbrev Rows := prodBitEncoding NL NL

/-- A standard TM2 reads the official map word and outputs all
canonical rotation-orbit starts as a framed natural list. -/
noncomputable def pottsSourceVertexRepresentativesProgram :
    Program PlanarPottsInput (List ℕ)
      pottsInputBitEncoding NL :=
  numericVertexRepresentatives.comp
    ((projectFirst NL NL).comp pottsBitizedSourceTablesProgram)

theorem pottsSourceVertexRepresentativesProgram_run
    (input : PlanarPottsInput) :
    pottsSourceVertexRepresentativesProgram.run input =
      numericVertexRepresentatives.run
        (numericSuccessorTable input.val.rotation) := by
  rfl

/-- The output is precisely the list of least numbered darts of the
source's rotation orbits. -/
theorem pottsSourceVertexRepresentativesProgram_correct
    (input : PlanarPottsInput) :
    pottsSourceVertexRepresentativesProgram.run input =
      ((List.finRange input.val.dartCount).filter
        (fun dart => decide
          (dart.val = (permutationOrbitId input.val.rotation dart).val))).map
            Fin.val := by
  rw [pottsSourceVertexRepresentativesProgram_run]
  exact numericVertexRepresentatives_mapCode input.val

/-- Every source dart has a representative in the emitted list. -/
theorem pottsSourceVertexRepresentativesProgram_covers
    (input : PlanarPottsInput) (dart : Fin input.val.dartCount) :
    (permutationOrbitId input.val.rotation dart).val ∈
      pottsSourceVertexRepresentativesProgram.run input := by
  rw [pottsSourceVertexRepresentativesProgram_run]
  exact vertexOrbitId_mem_numericVertexRepresentatives
    input.val dart input.property.1

theorem pottsSourceVertexRepresentativesProgram_nodup
    (input : PlanarPottsInput) :
    (pottsSourceVertexRepresentativesProgram.run input).Nodup := by
  rw [pottsSourceVertexRepresentativesProgram_run]
  exact numericVertexRepresentatives_nodup input.val

end Undec.Core.Holant.Bridge
