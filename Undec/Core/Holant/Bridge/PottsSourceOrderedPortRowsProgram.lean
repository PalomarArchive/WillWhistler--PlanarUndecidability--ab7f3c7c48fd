module

public import Undec.Core.Holant.Bridge.PottsSourceVertexRepresentativesProgram
public import Undec.Core.Holant.Bridge.PottsSourceInverseRotationProgram
public import Undec.Core.Holant.Bridge.PottsNumericOrderedPortRowProgram

/-!
# Source-paid ordered port rows of an official planar map

The public map word pays for its rotation table, its inverse table,
all canonical vertex seeds, and one bounded cyclic row per seed.
The output is a nested framed natural list. Its correspondence with
the `MapOrderedShapePresentation` permutation certificate requires a
separate orbit-list theorem; the physical writer and exact semantic
composition are established here.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Problem
open Undec.Core.Holant.Problem.Potts
open Undec.Core.Holant.Source
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured

local notation "N" => natBitEncoding
local notation "NL" => listBitEncoding N
local notation "NLL" => listBitEncoding NL

/-- Standard TM2 from an official public planar-map input to its
numeric ordered rotation-cycle rows. -/
noncomputable def pottsSourceOrderedPortRowsProgram :
    Program PlanarPottsInput (List (List ℕ))
      pottsInputBitEncoding NLL :=
  (retainedWordRow numericOrderedPortRow).comp
    (pottsSourceInverseRotationProgram.fanout
      pottsSourceVertexRepresentativesProgram)

theorem pottsSourceOrderedPortRowsProgram_run
    (input : PlanarPottsInput) :
    pottsSourceOrderedPortRowsProgram.run input =
      (pottsSourceVertexRepresentativesProgram.run input).map
        (fun seed => numericOrderedPortRow.run
          (pottsSourceInverseRotationProgram.run input, seed)) := by
  rfl

end Undec.Core.Holant.Bridge
