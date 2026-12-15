module

public import Undec.Core.Holant.Problem.PlanarPottsRadialSourceOfficialWord

/-!
# Source-paid numeric tables of the joined radial map

The radial word writer factors through a physical table fold. Exposing
that fold lets a selected-edge series writer consume the joined map
without decoding the public alphabet word.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Bridge
open Undec.Core.Holant.Complexity.Structured

local notation "N" => natBitEncoding
local notation "U" => unaryNatBitEncoding
local notation "NL" => listBitEncoding N
local notation "Rows" => prodBitEncoding NL NL
local notation "Source" =>
  prodBitEncoding pottsInputBitEncoding U

/-- Standard-TM2 table writer for the compact joined radial map. -/
noncomputable def radialSourceJoinedTablesProgram :
    Program (PlanarPottsInput × ℕ) (List ℕ × List ℕ)
      Source Rows :=
  Potts.vertexCornerListCappedTablesProgram.comp
    ((radialRepeatedTileTablesProgram.comp
      radialSourceTileParametersProgram).fanout
        radialSourceLeafPairNumbersProgram)

@[simp] theorem radialSourceJoinedTablesProgram_run
    (source : PlanarPottsInput) (k : ℕ) :
    radialSourceJoinedTablesProgram.run (source, k) =
      Potts.vertexCornerListCappedTablesProgram.run
        (radialRepeatedTileTablesProgram.run
          (k, source.val.edgeCount),
          radialSourceLeafPairNumbersProgram.run (source, k)) := by
  simp [radialSourceJoinedTablesProgram]

/-- Positive width yields exactly the rotation and pairing rows of
the certified compact joined map. -/
theorem radialSourceJoinedTablesProgram_correct
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k) :
    radialSourceJoinedTablesProgram.run (source, k) =
      Potts.rawPottsTables
        (radialSourceJoinedMap source.val source.property.1 k hk) := by
  rw [radialSourceJoinedTablesProgram_run,
    radialSourceLeafPairNumbersProgram_correct source k hk]
  exact radialSourceJoinedMap_tablesProgram_correct
    source.val source.property.1 k hk

end Undec.Core.Holant.Problem
