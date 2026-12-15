module

public import Undec.Core.Holant.Problem.PlanarPottsRadialE5SiteScheduleProgram
public import Undec.Core.Holant.Problem.PlanarPottsRadialSourceTablesProgram
public import Undec.Core.Holant.Problem.PlanarPottsRadialE5Input
public import Undec.Core.Holant.Problem.PlanarPottsSeriesSelectiveWordProgram

/-!
# Source-paid official red-subdivided radial word

The compact radial table writer and explicit red-site schedule feed
the selected series writer. The resulting standard-TM2 program prints
the official word of the certified red-subdivided radial input.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Bridge
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured

local notation "U" => unaryNatBitEncoding
local notation "Source" =>
  prodBitEncoding pottsInputBitEncoding U

/-- Standard-TM2 official query-word writer for the E5 radial map. -/
noncomputable def radialSourceE5WordProgram :
    Program (PlanarPottsInput × ℕ) (List Alphabet)
      Source alphabetWordBitEncoding :=
  Potts.selectiveSeriesWordProgram.comp
    (radialSourceJoinedTablesProgram.fanout
      radialSourceE5SitesProgram)

theorem radialSourceE5WordProgram_correct
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k) :
    radialSourceE5WordProgram.run (source, k) =
      encodePlanarPottsInput (radialSourceE5Input source k hk) := by
  simp only [radialSourceE5WordProgram, Program.comp_run,
    Program.fanout_run,
    radialSourceJoinedTablesProgram_correct source k hk,
    radialSourceE5SitesProgram_correct source k hk]
  have hbase :
      Potts.rawPottsTables
          (radialSourceJoinedMap source.val source.property.1 k hk) =
        Potts.numericPottsTables
          (radialSourceJoinedPlaneInput source k hk) := rfl
  rw [hbase]
  simpa only [radialSourceE5Input, radialSourceJoinedPlaneInput,
    radialSourceJoinedRedSubdivisionInput,
    radialSourceJoinedRedSubdivisionState] using
    Potts.selectiveSeriesWordProgram_correct
      (radialSourceJoinedPlaneInput source k hk)
      (radialSourceJoinedRedSubdivisionSites source.val
        source.property.1 k hk
        (pottsE5RedPathLength k source.val.edgeCount - 1))

/-- The composed physical writer has a standard-TM2 polynomial-time
certificate. -/
theorem radialSourceE5WordProgram_polytime :
    PolytimeComputable Source alphabetWordBitEncoding
      radialSourceE5WordProgram.run :=
  radialSourceE5WordProgram.polytime

theorem radialSourceE5WordProgram_outputSize :
    PolynomialOutputSize Source alphabetWordBitEncoding
      radialSourceE5WordProgram.run :=
  radialSourceE5WordProgram.outputSize

end Undec.Core.Holant.Problem
