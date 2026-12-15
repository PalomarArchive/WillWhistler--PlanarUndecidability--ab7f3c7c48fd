module

public import Undec.Core.Holant.Problem.PottsMedialEdgeCountProgram

/-!
# Assembly of source-paid medial numeric code

The edge count, sorted site rows, and dart-major equality turns are
assembled in the statement's numeric-code encoding. The site-list
printer is an explicit argument so its correctness equation remains
visible at the assembly boundary.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.PottsMedial

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Bridge
open Undec.Core.Holant.Complexity.Structured

local notation "NR" => numericRowBitEncoding
local notation "Source" => pottsInputBitEncoding

/-- Assemble a source-paid site-list program with the proved edge-count
and turn-list programs. -/
noncomputable def numericMedialSourceCodeProgram
    (u siteLabel turnLabel : ℕ)
    (siteRows : Program PlanarPottsInput (List NumericRow)
      Source (listBitEncoding NR))
    (siteRows_run : ∀ input : PlanarPottsInput,
      siteRows.run input =
        (numericSiteDarts (Potts.numericPottsTables input)).map
          (numericSiteRow (Potts.numericPottsTables input)
            u siteLabel)) :
    Program PlanarPottsInput NumericCode Source
      numericCodeBitEncoding := by
  let assembled := (numericMedialEdgeCountProgram u).fanout
    (siteRows.fanout (numericTurnRowsProgram u turnLabel))
  exact assembled.transport
    (fun input => numericMedialCode
      (Potts.numericPottsTables input) u siteLabel turnLabel)
    (by
      intro input
      simp [assembled, numericMedialCode,
        numericMedialEdgeCountProgram_run,
        numericTurnRowsProgram_run, siteRows_run,
        Potts.numericPottsTables])

theorem numericMedialSourceCodeProgram_run
    (u siteLabel turnLabel : ℕ)
    (siteRows : Program PlanarPottsInput (List NumericRow)
      Source (listBitEncoding NR))
    (siteRows_run : ∀ input : PlanarPottsInput,
      siteRows.run input =
        (numericSiteDarts (Potts.numericPottsTables input)).map
          (numericSiteRow (Potts.numericPottsTables input)
            u siteLabel))
    (input : PlanarPottsInput) :
    (numericMedialSourceCodeProgram u siteLabel turnLabel
      siteRows siteRows_run).run input =
        numericMedialCode (Potts.numericPottsTables input)
          u siteLabel turnLabel := rfl

end Undec.Core.Holant.Problem.PottsMedial
