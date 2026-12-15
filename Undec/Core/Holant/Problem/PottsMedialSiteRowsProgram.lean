module

public import Undec.Core.Holant.Problem.PottsMedialSiteBlockProgram
public import Undec.Core.Holant.Complexity.Structured.FramedListAppend

/-!
# Source-paid list of medial site rows

Four fixed-width blocks form one site row. The canonical source-table
scan lists each smaller paired dart once and applies that row printer
in the exact increasing order of the semantic raw code.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.PottsMedial

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Bridge
open Undec.Core.Holant.Complexity.Structured

local notation "N" => natBitEncoding
local notation "NL" => listBitEncoding N
local notation "Source" => pottsInputBitEncoding
local notation "Site" => prodBitEncoding Source N

/-- Print the four cyclic blocks of one numeric medial site. -/
noncomputable def numericSitePortsProgram (u : ℕ) :
    Program (PlanarPottsInput × ℕ) (List ℕ)
      Site NL := by
  let own := numericSiteBlockProgram u false false 0
  let next := numericSiteBlockProgram u false true 1
  let pairedOwn := numericSiteBlockProgram u true false 0
  let pairedNext := numericSiteBlockProgram u true true 1
  let first := (appendFramedList N).comp (own.fanout next)
  let second := (appendFramedList N).comp
    (pairedOwn.fanout pairedNext)
  let all := (appendFramedList N).comp
    (first.fanout second)
  exact all.transport
    (fun entry =>
      numericSitePorts (Potts.numericPottsTables entry.1)
        u entry.2)
    (by
      intro entry
      rcases entry with ⟨source, dart⟩
      simp [all, first, second, own, next,
        pairedOwn, pairedNext, numericSitePorts,
        List.append_assoc]
      simp only [numericSiteBlockProgram_run]
      simp)

@[simp] theorem numericSitePortsProgram_run
    (u : ℕ) (source : PlanarPottsInput)
    (dart : ℕ) :
    (numericSitePortsProgram u).run (source, dart) =
      numericSitePorts (Potts.numericPottsTables source)
        u dart := rfl

/-- Source-paid row with the fixed actual site signature label. -/
noncomputable def numericSiteRowProgram
    (u siteLabel : ℕ) :
    Program (PlanarPottsInput × ℕ) NumericRow
      Site numericRowBitEncoding := by
  let labelled := (constant Site N siteLabel).fanout
    (numericSitePortsProgram u)
  exact labelled.transport
    (fun entry =>
      numericSiteRow (Potts.numericPottsTables entry.1)
        u siteLabel entry.2)
    (by intro entry; rfl)

@[simp] theorem numericSiteRowProgram_run
    (u siteLabel : ℕ) (source : PlanarPottsInput)
    (dart : ℕ) :
    (numericSiteRowProgram u siteLabel).run
        (source, dart) =
      numericSiteRow (Potts.numericPottsTables source)
        u siteLabel dart := rfl

/-- Standard-TM2 writer for all medial site rows, in sorted
smaller-dart order. -/
noncomputable def numericSiteRowsProgram
    (u siteLabel : ℕ) :
    Program PlanarPottsInput (List NumericRow)
      Source (listBitEncoding numericRowBitEncoding) :=
  (retainedWordRow (numericSiteRowProgram u siteLabel)).comp
    ((Program.identity Source).fanout
      pottsCanonicalEdgeDartsProgram)

theorem numericSiteRowsProgram_run
    (u siteLabel : ℕ) (input : PlanarPottsInput) :
    (numericSiteRowsProgram u siteLabel).run input =
      (numericSiteDarts (Potts.numericPottsTables input)).map
        (numericSiteRow (Potts.numericPottsTables input)
          u siteLabel) := by
  have hscan :
      pottsCanonicalEdgeDartsProgram.run input =
        numericSiteDarts (Potts.numericPottsTables input) := by
    rw [pottsCanonicalEdgeDartsProgram_correct,
      numericSiteDarts_eq_scan]
  simp [numericSiteRowsProgram, hscan]

theorem numericSiteRowsProgram_polytime
    (u siteLabel : ℕ) :
    Undec.Core.Holant.Complexity.PolytimeComputable
      Source (listBitEncoding numericRowBitEncoding)
      (numericSiteRowsProgram u siteLabel).run :=
  (numericSiteRowsProgram u siteLabel).polytime

end Undec.Core.Holant.Problem.PottsMedial
