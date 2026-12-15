module

public import Undec.Core.Holant.Problem.PottsMedialTurnRowProgram
public import Undec.Core.Holant.Bridge.PottsCanonicalGraphEdgeRepresentativesProgram
public import Undec.Core.Holant.Complexity.Structured.FramedListAppend
public import Undec.Core.Holant.Complexity.Structured.UnaryRange

/-!
# Source-paid numeric medial site rows

The smaller paired dart is read from the public pairing table. Four
fixed-width blocks are printed in cyclic order; the successor blocks
reverse the strand number. This is a standard-TM2 program for the
exact numeric site-row list.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.PottsMedial

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Bridge
open Undec.Core.Holant.Complexity.Structured

local notation "N" => natBitEncoding
local notation "NL" => listBitEncoding N
private abbrev NN := prodBitEncoding N N
private abbrev Tables := prodBitEncoding NL NL
local notation "Source" => pottsInputBitEncoding
local notation "Site" => prodBitEncoding Source N
local notation "SiteEntry" => prodBitEncoding Site N

private noncomputable def siteEntrySource :
    Program ((PlanarPottsInput × ℕ) × ℕ)
      PlanarPottsInput SiteEntry Source :=
  (projectFirst Source N).comp (projectFirst Site N)

private noncomputable def siteEntryDart :
    Program ((PlanarPottsInput × ℕ) × ℕ)
      ℕ SiteEntry N :=
  (projectSecond Source N).comp (projectFirst Site N)

private noncomputable def siteEntryStrand :
    Program ((PlanarPottsInput × ℕ) × ℕ)
      ℕ SiteEntry N :=
  projectSecond Site N

private noncomputable def siteEntryTables :
    Program ((PlanarPottsInput × ℕ) × ℕ)
      (List ℕ × List ℕ) SiteEntry Tables :=
  pottsBitizedSourceTablesProgram.comp siteEntrySource

private noncomputable def siteEntryPaired :
    Program ((PlanarPottsInput × ℕ) × ℕ)
      ℕ SiteEntry N :=
  Potts.numericEntryPairedProgram.comp
    (siteEntryTables.fanout
      (siteEntryDart.fanout (constant SiteEntry N 0)))

/-- Source-paid successor-block strand reversal. -/
@[no_expose]
noncomputable def numericReversedStrandProgram (u : ℕ) :
    Program ((PlanarPottsInput × ℕ) × ℕ)
      ℕ SiteEntry N := by
  let raw := subtractSucc.comp
    ((constant SiteEntry N u).fanout siteEntryStrand)
  exact raw.transport
    (fun entry => numericReversedStrand u entry.2)
    (by
      intro entry
      rcases entry with ⟨⟨source, dart⟩, index⟩
      simp [raw, numericReversedStrand, siteEntryStrand]
      omega)

@[simp] theorem numericReversedStrandProgram_run
    (u : ℕ) (source : PlanarPottsInput)
    (dart index : ℕ) :
    (numericReversedStrandProgram u).run
        ((source, dart), index) =
      numericReversedStrand u index := by
  simp only [numericReversedStrandProgram, Program.transport_run]

/-- One source-paid edge number in an own or successor site block. -/
@[no_expose]
noncomputable def numericSiteBlockPortProgram
    (u : ℕ) (paired reverse : Bool) (role : ℕ) :
    Program ((PlanarPottsInput × ℕ) × ℕ)
      ℕ SiteEntry N := by
  let chosenDart :=
    if paired then siteEntryPaired else siteEntryDart
  let chosenStrand :=
    if reverse then numericReversedStrandProgram u
      else siteEntryStrand
  let packed := chosenDart.fanout
    ((constant SiteEntry N role).fanout chosenStrand)
  exact ((numericCableEdgeProgram u).comp packed).transport
    (fun entry =>
      numericCableEdge u
        (if paired then
          Potts.numericPairedDart
            (Potts.numericPottsTables entry.1.1)
            entry.1.2
         else entry.1.2)
        role
        (if reverse then numericReversedStrand u entry.2
         else entry.2))
    (by
      intro entry
      rcases entry with ⟨⟨source, dart⟩, index⟩
      cases paired <;> cases reverse <;>
        simp [chosenDart, chosenStrand, packed,
          siteEntryPaired, siteEntryTables,
          siteEntrySource, siteEntryDart, siteEntryStrand,
          Potts.numericEntryPairedProgram_run])

@[simp] theorem numericSiteBlockPortProgram_run
    (u : ℕ) (paired reverse : Bool) (role : ℕ)
    (source : PlanarPottsInput) (dart index : ℕ) :
    (numericSiteBlockPortProgram u paired reverse role).run
        ((source, dart), index) =
      numericCableEdge u
        (if paired then
          Potts.numericPairedDart
            (Potts.numericPottsTables source) dart
         else dart)
        role
        (if reverse then numericReversedStrand u index
         else index) := by
  simp only [numericSiteBlockPortProgram, Program.transport_run]

/-- Print one fixed-width block of a medial site. -/
noncomputable def numericSiteBlockProgram
    (u : ℕ) (paired reverse : Bool) (role : ℕ) :
    Program (PlanarPottsInput × ℕ) (List ℕ)
      Site NL :=
  (retainedWordRow
    (numericSiteBlockPortProgram u paired reverse role)).comp
      ((Program.identity Site).fanout
        (constant Site NL (List.range u)))

theorem numericSiteBlockProgram_run
    (u : ℕ) (paired reverse : Bool) (role : ℕ)
    (source : PlanarPottsInput) (dart : ℕ) :
    (numericSiteBlockProgram u paired reverse role).run
        (source, dart) =
      (List.range u).map fun index =>
        numericCableEdge u
          (if paired then
            Potts.numericPairedDart
              (Potts.numericPottsTables source) dart
           else dart)
          role
          (if reverse then numericReversedStrand u index
           else index) := by
  simp [numericSiteBlockProgram]

end Undec.Core.Holant.Problem.PottsMedial
