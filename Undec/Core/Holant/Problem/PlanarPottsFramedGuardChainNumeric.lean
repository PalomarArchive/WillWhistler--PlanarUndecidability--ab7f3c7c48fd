module

public import Undec.Core.Holant.Problem.PlanarPottsFramedGuardChain
public import Undec.Core.Holant.Problem.PlanarPottsFramedThreeGuardTablesProgram
public import Undec.Core.Holant.Complexity.Structured.CappedThreadFold

/-!
# Numeric trace of a finite physical correction chain

Each site row names the actual two anchor pairs and three guard pairs
in the evolving map. The exact fold theorem relates those public
numbers to the certified physical output, before applying a size cap.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Problem.Potts

namespace FramedGuardChain

/-- The source-visible list of five-pair site packets supplied by a
certified physical correction chain. -/
noncomputable def sitePackets : {input : PlanarPottsInput} →
    {count : Nat} → FramedGuardChain input count →
    List FramedGuardSitePacket
  | _, _, .nil _ => []
  | _, _, .cons route tail => framedGuardSites route :: tail.sitePackets

theorem sitePackets_length :
    {input : PlanarPottsInput} → {count : Nat} →
    (chain : FramedGuardChain input count) →
    chain.sitePackets.length = count
  | _, _, .nil _ => rfl
  | _, _, .cons _ tail => by
      simp [sitePackets, tail.sitePackets_length]

end FramedGuardChain

end Undec.Core.Holant.Problem

namespace Undec.Core.Holant.Problem.Potts

open Undec.Core.Holant.Problem
open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Complexity.TM2ThreadedListFold

set_option maxHeartbeats 1000000

local notation "N" => natBitEncoding
local notation "NL" => listBitEncoding N
local notation "Rows" => prodBitEncoding NL NL
local notation "Sites" => prodBitEncoding N N
local notation "GuardSites" => prodBitEncoding Sites (prodBitEncoding Sites Sites)
local notation "AnchorSites" => prodBitEncoding Sites Sites
local notation "SiteEncoding" => prodBitEncoding AnchorSites GuardSites

/-- One site packet updates the pair of numeric map tables in
standard-TM2, with the order expected by a threaded list fold. -/
noncomputable def framedGuardNumericStepProgram :
    Program ((List ℕ × List ℕ) × FramedGuardSitePacket)
      (List ℕ × List ℕ)
      (prodBitEncoding Rows SiteEncoding) Rows :=
  framedThreeGuardTables.comp (swapProduct Rows SiteEncoding)

@[simp] theorem framedGuardNumericStepProgram_run
    (tables : List ℕ × List ℕ)
    (sites : FramedGuardSitePacket) :
    framedGuardNumericStepProgram.run (tables, sites) =
      framedThreeGuardTables.run (sites, tables) := rfl

/-- Every physical correction chain is exactly the ordinary numeric
fold of its source-visible site packets. -/
theorem FramedGuardChain.numericFold_correct
    {input : PlanarPottsInput} {count : Nat}
    (chain : FramedGuardChain input count) :
    stateAfter framedGuardNumericStepProgram.run
      (numericPottsTables input) chain.sitePackets =
        numericPottsTables chain.output := by
  induction chain with
  | nil input => rfl
  | cons route tail ih =>
      simp only [FramedGuardChain.sitePackets, stateAfter,
        List.foldl_cons]
      rw [framedGuardNumericStepProgram_run,
        framedThreeGuardTables_correct route]
      simpa only [stateAfter, FramedGuardChain.output] using ih

/-- Every numeric prefix of a certified site list is the tables of
the corresponding intermediate planar map. This is the key invariant
for bounding the source-paid capped fold. -/
theorem FramedGuardChain.numericPrefix_actual
    {input : PlanarPottsInput} {count : Nat}
    (chain : FramedGuardChain input count)
    (consumed remaining : List FramedGuardSitePacket)
    (hsplit : chain.sitePackets = consumed ++ remaining) :
    ∃ stage : PlanarPottsInput,
      stateAfter framedGuardNumericStepProgram.run
        (numericPottsTables input) consumed =
          numericPottsTables stage ∧
      stage.val.dartCount ≤ input.val.dartCount + 6 * count := by
  induction chain generalizing consumed remaining with
  | nil input =>
      have hnil : consumed = [] := by
        have h := congrArg List.length hsplit
        simp only [FramedGuardChain.sitePackets, List.length_nil,
          List.length_append] at h
        exact List.length_eq_zero_iff.mp (by omega)
      subst consumed
      exact ⟨input, rfl, by omega⟩
  | cons route tail ih =>
      cases consumed with
      | nil =>
          exact ⟨_, rfl, by omega⟩
      | cons head rest =>
          have hhead : head = framedGuardSites route := by
            have h := congrArg List.head? hsplit
            simpa [FramedGuardChain.sitePackets] using h.symm
          have htail : tail.sitePackets = rest ++ remaining := by
            simpa [FramedGuardChain.sitePackets, hhead] using hsplit
          obtain ⟨stage, hrows, hsize⟩ := ih rest remaining htail
          refine ⟨stage, ?_, ?_⟩
          · rw [hhead]
            simp only [stateAfter, List.foldl_cons]
            rw [framedGuardNumericStepProgram_run,
              framedThreeGuardTables_correct route]
            simpa only [stateAfter] using hrows
          · have hroute := route.output_dartCount
            omega

end Undec.Core.Holant.Problem.Potts
