module

public import Undec.Core.Holant.Problem.PlanarPottsFramedGuardChainNumeric
public import Undec.Core.Holant.Complexity.Structured.PhysicalMonomialBudget
public import Mathlib.Tactic

/-!
# Source-paid cap for finite physical correction traces

The initial two map rows pay for the initial dart count; the list frame
pays for every five-pair route site. A prefix is a genuine planar map
with six new darts per completed route, so its table size is bounded
quadratically by the complete framed source packet.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.Potts

open Undec.Core.Holant.Problem
open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Complexity.TM2ThreadedListFold

local notation "N" => natBitEncoding
local notation "NL" => listBitEncoding N
local notation "Rows" => prodBitEncoding NL NL
local notation "Sites" => prodBitEncoding N N
local notation "GuardSites" => prodBitEncoding Sites (prodBitEncoding Sites Sites)
local notation "AnchorSites" => prodBitEncoding Sites Sites
local notation "SiteEncoding" => prodBitEncoding AnchorSites GuardSites
local notation "Source" => prodBitEncoding Rows (listBitEncoding SiteEncoding)

/-- Any certified planar Potts map has numeric table bit size quadratic
in its dart count. This estimate is shared by both correction folds. -/
theorem numericPottsTables_framedSize_le
    (input : PlanarPottsInput) :
    (Rows).size (numericPottsTables input) ≤
      6 * input.val.dartCount * (input.val.dartCount + 1) + 7 := by
  let n := input.val.dartCount
  have hrotation (value : ℕ)
      (hmem : value ∈ (numericPottsTables input).1) :
      (N).size value ≤ n := by
    obtain ⟨dart, rfl⟩ := List.mem_ofFn.mp hmem
    rw [natBitEncoding_size_eq_natSize]
    have hsize := natSize_le_self (input.val.rotation dart).val
    omega
  have hpairing (value : ℕ)
      (hmem : value ∈ (numericPottsTables input).2) :
      (N).size value ≤ n := by
    obtain ⟨dart, rfl⟩ := List.mem_ofFn.mp hmem
    rw [natBitEncoding_size_eq_natSize]
    have hsize := natSize_le_self (input.val.pairing dart).val
    omega
  have hr := listBitEncoding_size_le N
    (numericPottsTables input).1 n hrotation
  have hp := listBitEncoding_size_le N
    (numericPottsTables input).2 n hpairing
  simp only [numericPottsTables_rotation_length,
    numericPottsTables_pairing_length] at hr hp
  simpa only [prodBitEncoding_size] using
    (show 2 * (NL).size (numericPottsTables input).1 + 1 +
        (NL).size (numericPottsTables input).2 ≤
        6 * n * (n + 1) + 7 by nlinarith)

/-- Every actual prefix table fits a quadratic cap computed from the
complete framed source packet. The proof uses the checked intermediate
planar map, not a blanket size assertion for arbitrary malformed rows. -/
theorem FramedGuardChain.numericPrefix_size_le_source
    {input : PlanarPottsInput} {count : Nat}
    (chain : FramedGuardChain input count)
    (consumed remaining : List FramedGuardSitePacket)
    (hsplit : chain.sitePackets = consumed ++ remaining) :
    (Rows).size (stateAfter framedGuardNumericStepProgram.run
      (numericPottsTables input) consumed) ≤
      500 * ((Source).size
        (numericPottsTables input, chain.sitePackets) + 1) ^ 2 := by
  let s := (Source).size
    (numericPottsTables input, chain.sitePackets)
  have hsource : s =
      2 * (Rows).size (numericPottsTables input) + 1 +
        (listBitEncoding SiteEncoding).size chain.sitePackets := by
    simp only [s, prodBitEncoding_size]
  have hrows := length_le_listBitEncodingSize N
    (numericPottsTables input).1
  have hrowSize : (Rows).size (numericPottsTables input) =
      2 * (NL).size (numericPottsTables input).1 + 1 +
        (NL).size (numericPottsTables input).2 := by
    simp only [prodBitEncoding_size]
  have hn : input.val.dartCount ≤ s := by
    simp only [numericPottsTables_rotation_length] at hrows
    change input.val.dartCount ≤
      (NL).size (numericPottsTables input).1 at hrows
    omega
  have hentries := length_le_listBitEncodingSize
    SiteEncoding chain.sitePackets
  have hcount : count ≤ s := by
    rw [chain.sitePackets_length] at hentries
    omega
  obtain ⟨stage, hstageRows, hstageCount⟩ :=
    FramedGuardChain.numericPrefix_actual chain
      consumed remaining hsplit
  rw [hstageRows]
  have hsize := numericPottsTables_framedSize_le stage
  have hm : stage.val.dartCount ≤ 7 * s := by omega
  have hmul :
      stage.val.dartCount * (stage.val.dartCount + 1) ≤
        (7 * s) * (7 * s + 1) :=
    Nat.mul_le_mul hm (by omega)
  change (Rows).size (numericPottsTables stage) ≤ 500 * (s + 1) ^ 2
  nlinarith

end Undec.Core.Holant.Problem.Potts
