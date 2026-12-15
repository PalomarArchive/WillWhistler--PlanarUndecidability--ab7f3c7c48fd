module

public import Undec.Core.Holant.Problem.PlanarPottsMixedPortJoinNumeric
public import Undec.Core.Holant.Complexity.Structured.PhysicalMonomialBudget
public import Mathlib.Tactic

/-!
# Source-paid size of a mixed-join numeric fold

Mixed joins preserve the dart carrier even while a stage is
disconnected. Each stage therefore has two rows of the original length,
with every entry bounded by that length. The capped fold's bound is
computed from the physical framed input packet.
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
local notation "Source" => prodBitEncoding Rows (listBitEncoding Sites)

theorem rawPottsTables_fixed_framedSize_le
    (code : Undec.Core.Holant.Source.MapCode) :
    (Rows).size (rawPottsTables code) ≤
      6 * code.dartCount * (code.dartCount + 1) + 7 := by
  let n := code.dartCount
  have hrotation (value : ℕ)
      (hmem : value ∈ (rawPottsTables code).1) :
      (N).size value ≤ n := by
    obtain ⟨dart, rfl⟩ := List.mem_ofFn.mp hmem
    rw [natBitEncoding_size_eq_natSize]
    have hsize := natSize_le_self (code.rotation dart).val
    omega
  have hpairing (value : ℕ)
      (hmem : value ∈ (rawPottsTables code).2) :
      (N).size value ≤ n := by
    obtain ⟨dart, rfl⟩ := List.mem_ofFn.mp hmem
    rw [natBitEncoding_size_eq_natSize]
    have hsize := natSize_le_self (code.pairing dart).val
    omega
  have hr := listBitEncoding_size_le N
    (rawPottsTables code).1 n hrotation
  have hp := listBitEncoding_size_le N
    (rawPottsTables code).2 n hpairing
  have hrLen : (rawPottsTables code).1.length = n := by
    simp [rawPottsTables, n]
  have hpLen : (rawPottsTables code).2.length = n := by
    simp [rawPottsTables, n]
  rw [hrLen] at hr
  rw [hpLen] at hp
  simpa only [prodBitEncoding_size] using
    (show 2 * (NL).size (rawPottsTables code).1 + 1 +
        (NL).size (rawPottsTables code).2 ≤
        6 * n * (n + 1) + 7 by nlinarith)

theorem mixedPortTraceSites_eq_take
    {darts steps : ℕ}
    (trace : MixedPortJoinSequence darts steps)
    (count : ℕ) (hcount : count ≤ steps) :
    mixedPortTraceSites trace count hcount =
      (mixedPortTraceSites trace steps le_rfl).take count := by
  unfold mixedPortTraceSites
  rw [← Fin.ofFn_take_eq_take_ofFn hcount]
  congr 1

theorem mixedPortNumericFold_consumedPrefix
    {darts steps : ℕ}
    (trace : MixedPortJoinSequence darts steps)
    (consumed remaining : List (ℕ × ℕ))
    (hsplit : mixedPortTraceSites trace steps le_rfl =
      consumed ++ remaining) :
    stateAfter mixedPortNumericStepProgram.run
      (rawPottsTables (trace.stage 0).toCode) consumed =
      rawPottsTables (trace.stage consumed.length).toCode := by
  have hcount : consumed.length ≤ steps := by
    have hlen := congrArg List.length hsplit
    simp [mixedPortTraceSites] at hlen
    omega
  have htake : consumed =
      (mixedPortTraceSites trace steps le_rfl).take
        consumed.length := by
    rw [hsplit]
    simp
  have hconsumed : consumed =
      mixedPortTraceSites trace consumed.length hcount :=
    htake.trans (mixedPortTraceSites_eq_take trace _ hcount).symm
  rw [hconsumed]
  change (mixedPortTraceSites trace consumed.length hcount).foldl
      (fun tables sites =>
        mixedPortNumericStepProgram.run (tables, sites))
      (rawPottsTables (trace.stage 0).toCode) = _
  simpa [mixedPortTraceSites] using
    mixedPortNumericFold_prefix trace consumed.length hcount

/-- The input-framed quadratic cap covers every certified prefix,
including those whose underlying map has several components. -/
theorem mixedPortNumericFold_prefixSize_le_source
    {darts steps : ℕ}
    (trace : MixedPortJoinSequence darts steps)
    (consumed remaining : List (ℕ × ℕ))
    (hsplit : mixedPortTraceSites trace steps le_rfl =
      consumed ++ remaining) :
    (Rows).size
        (stateAfter mixedPortNumericStepProgram.run
          (rawPottsTables (trace.stage 0).toCode) consumed) ≤
      100 *
        ((Source).size
          (rawPottsTables (trace.stage 0).toCode,
            mixedPortTraceSites trace steps le_rfl) + 1) ^ 2 := by
  let s := (Source).size
    (rawPottsTables (trace.stage 0).toCode,
      mixedPortTraceSites trace steps le_rfl)
  have hrows := length_le_listBitEncodingSize N
    (rawPottsTables (trace.stage 0).toCode).1
  have hsource : s =
      2 * (Rows).size (rawPottsTables (trace.stage 0).toCode) + 1 +
        (listBitEncoding Sites).size
          (mixedPortTraceSites trace steps le_rfl) := by
    simp only [s, prodBitEncoding_size]
  have hrowSize : (Rows).size
      (rawPottsTables (trace.stage 0).toCode) =
      2 * (NL).size (rawPottsTables (trace.stage 0).toCode).1 + 1 +
        (NL).size (rawPottsTables (trace.stage 0).toCode).2 := by
    simp only [prodBitEncoding_size]
  have hn : darts ≤ s := by
    simp only [rawPottsTables, List.length_ofFn] at hrows
    change darts ≤ (NL).size
      (rawPottsTables (trace.stage 0).toCode).1 at hrows
    omega
  have hsize := rawPottsTables_fixed_framedSize_le
    (trace.stage consumed.length).toCode
  change (Rows).size (rawPottsTables
    (trace.stage consumed.length).toCode) ≤
      6 * darts * (darts + 1) + 7 at hsize
  rw [mixedPortNumericFold_consumedPrefix
    trace consumed remaining hsplit]
  change (Rows).size (rawPottsTables
      (trace.stage consumed.length).toCode) ≤ 100 * (s + 1) ^ 2
  have hmul : darts * (darts + 1) ≤
      s * (s + 1) := Nat.mul_le_mul hn (by omega)
  nlinarith

end Undec.Core.Holant.Problem.Potts
