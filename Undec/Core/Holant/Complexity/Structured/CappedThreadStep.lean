module

public import Undec.Core.Holant.Complexity.Structured.PhysicalEncodingSize
public import Undec.Core.Holant.Complexity.Structured.UnaryConversion
public import Undec.Core.Holant.Complexity.Structured.Natural
public import Undec.Core.Holant.Complexity.Structured.Conditional
public import Undec.Core.Holant.Complexity.Structured.ThreadedListFold
public import Mathlib.Tactic

/-!
# A generic physical size cap for threaded structured programs

A client may enlarge malformed states under repeated execution. This
wrapper carries a unary cap and resets the payload to a fixed value
whenever the complete encoded next payload exceeds it. The cap is
physically checked after each step. Consequently every prefix of the
wrapped fold has a uniform input-paid size bound, independent of the
number of entries and of the client's behavior on malformed input.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.Structured

open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.TM2ThreadedListFold

noncomputable def cappedThreadStateEncoding
    {State : Type} (stateEncoding : BitEncoding State) :
    BitEncoding (ℕ × State) :=
  prodBitEncoding unaryNatBitEncoding stateEncoding

/-- A costed one-step wrapper with a literal unary payload-size cap. -/
noncomputable def cappedThreadStep
    {State Entry : Type}
    (stateEncoding : BitEncoding State)
    (entryEncoding : BitEncoding Entry)
    (client : Program (State × Entry) State
      (prodBitEncoding stateEncoding entryEncoding)
      stateEncoding)
    (reset : State) :
    Program ((ℕ × State) × Entry) (ℕ × State)
      (prodBitEncoding (cappedThreadStateEncoding stateEncoding)
        entryEncoding)
      (cappedThreadStateEncoding stateEncoding) := by
  let C := cappedThreadStateEncoding stateEncoding
  let Input := prodBitEncoding C entryEncoding
  let old : Program _ _ Input C :=
    projectFirst C entryEncoding
  let entry : Program _ _ Input entryEncoding :=
    projectSecond C entryEncoding
  let cap : Program _ _ Input unaryNatBitEncoding :=
    (projectFirst unaryNatBitEncoding stateEncoding).comp old
  let current : Program _ _ Input stateEncoding :=
    (projectSecond unaryNatBitEncoding stateEncoding).comp old
  let next : Program _ _ Input stateEncoding :=
    client.comp (current.fanout entry)
  let size : Program _ _ Input unaryNatBitEncoding :=
    (physicalEncodingSizeUnary stateEncoding).comp next
  let tooLarge : Program _ _ Input boolBitEncoding :=
    lessThan.comp
      ((unaryToBinary.comp cap).fanout
        (unaryToBinary.comp size))
  let resetProgram : Program _ _ Input stateEncoding :=
    constant Input stateEncoding reset
  let selected : Program _ _ Input stateEncoding :=
    (selectByBool stateEncoding).comp
      (tooLarge.fanout (resetProgram.fanout next))
  exact cap.fanout selected

@[simp] theorem cappedThreadStep_run
    {State Entry : Type}
    (stateEncoding : BitEncoding State)
    (entryEncoding : BitEncoding Entry)
    (client : Program (State × Entry) State
      (prodBitEncoding stateEncoding entryEncoding)
      stateEncoding)
    (reset current : State)
    (cap : ℕ) (entry : Entry) :
    (cappedThreadStep stateEncoding entryEncoding client
      reset).run ((cap, current), entry) =
      (cap,
       if cap < stateEncoding.size (client.run (current, entry))
       then reset else client.run (current, entry)) := by
  simp [cappedThreadStep, cappedThreadStateEncoding]

private theorem cappedThreadStep_fold_cap
    {State Entry : Type}
    (stateEncoding : BitEncoding State)
    (entryEncoding : BitEncoding Entry)
    (client : Program (State × Entry) State
      (prodBitEncoding stateEncoding entryEncoding)
      stateEncoding)
    (reset current : State)
    (cap : ℕ) (entries : List Entry) :
    (stateAfter
      (cappedThreadStep stateEncoding entryEncoding client
        reset).run (cap, current) entries).1 = cap := by
  induction entries generalizing current with
  | nil => rfl
  | cons entry entries ih =>
      change (stateAfter
        (cappedThreadStep stateEncoding entryEncoding client
          reset).run
        ((cappedThreadStep stateEncoding entryEncoding client
          reset).run ((cap, current), entry)) entries).1 = cap
      rw [cappedThreadStep_run]
      exact ih _

private theorem cappedThreadStep_fold_payload_size
    {State Entry : Type}
    (stateEncoding : BitEncoding State)
    (entryEncoding : BitEncoding Entry)
    (client : Program (State × Entry) State
      (prodBitEncoding stateEncoding entryEncoding)
      stateEncoding)
    (reset current : State)
    (cap : ℕ) (entries : List Entry) :
    stateEncoding.size
        (stateAfter
          (cappedThreadStep stateEncoding entryEncoding client
            reset).run (cap, current) entries).2 ≤
      max (stateEncoding.size current)
        (max cap (stateEncoding.size reset)) := by
  induction entries generalizing current with
  | nil => simp [stateAfter]
  | cons entry entries ih =>
      let next := client.run (current, entry)
      let selected := if cap < stateEncoding.size next then
        reset else next
      have hselected :
          stateEncoding.size selected ≤
            max cap (stateEncoding.size reset) := by
        by_cases hlarge : cap < stateEncoding.size next
        · simp [selected, hlarge]
        · simp [selected, hlarge]
          omega
      have htail := ih selected
      change stateEncoding.size
        (stateAfter
          (cappedThreadStep stateEncoding entryEncoding client
            reset).run
          ((cappedThreadStep stateEncoding entryEncoding client
            reset).run ((cap, current), entry)) entries).2 ≤ _
      rw [cappedThreadStep_run]
      change stateEncoding.size
        (stateAfter
          (cappedThreadStep stateEncoding entryEncoding client
            reset).run (cap, selected) entries).2 ≤ _
      exact htail.trans (by omega)

/-- Uniform linear prefix-size bound for every arbitrary physical
input, including malformed states and entry lists. -/
theorem cappedThreadStep_prefixBound
    {State Entry : Type}
    (stateEncoding : BitEncoding State)
    (entryEncoding : BitEncoding Entry)
    (client : Program (State × Entry) State
      (prodBitEncoding stateEncoding entryEncoding)
      stateEncoding)
    (reset : State) :
    IntermediateStateSizeBound
      (cappedThreadStateEncoding stateEncoding)
      entryEncoding
      (cappedThreadStep stateEncoding entryEncoding client
        reset).run
      (monomialMajorant (16 + stateEncoding.size reset) 1) := by
  intro initial entries consumed remaining _
  rcases initial with ⟨cap, current⟩
  let publicBits :=
    (inputEncoding
      (cappedThreadStateEncoding stateEncoding)
      entryEncoding).size ((cap, current), entries)
  have hcap := cappedThreadStep_fold_cap
    stateEncoding entryEncoding client reset current cap consumed
  have hpayload := cappedThreadStep_fold_payload_size
    stateEncoding entryEncoding client reset current cap consumed
  have hunary : cap ≤ unaryNatBitEncoding.size cap :=
    value_le_unaryNatBitEncoding_size cap
  have hinitial : stateEncoding.size current ≤ publicBits := by
    simp only [publicBits, cappedThreadStateEncoding,
      prodBitEncoding_size]
    omega
  have hcapBits : unaryNatBitEncoding.size cap ≤ publicBits := by
    simp only [publicBits, cappedThreadStateEncoding,
      prodBitEncoding_size]
    omega
  have hsize :
      (cappedThreadStateEncoding stateEncoding).size
        (stateAfter
          (cappedThreadStep stateEncoding entryEncoding client
            reset).run (cap, current) consumed) =
      2 * unaryNatBitEncoding.size cap + 1 +
        stateEncoding.size
          (stateAfter
            (cappedThreadStep stateEncoding entryEncoding client
              reset).run (cap, current) consumed).2 := by
    simp [cappedThreadStateEncoding, hcap]
  rw [hsize]
  simp only [monomialMajorant_eval, pow_one]
  have hpublic : 1 ≤ publicBits := by
    simp only [publicBits, cappedThreadStateEncoding,
      prodBitEncoding_size]
    omega
  have hcapValue : cap ≤ publicBits := hunary.trans hcapBits
  have hpayloadBound :
      stateEncoding.size
        (stateAfter
          (cappedThreadStep stateEncoding entryEncoding client
            reset).run (cap, current) consumed).2 ≤
        publicBits + stateEncoding.size reset := by
    omega
  dsimp only [publicBits] at *
  nlinarith

end Undec.Core.Holant.Complexity.Structured
