module

public import Undec.Core.Holant.Complexity.Structured.CappedThreadStep

/-!
# Total costed list fold with a unary payload-size cap

The generic capped client has a proved all-input linear prefix
envelope. Hence the standard-TM2 threaded-list host is unconditional.
On inputs whose ordinary fold states all fit the supplied unary cap,
the reset branch never fires and the result is the exact ordinary
fold value.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.Structured

open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.TM2ThreadedListFold

noncomputable def cappedThreadFold
    {State Entry : Type}
    (stateEncoding : BitEncoding State)
    (entryEncoding : BitEncoding Entry)
    (client : Program (State × Entry) State
      (prodBitEncoding stateEncoding entryEncoding)
      stateEncoding)
    (reset : State) :
    Program ((ℕ × State) × List Entry) (ℕ × State)
      (inputEncoding
        (cappedThreadStateEncoding stateEncoding)
        entryEncoding)
      (cappedThreadStateEncoding stateEncoding) :=
  threadedListFold
    (cappedThreadStateEncoding stateEncoding)
    entryEncoding
    (cappedThreadStep stateEncoding entryEncoding client reset)
    (16 + stateEncoding.size reset) 1
    (cappedThreadStep_prefixBound stateEncoding entryEncoding
      client reset)

@[simp] theorem cappedThreadFold_run
    {State Entry : Type}
    (stateEncoding : BitEncoding State)
    (entryEncoding : BitEncoding Entry)
    (client : Program (State × Entry) State
      (prodBitEncoding stateEncoding entryEncoding)
      stateEncoding)
    (reset initial : State)
    (cap : ℕ) (entries : List Entry) :
    (cappedThreadFold stateEncoding entryEncoding client
      reset).run ((cap, initial), entries) =
      foldWords
        (cappedThreadStep stateEncoding entryEncoding client
          reset).run ((cap, initial), entries) :=
  rfl

/-- Actual ordinary prefixes may use a mathematical bound rather
than an all-input bound: the capped physical host handles malformed
inputs uniformly, while this premise proves exactness for the
particular displayed list. -/
theorem cappedThreadFold_run_of_prefixBound
    {State Entry : Type}
    (stateEncoding : BitEncoding State)
    (entryEncoding : BitEncoding Entry)
    (client : Program (State × Entry) State
      (prodBitEncoding stateEncoding entryEncoding)
      stateEncoding)
    (reset initial : State)
    (cap : ℕ) (entries : List Entry)
    (hprefix : ∀ consumed remaining,
      entries = consumed ++ remaining →
      stateEncoding.size
        (stateAfter client.run initial consumed) ≤ cap) :
    (cappedThreadFold stateEncoding entryEncoding client
      reset).run ((cap, initial), entries) =
      (cap, foldWords client.run (initial, entries)) := by
  rw [cappedThreadFold_run]
  induction entries generalizing initial with
  | nil => rfl
  | cons entry entries ih =>
      let next := client.run (initial, entry)
      have hnext : stateEncoding.size next ≤ cap := by
        have h := hprefix [entry] entries (by simp)
        simpa [next, stateAfter] using h
      have htail : ∀ consumed remaining,
          entries = consumed ++ remaining →
          stateEncoding.size
            (stateAfter client.run next consumed) ≤ cap := by
        intro consumed remaining hsplit
        have h := hprefix (entry :: consumed) remaining
          (by simp [hsplit])
        simpa [next, stateAfter] using h
      change
        foldWords
          (cappedThreadStep stateEncoding entryEncoding client
            reset).run
          ((cappedThreadStep stateEncoding entryEncoding client
            reset).run ((cap, initial), entry), entries) =
          (cap, foldWords client.run (next, entries))
      rw [cappedThreadStep_run]
      have hnot : ¬ cap < stateEncoding.size next :=
        Nat.not_lt.mpr hnext
      change foldWords
        (cappedThreadStep stateEncoding entryEncoding client
          reset).run
        ((cap,
          if cap < stateEncoding.size next then reset else next),
         entries) = _
      rw [ite_eq_right hnot]
      exact ih next htail

end Undec.Core.Holant.Complexity.Structured
