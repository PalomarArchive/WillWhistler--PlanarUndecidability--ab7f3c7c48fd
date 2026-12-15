module

public import Undec.Core.Holant.Complexity.Structured.Definition
public import Undec.Core.Holant.Complexity.TM2.ThreadedListFold

/-!
# Structured threaded-list folds

This module registers the standard threaded framed-list host with the
proof-carrying structured-program interface.  A client program
`State × Entry → State` lifts to a complete fold once one monomial envelope
is proved for every prefix state of every public input.

The envelope is deliberately explicit.  Merely iterating a polynomial-time
client does not prevent exponential intermediate-state growth.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.Structured

open Undec.Core.Holant.Complexity.TM2ThreadedListFold

noncomputable section

/-- Lift one structured state update to a structured fold over a physically
framed list. -/
noncomputable def threadedListFold
    {State Entry : Type}
    (stateEncoding : BitEncoding State)
    (entryEncoding : BitEncoding Entry)
    (client :
      Program (State × Entry) State
        (stepInputEncoding stateEncoding entryEncoding)
        stateEncoding)
    (constant exponent : ℕ)
    (hstate :
      IntermediateStateSizeBound
        stateEncoding entryEncoding client.run
        (monomialMajorant constant exponent)) :
    Program (State × List Entry) State
      (inputEncoding stateEncoding entryEncoding)
      stateEncoding where
  run := foldWords client.run
  outputSize :=
    foldWords_polynomialOutputSize
      stateEncoding entryEncoding client.run
      constant exponent hstate
  polytime :=
    foldWords_polytime
      (Classical.choice client.polytime)
      (monomialMajorant constant exponent)
      hstate

@[simp]
theorem threadedListFold_run
    {State Entry : Type}
    (stateEncoding : BitEncoding State)
    (entryEncoding : BitEncoding Entry)
    (client :
      Program (State × Entry) State
        (stepInputEncoding stateEncoding entryEncoding)
        stateEncoding)
    (constant exponent : ℕ)
    (hstate :
      IntermediateStateSizeBound
        stateEncoding entryEncoding client.run
        (monomialMajorant constant exponent))
    (input : State × List Entry) :
    (threadedListFold
      stateEncoding entryEncoding client
      constant exponent hstate).run input =
      foldWords client.run input :=
  rfl

end

end Undec.Core.Holant.Complexity.Structured
