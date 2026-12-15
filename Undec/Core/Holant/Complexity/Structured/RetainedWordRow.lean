module

public import Undec.Core.Holant.Complexity.Structured.Definition
public import Undec.Core.Holant.Complexity.TM2.RetainedWordRow

/-!
# Structured retained-value row maps

This module registers the generic retained-value framed-row host with the
proof-carrying structured-program interface. An independently audited client
for

```text
Retained × Entry → Result
```

lifts to an order-preserving map over a complete framed entry list. The
retained payload is parsed once and remains unchanged across all client
calls.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.Structured

/-- Lift one structured retained-value/entry client to an order-preserving
map over a framed row. -/
noncomputable def retainedWordRow
    {Retained Entry Result : Type}
    {retainedEncoding : BitEncoding Retained}
    {entryEncoding : BitEncoding Entry}
    {resultEncoding : BitEncoding Result}
    (client :
      Program
        (Retained × Entry) Result
        (TM2RetainedWordRow.entryInputEncoding
          retainedEncoding entryEncoding)
        resultEncoding) :
    Program
      (Retained × List Entry) (List Result)
      (TM2RetainedWordRow.inputEncoding
        retainedEncoding entryEncoding)
      (TM2RetainedWordRow.outputEncoding
        resultEncoding) where
  run := TM2RetainedWordRow.mapWords client.run
  outputSize :=
    TM2RetainedWordRow.mapWords_polynomialOutputSize
      retainedEncoding entryEncoding resultEncoding
      client.run client.outputSize
  polytime :=
    TM2RetainedWordRow.mapWords_polytime
      (Classical.choice client.polytime)
      client.outputSize

@[simp]
theorem retainedWordRow_run
    {Retained Entry Result : Type}
    {retainedEncoding : BitEncoding Retained}
    {entryEncoding : BitEncoding Entry}
    {resultEncoding : BitEncoding Result}
    (client :
      Program
        (Retained × Entry) Result
        (TM2RetainedWordRow.entryInputEncoding
          retainedEncoding entryEncoding)
        resultEncoding)
    (retained : Retained)
    (entries : List Entry) :
    (retainedWordRow client).run (retained, entries) =
      entries.map fun entry =>
        client.run (retained, entry) :=
  rfl

end Undec.Core.Holant.Complexity.Structured
