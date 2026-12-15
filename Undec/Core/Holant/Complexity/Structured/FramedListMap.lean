module

public import Undec.Core.Holant.Complexity.Structured.Constant
public import Undec.Core.Holant.Complexity.Structured.Product
public import Undec.Core.Holant.Complexity.Structured.RetainedWordRow

/-!
# Structured framed-list maps

An arbitrary proof-carrying entry program lifts to an order-preserving map
over a complete framed list.  The implementation visibly reuses the generic
retained-row host with a retained unit marker; the client projects away that
marker before running the supplied entry program.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.Structured

/-- Lift one structured entry program to an order-preserving framed-list
map. -/
noncomputable def mapFramedList
    {Entry Result : Type}
    {entryEncoding : BitEncoding Entry}
    {resultEncoding : BitEncoding Result}
    (client :
      Program Entry Result
        entryEncoding resultEncoding) :
    Program
      (List Entry) (List Result)
      (listBitEncoding entryEncoding)
      (listBitEncoding resultEncoding) := by
  let inputEncoding :=
    listBitEncoding entryEncoding
  let unitClient :
      Program
        (Unit × Entry) Result
        (prodBitEncoding unitBitEncoding entryEncoding)
        resultEncoding :=
    client.comp
      (projectSecond unitBitEncoding entryEncoding)
  exact
    ((retainedWordRow unitClient).comp
      (attachUnit inputEncoding)).transport
        (fun entries => entries.map client.run)
        (fun entries => by
          simp [unitClient])

@[simp]
theorem mapFramedList_run
    {Entry Result : Type}
    {entryEncoding : BitEncoding Entry}
    {resultEncoding : BitEncoding Result}
    (client :
      Program Entry Result
        entryEncoding resultEncoding)
    (entries : List Entry) :
    (mapFramedList client).run entries =
      entries.map client.run :=
  rfl

end Undec.Core.Holant.Complexity.Structured
