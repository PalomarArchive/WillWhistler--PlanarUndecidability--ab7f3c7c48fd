module

public import Undec.Core.Holant.Complexity.Structured.IndexedRetainedWordRow
public import Undec.Core.Holant.Complexity.Structured.Constant

/-!
# Polynomial-time indexed enumeration of framed lists

The indexed retained-row host generates each zero-based frame index itself.
Pairing that index with the current entry gives an order-preserving
`List.mapIdx` program without trusting a numeric length stored in the input.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.Structured

/-- Pair every framed entry with its zero-based physical position using the
existing indexed retained-row TM2. -/
noncomputable def enumerateFramedList
    {Entry : Type} (encoding : BitEncoding Entry) :
    Program (List Entry) (List (ℕ × Entry))
      (listBitEncoding encoding)
      (listBitEncoding (prodBitEncoding natBitEncoding encoding)) :=
  (indexedRetainedWordRow
    (projectSecond unitBitEncoding
      (prodBitEncoding natBitEncoding encoding))).comp
    (attachUnit (listBitEncoding encoding))

@[simp] theorem enumerateFramedList_run
    {Entry : Type} (encoding : BitEncoding Entry)
    (entries : List Entry) :
    (enumerateFramedList encoding).run entries =
      entries.mapIdx fun index entry => (index, entry) := by
  simp [enumerateFramedList]

end Undec.Core.Holant.Complexity.Structured
