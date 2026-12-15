module

public import Undec.Core.Holant.Complexity.Structured.FramedListFirstIndex
public import Undec.Core.Holant.Complexity.Structured.FramedListSelect
public import Undec.Core.Holant.Complexity.Structured.FramedListMap
public import Undec.Core.Holant.Complexity.Structured.ProductRouting

/-!
# First-occurrence lookup across parallel framed lists

The key row and value row have the same physical order. The first key
occurrence supplies an index, and a second framed-list machine reads the
corresponding value. An absent key or short value row yields the specified
default. The construction has a standard TM2 witness through structured
composition.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.Structured

open Undec.Core.Holant.Complexity

noncomputable def firstValueForKey
    {Key Value : Type} [BEq Key] [LawfulBEq Key]
    (keyEncoding : BitEncoding Key)
    (valueEncoding : BitEncoding Value)
    (default : Value) :
    Program
      (Key × (List Key × List Value)) Value
      (prodBitEncoding keyEncoding
        (prodBitEncoding
          (listBitEncoding keyEncoding)
          (listBitEncoding valueEncoding)))
      valueEncoding := by
  let keysEncoding := listBitEncoding keyEncoding
  let valuesEncoding := listBitEncoding valueEncoding
  let rowsEncoding := prodBitEncoding keysEncoding valuesEncoding
  let inputEncoding := prodBitEncoding keyEncoding rowsEncoding
  let target :
      Program (Key × (List Key × List Value)) Key
        inputEncoding keyEncoding :=
    projectFirst keyEncoding rowsEncoding
  let keys :
      Program (Key × (List Key × List Value)) (List Key)
        inputEncoding keysEncoding :=
    (projectFirst keysEncoding valuesEncoding).comp
      (projectSecond keyEncoding rowsEncoding)
  let values :
      Program (Key × (List Key × List Value)) (List Value)
        inputEncoding valuesEncoding :=
    (projectSecond keysEncoding valuesEncoding).comp
      (projectSecond keyEncoding rowsEncoding)
  let index :
      Program (Key × (List Key × List Value)) ℕ
        inputEncoding natBitEncoding :=
    (firstIndexFramedList keyEncoding).comp
      (target.fanout keys)
  exact
    ((selectFramedListGetD valueEncoding default).comp
      (index.fanout values)).transport
        (fun input =>
          input.2.2[input.2.1.idxOf input.1]?.getD default)
        (fun input => by
          rcases input with ⟨key, keys, values⟩
          rfl)

@[simp] theorem firstValueForKey_run
    {Key Value : Type} [BEq Key] [LawfulBEq Key]
    (keyEncoding : BitEncoding Key)
    (valueEncoding : BitEncoding Value)
    (default : Value)
    (key : Key) (keys : List Key) (values : List Value) :
    (firstValueForKey keyEncoding valueEncoding default).run
      (key, (keys, values)) =
        values[keys.idxOf key]?.getD default :=
  rfl

end Undec.Core.Holant.Complexity.Structured
