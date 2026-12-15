module

public import Undec.Core.Holant.Complexity.Structured.FramedListMap
public import Undec.Core.Holant.Complexity.Structured.FramedListFlatten
public import Undec.Core.Holant.Complexity.Structured.FramedListSingleton
public import Undec.Core.Holant.Complexity.Structured.Conditional

/-!
# Polynomial-time filtering of framed lists

A predicate program marks each entry. Each marked entry becomes a singleton
framed list and every unmarked entry becomes an empty one. The existing
order-preserving map and flatten programs then yield a standard TM2 program
for ordinary `List.filter` under any supplied entry encoding.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.Structured

/-- Turn one entry into a singleton or empty framed list according to a
proof-carrying Boolean predicate. -/
noncomputable def filterEntry
    {Entry : Type} {encoding : BitEncoding Entry}
    (predicate : Program Entry Bool encoding boolBitEncoding) :
    Program Entry (List Entry) encoding (listBitEncoding encoding) :=
  (selectByBool (listBitEncoding encoding)).comp
    (predicate.fanout
      ((singletonFramedList encoding).fanout
        (constant encoding (listBitEncoding encoding) [])))

@[simp] theorem filterEntry_run
    {Entry : Type} {encoding : BitEncoding Entry}
    (predicate : Program Entry Bool encoding boolBitEncoding)
    (entry : Entry) :
    (filterEntry predicate).run entry =
      if predicate.run entry then [entry] else [] := by
  simp [filterEntry]

/-- Order-preserving framed-list filtering with a polynomial-time TM2
implementation inherited from the predicate, map, and flatten machines. -/
noncomputable def filterFramedList
    {Entry : Type} {encoding : BitEncoding Entry}
    (predicate : Program Entry Bool encoding boolBitEncoding) :
    Program (List Entry) (List Entry)
      (listBitEncoding encoding) (listBitEncoding encoding) :=
  (flattenFramedList encoding).comp
    (mapFramedList (filterEntry predicate))

@[simp] theorem filterFramedList_run
    {Entry : Type} {encoding : BitEncoding Entry}
    (predicate : Program Entry Bool encoding boolBitEncoding)
    (entries : List Entry) :
    (filterFramedList predicate).run entries =
      entries.filter predicate.run := by
  simp only [filterFramedList, Program.comp_run,
    mapFramedList_run, flattenFramedList_run]
  induction entries with
  | nil => rfl
  | cons entry entries ih =>
      simp only [List.map_cons, List.flatten_cons,
        filterEntry_run, ih]
      cases h : predicate.run entry <;> simp [h, List.filter]

end Undec.Core.Holant.Complexity.Structured
