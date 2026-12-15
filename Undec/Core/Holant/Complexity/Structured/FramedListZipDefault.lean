module

public import Undec.Core.Holant.Complexity.Structured.FramedListEnumerate
public import Undec.Core.Holant.Complexity.Structured.FramedListSelect
public import Undec.Core.Holant.Complexity.Structured.RetainedWordRow
public import Undec.Core.Holant.Complexity.Structured.ProductRouting
public import Mathlib.Tactic

/-!
# Indexed framed-list pairing with a default

The first framed list supplies the physical positions. The second remains
available to an indexed selection machine. A missing second entry takes a
fixed default. This is exactly ordinary `List.zip` when both lists have the
same length, as they do after `List.splitLengths` in reduction recovery.
-/

@[expose] public section

namespace Undec.Core.Holant.Complexity.Structured

noncomputable section

/-- Select the matching second entry for one numbered first-list entry. -/
noncomputable def zipDefaultEntryProgram
    {α β : Type}
    (firstEncoding : BitEncoding α)
    (secondEncoding : BitEncoding β)
    (default : β) :
    Program (List β × (ℕ × α)) (α × β)
      (prodBitEncoding (listBitEncoding secondEncoding)
        (prodBitEncoding natBitEncoding firstEncoding))
      (prodBitEncoding firstEncoding secondEncoding) := by
  let A := listBitEncoding firstEncoding
  let B := listBitEncoding secondEncoding
  let J := prodBitEncoding natBitEncoding firstEncoding
  let I := prodBitEncoding B J
  let seconds : Program (List β × (ℕ × α)) (List β) I B :=
    projectFirst B J
  let indexed : Program (List β × (ℕ × α)) (ℕ × α) I J :=
    projectSecond B J
  let index : Program (List β × (ℕ × α)) ℕ I natBitEncoding :=
    (projectFirst natBitEncoding firstEncoding).comp indexed
  let first : Program (List β × (ℕ × α)) α I firstEncoding :=
    (projectSecond natBitEncoding firstEncoding).comp indexed
  let second : Program (List β × (ℕ × α)) β I secondEncoding :=
    (selectFramedListGetD secondEncoding default).comp
      (index.fanout seconds)
  exact (first.fanout second).transport
    (fun input =>
      (input.2.2, input.1[input.2.1]?.getD default))
    (fun _ => rfl)

@[simp] theorem zipDefaultEntryProgram_run
    {α β : Type}
    (firstEncoding : BitEncoding α)
    (secondEncoding : BitEncoding β)
    (default : β) (seconds : List β)
    (index : ℕ) (first : α) :
    (zipDefaultEntryProgram firstEncoding secondEncoding default).run
      (seconds, (index, first)) =
        (first, seconds[index]?.getD default) := rfl

/-- Pair two framed lists in first-list order, filling missing second
entries with a fixed default. -/
noncomputable def zipFramedListsWithDefault
    {α β : Type}
    (firstEncoding : BitEncoding α)
    (secondEncoding : BitEncoding β)
    (default : β) :
    Program (List α × List β) (List (α × β))
      (prodBitEncoding (listBitEncoding firstEncoding)
        (listBitEncoding secondEncoding))
      (listBitEncoding
        (prodBitEncoding firstEncoding secondEncoding)) := by
  let A := listBitEncoding firstEncoding
  let B := listBitEncoding secondEncoding
  let J := prodBitEncoding natBitEncoding firstEncoding
  let numbered : Program (List α × List β)
      (List (ℕ × α) × List β)
      (prodBitEncoding A B)
      (prodBitEncoding (listBitEncoding J) B) :=
    (enumerateFramedList firstEncoding).mapFirst B
  let retained : Program (List α × List β)
      (List β × List (ℕ × α))
      (prodBitEncoding A B)
      (prodBitEncoding B (listBitEncoding J)) :=
    (swapProduct (listBitEncoding J) B).comp numbered
  exact ((retainedWordRow
    (zipDefaultEntryProgram firstEncoding secondEncoding default)).comp
      retained).transport
        (fun input =>
          input.1.mapIdx fun index first =>
            (first, input.2[index]?.getD default))
        (fun input => by
          rcases input with ⟨firsts, seconds⟩
          simp [retained, numbered, List.mapIdx_eq_ofFn]
          funext i
          exact zipDefaultEntryProgram_run firstEncoding
              secondEncoding default seconds i.val firsts[i])

@[simp] theorem zipFramedListsWithDefault_run
    {α β : Type}
    (firstEncoding : BitEncoding α)
    (secondEncoding : BitEncoding β)
    (default : β)
    (firsts : List α) (seconds : List β) :
    (zipFramedListsWithDefault
      firstEncoding secondEncoding default).run
        (firsts, seconds) =
      firsts.mapIdx fun index first =>
        (first, seconds[index]?.getD default) := rfl

/-- The default is never used when the two physical list lengths agree. -/
theorem zipFramedListsWithDefault_eq_zip_of_length_eq
    {α β : Type}
    (firstEncoding : BitEncoding α)
    (secondEncoding : BitEncoding β)
    (default : β)
    (firsts : List α) (seconds : List β)
    (hlength : firsts.length = seconds.length) :
    (zipFramedListsWithDefault
      firstEncoding secondEncoding default).run
        (firsts, seconds) = firsts.zip seconds := by
  rw [zipFramedListsWithDefault_run]
  apply List.ext_getElem
  · simp [List.length_zip, hlength]
  · intro index hfirst hzip
    rw [List.getElem_mapIdx, List.getElem_zip]
    have hfirst' : index < firsts.length := by
      simpa using hfirst
    have hsecond : index < seconds.length := by
      simpa only [← hlength] using hfirst'
    simp [List.getElem?_eq_getElem hsecond]

end

end Undec.Core.Holant.Complexity.Structured
