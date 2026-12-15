module

public import Undec.Core.Holant.Statement.FieldPivotCancelProgram
public import Undec.Core.Holant.Complexity.Structured.FramedListFirstIndex
public import Undec.Core.Holant.Complexity.Structured.FramedListMap

/-!
# Exact first nonzero coordinate over a fixed presentation

The generic framed-list first-occurrence scanner compares canonical
encoded payload words. Comparing a field value with the singleton
zero list yields a `0` or `1` flag; scanning the flag row for `1`
finds the first nonzero field entry, or returns the row length.
The structured composition is a standard polynomial-time TM2 with
an input-paid output-size certificate. A lawful Boolean equality
instance supplies semantic equality; the physical machine compares
encoded words.
-/

@[expose] public section

namespace Undec.Core.Holant.Statement

open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured

variable {d : ℕ} (P : Presentation d)
  [BEq P.K] [LawfulBEq P.K] [DecidableEq P.K]

/-- `0` precisely for zero and `1` precisely for nonzero, using an
encoded first-occurrence comparison with a singleton zero list. -/
noncomputable def Presentation.fieldNonzeroFlagProgram :
    Program P.K ℕ P.bitEncoding natBitEncoding := by
  let zeroList : Program P.K (List P.K)
      P.bitEncoding (listBitEncoding P.bitEncoding) :=
    constant P.bitEncoding (listBitEncoding P.bitEncoding) [0]
  exact (firstIndexFramedList P.bitEncoding).comp
    ((Program.identity P.bitEncoding).fanout zeroList)

@[simp] theorem Presentation.fieldNonzeroFlagProgram_run
    (value : P.K) :
    P.fieldNonzeroFlagProgram.run value =
      if value = 0 then 0 else 1 := by
  by_cases h : value = 0
  · subst value
    simp [Presentation.fieldNonzeroFlagProgram]
  · simp [Presentation.fieldNonzeroFlagProgram, h]

/-- First numeric index of a nonzero entry, defaulting to the input
row length if every entry is zero. -/
noncomputable def Presentation.fieldFirstNonzeroIndexProgram :
    Program (List P.K) ℕ
      (listBitEncoding P.bitEncoding) natBitEncoding := by
  let L := listBitEncoding P.bitEncoding
  let flags := mapFramedList P.fieldNonzeroFlagProgram
  let one : Program (List P.K) ℕ L natBitEncoding :=
    constant L natBitEncoding 1
  exact ((firstIndexFramedList natBitEncoding).comp
    (one.fanout flags)).transport
      (fun values =>
        (values.map fun value => if value = 0 then 0 else 1).idxOf 1)
      (by
        intro values
        change (values.map P.fieldNonzeroFlagProgram.run).idxOf 1 =
          (values.map fun value => if value = 0 then 0 else 1).idxOf 1
        congr 1
        apply List.map_congr_left
        intro value _
        exact P.fieldNonzeroFlagProgram_run value)

@[simp] theorem Presentation.fieldFirstNonzeroIndexProgram_run
    (values : List P.K) :
    P.fieldFirstNonzeroIndexProgram.run values =
      (values.map fun value => if value = 0 then 0 else 1).idxOf 1 :=
  rfl

theorem Presentation.fieldFirstNonzeroIndex_lt_iff
    (values : List P.K) :
    P.fieldFirstNonzeroIndexProgram.run values < values.length ↔
      ∃ value ∈ values, value ≠ 0 := by
  rw [P.fieldFirstNonzeroIndexProgram_run]
  have hlength :
      (values.map fun value => if value = 0 then 0 else 1).length =
        values.length := by simp
  rw [← hlength]
  rw [List.idxOf_lt_length_iff]
  constructor
  · intro hmem
    obtain ⟨value, hvalue, hflag⟩ := List.mem_map.mp hmem
    refine ⟨value, hvalue, ?_⟩
    by_contra hzero
    simp [hzero] at hflag
  · rintro ⟨value, hvalue, hnonzero⟩
    exact List.mem_map.mpr
      ⟨value, hvalue, by simp [hnonzero]⟩

/-- A successful result selects a nonzero field entry at that
physical numeric position. -/
theorem Presentation.fieldFirstNonzeroIndex_get_ne_zero
    (values : List P.K)
    (hindex : P.fieldFirstNonzeroIndexProgram.run values <
      values.length) :
    values[P.fieldFirstNonzeroIndexProgram.run values] ≠ 0 := by
  let flags := values.map fun value => if value = 0 then 0 else 1
  have hflags : P.fieldFirstNonzeroIndexProgram.run values <
      flags.length := by
    simpa [flags] using hindex
  have hflag := List.getElem_idxOf hflags
  change flags[P.fieldFirstNonzeroIndexProgram.run values] = 1 at hflag
  rw [List.getElem_map] at hflag
  by_contra hzero
  change values[(values.map fun value =>
    if value = 0 then 0 else 1).idxOf 1] = 0 at hzero
  change (if values[(values.map fun value =>
    if value = 0 then 0 else 1).idxOf 1] = 0 then 0 else 1) = 1 at hflag
  simp [hzero] at hflag

/-- The numeric index output is polynomially bounded in the full
encoded field-list input, as witnessed by the standard TM2 program. -/
theorem Presentation.fieldFirstNonzeroIndex_inputPaidSize :
    ∃ constant exponent : ℕ,
      ∀ values : List P.K,
        natBitEncoding.size
            (P.fieldFirstNonzeroIndexProgram.run values) ≤
          constant *
            ((listBitEncoding P.bitEncoding).size values + 1) ^
              exponent :=
  P.fieldFirstNonzeroIndexProgram.outputSize

end Undec.Core.Holant.Statement
