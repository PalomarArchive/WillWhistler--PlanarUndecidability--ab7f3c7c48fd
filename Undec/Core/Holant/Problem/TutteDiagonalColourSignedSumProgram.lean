module

public import Undec.Core.Holant.Problem.TutteDiagonalColourTermProgram
public import Undec.Core.Holant.Problem.TutteDiagonalColourRecoveryProgram
public import Undec.Core.Holant.Complexity.Structured.IndexedRetainedWordRow
public import Undec.Core.Holant.Complexity.Structured.FramedListFlatten
public import Undec.Core.Holant.Complexity.Structured.IntegerListSum
public import Mathlib.Tactic

/-!
# Source-paid signed sum over physical shifted-digit rows

The two indexed retained-row hosts traverse the actual framed digit
matrix: the outer host supplies `h`, and the inner host supplies `e`.
Each coefficient is sent to the checked chromatic term client. The
resulting matrix of signed terms is physically flattened and summed
with the source-paid binary integer fold. This module fixes the
machine and its exact list semantics; matching the row lengths with
the mathematical finite ranges is a separate theorem.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Complexity.Structured

local notation "N" => natBitEncoding
local notation "I" => intBitEncoding
local notation "NL" => listBitEncoding N
local notation "IL" => listBitEncoding I
local notation "Digits" => listBitEncoding IL
local notation "Tables" => prodBitEncoding NL NL
local notation "NN" => prodBitEncoding N N
local notation "Fields" => prodBitEncoding Tables NN
local notation "Base" => prodBitEncoding Fields N
local notation "InnerContext" => prodBitEncoding Base N
local notation "IndexedCoefficient" => prodBitEncoding N I
local notation "InnerInput" => prodBitEncoding InnerContext IndexedCoefficient
local notation "IndexedRow" => prodBitEncoding N IL
local notation "OuterInput" => prodBitEncoding Base IndexedRow
local notation "SumInput" => prodBitEncoding Base Digits

/-- Rearrange one physically indexed row coefficient and retained
source metadata into the exact term-client input. -/
noncomputable def diagonalColourIndexedTermClient :
    Program
      (((((List ℕ × List ℕ) × (ℕ × ℕ)) × ℕ) × ℕ) × (ℕ × ℤ))
      ℤ InnerInput I := by
  let inner : Program _ _ InnerInput InnerContext :=
    projectFirst InnerContext IndexedCoefficient
  let indexed : Program _ _ InnerInput IndexedCoefficient :=
    projectSecond InnerContext IndexedCoefficient
  let base : Program _ _ InnerInput Base :=
    (projectFirst Base N).comp inner
  let h : Program _ _ InnerInput N :=
    (projectSecond Base N).comp inner
  let fields : Program _ _ InnerInput Fields :=
    (projectFirst Fields N).comp base
  let rank : Program _ _ InnerInput N :=
    (projectSecond Fields N).comp base
  let tables : Program _ _ InnerInput Tables :=
    (projectFirst Tables NN).comp fields
  let counts : Program _ _ InnerInput NN :=
    (projectSecond Tables NN).comp fields
  let m : Program _ _ InnerInput N :=
    (projectFirst N N).comp counts
  let V : Program _ _ InnerInput N :=
    (projectSecond N N).comp counts
  let exponent : Program _ _ InnerInput N :=
    (projectFirst N I).comp indexed
  let coefficient : Program _ _ InnerInput I :=
    (projectSecond N I).comp indexed
  let mh := m.fanout h
  let re := rank.fanout exponent
  let index := (mh.fanout re).fanout V
  let termInput := (tables.fanout index).fanout coefficient
  exact diagonalColourTermProgram.comp termInput

@[simp] theorem diagonalColourIndexedTermClient_run
    (tables : List ℕ × List ℕ)
    (m V R h exponent : ℕ) (coefficient : ℤ) :
    diagonalColourIndexedTermClient.run
      (((((tables, (m, V)), R), h), (exponent, coefficient))) =
      diagonalColourTermProgram.run
        ((tables, (((m, h), (R, exponent)), V)), coefficient) := by
  rfl

/-- The retained source context and physical outer row index are
reordered for the inner indexed coefficient host. -/
noncomputable def diagonalColourIndexedRowClient :
    Program
      ((((List ℕ × List ℕ) × (ℕ × ℕ)) × ℕ) ×
        (ℕ × List ℤ))
      (List ℤ) OuterInput IL := by
  let base : Program _ _ OuterInput Base :=
    projectFirst Base IndexedRow
  let indexed : Program _ _ OuterInput IndexedRow :=
    projectSecond Base IndexedRow
  let h : Program _ _ OuterInput N :=
    (projectFirst N IL).comp indexed
  let row : Program _ _ OuterInput IL :=
    (projectSecond N IL).comp indexed
  exact (indexedRetainedWordRow
    diagonalColourIndexedTermClient).comp
      ((base.fanout h).fanout row)

@[simp] theorem diagonalColourIndexedRowClient_run
    (tables : List ℕ × List ℕ)
    (m V R h : ℕ) (row : List ℤ) :
    diagonalColourIndexedRowClient.run
      (((tables, (m, V)), R), (h, row)) =
      row.mapIdx fun exponent coefficient =>
        diagonalColourTermProgram.run
          ((tables, (((m, h), (R, exponent)), V)), coefficient) := by
  simp [diagonalColourIndexedRowClient]

/-- Complete standard-TM2 signed summation across every physically
framed coefficient row and entry. -/
noncomputable def diagonalColourSignedSumProgram :
    Program
      (((((List ℕ × List ℕ) × (ℕ × ℕ)) × ℕ) ×
        List (List ℤ)))
      ℤ SumInput I :=
  integerListSum.comp
    ((flattenFramedList I).comp
      (indexedRetainedWordRow diagonalColourIndexedRowClient))

@[simp] theorem diagonalColourSignedSumProgram_run
    (tables : List ℕ × List ℕ)
    (m V R : ℕ) (vectors : List (List ℤ)) :
    diagonalColourSignedSumProgram.run
      ((((tables, (m, V)), R), vectors)) =
        ((vectors.mapIdx fun h row =>
          row.mapIdx fun exponent coefficient =>
            diagonalColourTermProgram.run
              ((tables, (((m, h), (R, exponent)), V)),
                coefficient)).flatten).sum := by
  simp [diagonalColourSignedSumProgram]

/-- A physical indexed row sum is the corresponding finite range sum.
Out-of-bounds lookups use a fixed default, but the range only includes
actual entry frames. -/
private theorem sum_mapIdx_eq_sum_range_getD
    {α : Type*} (values : List α) (default : α)
    (term : ℕ → α → ℤ) :
    (values.mapIdx term).sum =
      ∑ index ∈ Finset.range values.length,
        term index (values[index]?.getD default) := by
  rw [List.mapIdx_eq_ofFn, List.sum_ofFn,
    Finset.sum_fin_eq_sum_range]
  apply Finset.sum_congr rfl
  intro index hindex
  have hlt : index < values.length := Finset.mem_range.mp hindex
  simp [hlt]

private theorem map_mapIdx
    {α β γ : Type*} (values : List α)
    (f : ℕ → α → β) (g : β → γ) :
    (values.mapIdx f).map g =
      values.mapIdx (fun index value => g (f index value)) := by
  simp [List.mapIdx_eq_ofFn, List.map_ofFn, Function.comp_def]

/-- The physical matrix machine is a double finite sum over exactly
the rows and coefficient frames present in its input. -/
theorem diagonalColourSignedSumProgram_eq_rangeSum
    (tables : List ℕ × List ℕ)
    (m V R : ℕ) (vectors : List (List ℤ)) :
    diagonalColourSignedSumProgram.run
      ((((tables, (m, V)), R), vectors)) =
      ∑ h ∈ Finset.range vectors.length,
        ∑ exponent ∈
            Finset.range (vectors[h]?.getD []).length,
          diagonalColourTermProgram.run
            ((tables, (((m, h), (R, exponent)), V)),
              diagonalShiftedDigitCoefficient vectors h exponent) := by
  rw [diagonalColourSignedSumProgram_run,
    List.sum_flatten,
    map_mapIdx]
  rw [sum_mapIdx_eq_sum_range_getD vectors []]
  apply Finset.sum_congr rfl
  intro h _
  rw [sum_mapIdx_eq_sum_range_getD
    (vectors[h]?.getD []) 0]
  rfl

end Undec.Core.Holant.Problem
