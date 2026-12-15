module

public import Undec.Core.Holant.Statement.FieldArithmeticProgram
public import Undec.Core.Holant.Complexity.Structured.RationalListSum
public import Undec.Core.Holant.Complexity.Structured.ThreadedListFold
public import Undec.Core.Holant.Complexity.Structured.FiniteRationalVector
public import Mathlib.Tactic

/-!
# Polynomial-time sums in a fixed presented field

Every field coordinate is a rational. During a list sum, each output
coordinate is the corresponding rational list sum, whose bit height is
linear in the consumed input words. Since the presentation dimension is
fixed, the complete accumulator has a linear size bound. This licenses
the standard framed-list TM2 fold for arbitrary input-length field sums.
-/

@[expose] public section

namespace Undec.Core.Holant.Statement

open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Complexity.TM2ThreadedListFold

variable {d : ℕ} (P : Presentation d)

/-- Any one rational coordinate occurs as a framed entry of the
complete fixed-field value word. -/
theorem Presentation.coordinate_size_le_fieldSize
    (value : P.K) (index : Fin P.dimension) :
    ratBitEncoding.size (P.coordinates value index) ≤
      P.bitEncoding.size value := by
  have hmem : P.coordinates value index ∈
      List.ofFn (P.coordinates value) :=
    List.mem_ofFn.mpr ⟨index, rfl⟩
  have hsize := elementSize_le_listBitEncodingSize
    ratBitEncoding hmem
  have hencoding : P.bitEncoding.size value =
      (listBitEncoding ratBitEncoding).size
        (List.ofFn (P.coordinates value)) := by
    change ((rationalVectorEncoding P.dimension).encode
      (P.coordinates value)).length = _
    rw [rationalVector_encode_eq_list]
    rfl
  rwa [hencoding]

/-- The coordinate projection of an input field list uses no more
framing tokens than the original list. -/
theorem Presentation.coordinateListTokenCount_le
    (values : List P.K) (index : Fin P.dimension) :
    listEncodingTokenCount ratBitEncoding
        (values.map fun value => P.coordinates value index) ≤
      listEncodingTokenCount P.bitEncoding values := by
  induction values with
  | nil => simp [listEncodingTokenCount]
  | cons value values ih =>
      simp only [List.map_cons, listEncodingTokenCount]
      exact Nat.add_le_add
        (Nat.add_le_add_right
          (P.coordinate_size_le_fieldSize value index) 1) ih

/-- Coordinate projection commutes with a field list fold. -/
theorem Presentation.coordinates_foldl_add
    (initial : P.K) (entries : List P.K)
    (index : Fin P.dimension) :
    P.coordinates
        (entries.foldl (fun state entry => state + entry) initial)
        index =
      (entries.map fun entry => P.coordinates entry index).foldl
        (fun state entry => state + entry)
        (P.coordinates initial index) := by
  induction entries generalizing initial with
  | nil => rfl
  | cons entry entries ih =>
      rw [List.foldl_cons, List.map_cons, List.foldl_cons,
        ih, map_add]
      simp only [Pi.add_apply]

/-- Every coordinate of the field sum accumulator has linear bit
length in the initial value and consumed entries. -/
theorem Presentation.fieldSumFold_coordinateSize_le
    (initial : P.K) (entries : List P.K)
    (index : Fin P.dimension) :
    ratBitEncoding.size
        (P.coordinates
          (entries.foldl (fun state entry => state + entry) initial)
          index) ≤
      3 * P.bitEncoding.size initial +
        9 * listEncodingTokenCount P.bitEncoding entries + 3 := by
  rw [P.coordinates_foldl_add]
  have hheight := rationalFold_heightSize_le
    (P.coordinates initial index)
    (entries.map fun entry => P.coordinates entry index)
  have hresult := rationalSize_le_heightSize
    ((entries.map fun entry => P.coordinates entry index).foldl
      (fun state entry => state + entry)
      (P.coordinates initial index))
  have hinitial := heightSize_le_rationalSize
    (P.coordinates initial index)
  have hinput := P.coordinate_size_le_fieldSize initial index
  have hentries := P.coordinateListTokenCount_le entries index
  omega

/-- The complete field accumulator fits a linear polynomial of the
initial value and the consumed framed entries. -/
theorem Presentation.fieldSumFold_size_le
    (initial : P.K) (entries : List P.K) :
    P.bitEncoding.size
        (entries.foldl (fun state entry => state + entry) initial) ≤
      2 * (P.dimension *
        (3 * P.bitEncoding.size initial +
          9 * listEncodingTokenCount P.bitEncoding entries + 4) + 1) := by
  change (rationalVectorEncoding P.dimension).size
      (P.coordinates
        (entries.foldl (fun state entry => state + entry) initial)) ≤ _
  exact finitePiBitEncoding_size_le _ _ _
    (fun index => P.fieldSumFold_coordinateSize_le
      initial entries index)

/-- Every prefix of an arbitrary field sum has polynomially bounded
coordinates, uniformly in its initial state and the complete input. -/
theorem Presentation.fieldSumStep_prefixBound :
    IntermediateStateSizeBound
      P.bitEncoding P.bitEncoding
      (fun input : P.K × P.K => input.1 + input.2)
      (monomialMajorant (26 * (P.dimension + 1)) 1) := by
  intro initial entries consumed remaining hsplit
  have hprefix :
      listEncodingTokenCount P.bitEncoding consumed ≤
        listEncodingTokenCount P.bitEncoding entries := by
    have happend := listBitEncoding_size_append
      P.bitEncoding consumed remaining
    rw [← hsplit] at happend
    simp only [listBitEncoding_size] at happend
    have hremaining :
        1 ≤ listEncodingTokenCount P.bitEncoding remaining := by
      induction remaining with
      | nil => simp [listEncodingTokenCount]
      | cons entry remaining ih =>
          simp only [listEncodingTokenCount]
          omega
    omega
  have hstate := P.fieldSumFold_size_le initial consumed
  simp only [stateAfter] at hstate ⊢
  simp only [monomialMajorant_eval, pow_one,
    inputEncoding, prodBitEncoding_size,
    listBitEncoding_size] at ⊢
  let S := P.bitEncoding.size initial
  let T := listEncodingTokenCount P.bitEncoding entries
  let U := listEncodingTokenCount P.bitEncoding consumed
  have hlinear : 3 * S + 9 * U + 4 ≤
      9 * (2 * S + 1 + 2 * T + 1) := by
    dsimp [U, T]
    omega
  have hmul := Nat.mul_le_mul_left P.dimension hlinear
  dsimp [S, T, U] at hmul hstate ⊢
  nlinarith

/-- Standard polynomial-time fold of arbitrary field entries. -/
noncomputable def Presentation.fieldSumFoldProgram :
    Program (P.K × List P.K) P.K
      (inputEncoding P.bitEncoding P.bitEncoding)
      P.bitEncoding :=
  threadedListFold P.bitEncoding P.bitEncoding
    P.additionProgram (26 * (P.dimension + 1)) 1
    P.fieldSumStep_prefixBound

private theorem fieldFold_eq_add_sum
    (entries : List P.K) (initial : P.K) :
    entries.foldl (fun state entry => state + entry)
        initial =
      initial + entries.sum := by
  induction entries generalizing initial with
  | nil => simp
  | cons entry entries ih =>
      simpa [List.foldl_cons, List.sum_cons,
        add_assoc] using ih (initial + entry)

/-- Sum any input-length list of presented-field values in standard
polynomial time. -/
noncomputable def Presentation.fieldListSum :
    Program (List P.K) P.K
      (listBitEncoding P.bitEncoding) P.bitEncoding := by
  let E := listBitEncoding P.bitEncoding
  let initial := constant E P.bitEncoding 0
  let input := initial.fanout (Program.identity E)
  exact (P.fieldSumFoldProgram.comp input).transport
    List.sum
    (by
      intro entries
      change entries.foldl
        (fun state entry => state + entry) 0 = entries.sum
      simpa using fieldFold_eq_add_sum P entries 0)

@[simp] theorem Presentation.fieldListSum_run
    (entries : List P.K) :
    P.fieldListSum.run entries = entries.sum :=
  rfl

end Undec.Core.Holant.Statement
