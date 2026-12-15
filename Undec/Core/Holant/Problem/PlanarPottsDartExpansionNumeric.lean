module

public import Undec.Core.Holant.Problem.PlanarPottsDartExpansionSize
public import Undec.Core.Holant.Statement.DisjointUnionMachine
public import Undec.Core.Holant.Algorithm.Pfaffian.NumericOrbitScanBridge

/-!
# Proof-free numeric specification of the Potts expansion

The source rotation and pairing tables are represented by two ordinary
lists of naturals. The transformation below is total on arbitrary lists;
its correspondence with the certified finite map is proved separately.
This is the data operation to be realized by a structured TM2 program.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.Potts

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Source

/-- Numeric successor tables of a certified source map. -/
def numericPottsTables (input : PlanarPottsInput) :
    List ℕ × List ℕ :=
  (List.ofFn (fun dart : Fin input.val.dartCount =>
      (input.val.rotation dart).val),
    List.ofFn (fun dart : Fin input.val.dartCount =>
      (input.val.pairing dart).val))

/-- A safe paired-dart lookup on an arbitrary numeric table. -/
def numericPairedDart
    (tables : List ℕ × List ℕ) (dart : ℕ) : ℕ :=
  tables.2[dart]?.getD 0

/-- The first position where the rotation table takes the value `dart`.
On a well-formed source this is the inverse-rotation dart. -/
def numericPreviousDart
    (tables : List ℕ × List ℕ) (dart : ℕ) : ℕ :=
  tables.1.idxOf dart

/-- Numeric left row for one source dart. -/
def numericDartLeftRow
    (tables : List ℕ × List ℕ) (dart : ℕ) : NumericRow :=
  let n := tables.1.length
  (1, [dart, 2 * n + dart,
    n + numericPreviousDart tables dart])

/-- Numeric right identity row for one source rotation step. -/
def numericRotationIdentityRow
    (tables : List ℕ × List ℕ) (dart : ℕ) : NumericRow :=
  let n := tables.1.length
  (1, [dart, n + dart])

/-- Numeric right interaction row for one paired map edge. -/
def numericPairedInteractionRow
    (tables : List ℕ × List ℕ) (dart : ℕ) : NumericRow :=
  let n := tables.1.length
  (0, [2 * n + dart,
    2 * n + numericPairedDart tables dart])

/-- One interaction row for the smaller member of a pairing, and no row
for the larger member. -/
def numericInteractionBlock
    (tables : List ℕ × List ℕ) (dart : ℕ) :
    List NumericRow :=
  if dart < numericPairedDart tables dart then
    [numericPairedInteractionRow tables dart]
  else []

/-- Complete total numeric expansion. Traversal follows physical source
table length, so output growth is paid for by input frames. -/
def numericDartExpansionCode
    (tables : List ℕ × List ℕ) : NumericCode :=
  let n := tables.1.length
  let darts := List.range n
  (3 * n,
    (darts.map (numericDartLeftRow tables),
      darts.map (numericRotationIdentityRow tables) ++
        (darts.map (numericInteractionBlock tables)).flatten))

@[simp] theorem numericPottsTables_rotation_length
    (input : PlanarPottsInput) :
    (numericPottsTables input).1.length =
      input.val.dartCount := by
  simp [numericPottsTables]

@[simp] theorem numericPottsTables_pairing_length
    (input : PlanarPottsInput) :
    (numericPottsTables input).2.length =
      input.val.dartCount := by
  simp [numericPottsTables]

@[simp] theorem numericPairedDart_map
    (input : PlanarPottsInput)
    (dart : Fin input.val.dartCount) :
    numericPairedDart (numericPottsTables input) dart.val =
      (input.val.pairing dart).val := by
  simp [numericPairedDart, numericPottsTables]

private theorem numericPottsTables_rotation_nodup
    (input : PlanarPottsInput) :
    (numericPottsTables input).1.Nodup := by
  change (List.ofFn (fun dart : Fin input.val.dartCount =>
    (input.val.rotation dart).val)).Nodup
  rw [List.nodup_ofFn]
  intro first second heq
  apply input.property.1.1.1
  exact Fin.ext heq

@[simp] theorem numericPreviousDart_map
    (input : PlanarPottsInput)
    (dart : Fin input.val.dartCount) :
    numericPreviousDart (numericPottsTables input) dart.val =
      ((input.val.rotationPermutation input.property.1).symm
        dart).val := by
  let previous :=
    (input.val.rotationPermutation input.property.1).symm dart
  have hprevious : input.val.rotation previous = dart := by
    exact (input.val.rotationPermutation input.property.1).apply_symm_apply dart
  have hindex := List.get_idxOf
    (numericPottsTables_rotation_nodup input)
    (⟨previous.val, by simp⟩ :
      Fin (numericPottsTables input).1.length)
  simpa [numericPreviousDart, numericPottsTables,
    previous, hprevious] using hindex

@[simp] theorem numericDartLeftRow_map
    (input : PlanarPottsInput)
    (dart : Fin input.val.dartCount) :
    numericDartLeftRow (numericPottsTables input) dart.val =
      (dartLeftRow input dart).toNumeric := by
  simp [numericDartLeftRow, Row.toNumeric,
    dartLeftRow, tailEdge, interactionEdge, headEdge]

@[simp] theorem numericRotationIdentityRow_map
    (input : PlanarPottsInput)
    (dart : Fin input.val.dartCount) :
    numericRotationIdentityRow
        (numericPottsTables input) dart.val =
      (rotationIdentityRow input.val dart).toNumeric := by
  simp [numericRotationIdentityRow, Row.toNumeric,
    rotationIdentityRow, tailEdge, headEdge]

@[simp] theorem numericPairedInteractionRow_map
    (input : PlanarPottsInput)
    (dart : Fin input.val.dartCount) :
    numericPairedInteractionRow
        (numericPottsTables input) dart.val =
      (pairedInteractionRow input.val dart).toNumeric := by
  simp [numericPairedInteractionRow, Row.toNumeric,
    pairedInteractionRow, interactionEdge]

/-- The total numeric table operation agrees exactly with erasure of the
certified fixed-palette RawCode, including row order and all port names. -/
theorem numericDartExpansionCode_map
    (input : PlanarPottsInput) :
    numericDartExpansionCode (numericPottsTables input) =
      (dartExpansionCode input).toNumeric := by
  let code := input.val
  let tables := numericPottsTables input
  have hleft :
      (List.range code.dartCount).map
          (numericDartLeftRow tables) =
        (List.ofFn (dartLeftRow input)).map Row.toNumeric := by
    rw [List.ofFn_eq_map,
      ← List.map_coe_finRange_eq_range, List.map_map]
    simpa only [List.map_map, Function.comp_def,
      code, tables] using
      (List.map_congr_left
        (l := List.finRange input.val.dartCount)
        (by
          intro dart hmem
          exact numericDartLeftRow_map input dart))
  have hidentity :
      (List.range code.dartCount).map
          (numericRotationIdentityRow tables) =
        (List.ofFn (rotationIdentityRow code)).map
          Row.toNumeric := by
    rw [List.ofFn_eq_map,
      ← List.map_coe_finRange_eq_range, List.map_map]
    simpa only [List.map_map, Function.comp_def,
      code, tables] using
      (List.map_congr_left
        (l := List.finRange input.val.dartCount)
        (by
          intro dart hmem
          exact numericRotationIdentityRow_map input dart))
  have hinteraction :
      ((List.range code.dartCount).map
        (numericInteractionBlock tables)).flatten =
      ((edgeRepresentatives code).map
        (pairedInteractionRow code)).map Row.toNumeric := by
    rw [edgeRepresentatives, List.map_map,
      ← List.map_coe_finRange_eq_range, List.map_map]
    induction List.finRange code.dartCount with
    | nil => rfl
    | cons dart darts ih =>
        have hblock :
            numericInteractionBlock tables dart.val =
              if dart < code.pairing dart then
                [(pairedInteractionRow code dart).toNumeric]
              else [] := by
          change (if dart.val <
              numericPairedDart (numericPottsTables input) dart.val
            then [numericPairedInteractionRow
              (numericPottsTables input) dart.val] else []) =
            if dart.val < (input.val.pairing dart).val
            then [(pairedInteractionRow input.val dart).toNumeric]
            else []
          rw [numericPairedDart_map,
            numericPairedInteractionRow_map]
        by_cases h : dart < code.pairing dart <;>
          simp [hblock, h, ih]
  dsimp only [code, tables] at hleft hidentity hinteraction
  simp only [numericDartExpansionCode, RawCode.toNumeric,
    dartExpansionCode, numericPottsTables_rotation_length,
    List.map_append, hleft, hidentity, hinteraction]

end Undec.Core.Holant.Problem.Potts
