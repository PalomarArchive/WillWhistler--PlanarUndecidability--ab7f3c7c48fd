module

public import Undec.Core.Holant.Problem.PlanarPottsVertexCornerNumericTables
public import Undec.Core.Holant.Problem.PlanarPottsTwoCornerFieldsProgram
public import Undec.Core.Holant.Bridge.ChallengeAlphabetDecodeMachine

/-!
# Source-paid public writer for a same-face vertex join

Two framed binary corner indices and the two framed old map tables
produce the exact official public word of the joined plane map. The
rotation row is updated by two physically selected values and two
framed-list set operations; the pairing row is retained literally.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.Potts

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Bridge
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured

local notation "N" => natBitEncoding
local notation "NL" => listBitEncoding N
local notation "Rows" => prodBitEncoding NL NL
local notation "Sites" => prodBitEncoding N N
local notation "Input" => prodBitEncoding Sites Rows
local notation "Fields" => prodBitEncoding N NL
local notation "B" => alphabetWordBitEncoding

local notation "tablesField" => projectSecond Sites Rows
local notation "rotationField" => Program.comp (projectFirst NL NL) tablesField

/-- Standard TM2 retaining the two separate updated numeric rows. -/
noncomputable def joinVertexTables :
    Program ((ℕ × ℕ) × (List ℕ × List ℕ))
      (List ℕ × List ℕ) Input Rows :=
  let sites := projectFirst Sites Rows
  let first := (projectFirst N N).comp sites
  let second := (projectSecond N N).comp sites
  let pairingField := (projectSecond NL NL).comp tablesField
  let firstSuccessor := (selectFramedListGetD N 0).comp (first.fanout rotationField)
  let secondSuccessor := (selectFramedListGetD N 0).comp (second.fanout rotationField)
  let firstChangedRotation := (setFramedList N).comp
    ((first.fanout secondSuccessor).fanout rotationField)
  let changedRotation := (setFramedList N).comp
    ((second.fanout firstSuccessor).fanout firstChangedRotation)
  changedRotation.fanout pairingField

@[simp] theorem joinVertexTables_run
    (first second : ℕ) (tables : List ℕ × List ℕ) :
    joinVertexTables.run ((first, second), tables) =
      joinVertexNumericTables first second tables := by
  rcases tables with ⟨rotation, pairing⟩
  rfl

/-- The numeric count and combined table field for the public
statement-alphabet serializer. -/
noncomputable def joinVertexFields :
    Program ((ℕ × ℕ) × (List ℕ × List ℕ))
      (ℕ × List ℕ) Input Fields :=
  let oldCountField := (lengthFramedList N).comp rotationField
  let wholeTableField := (appendFramedList N).comp joinVertexTables
  oldCountField.fanout wholeTableField

@[simp] theorem joinVertexFields_run
    (first second : ℕ) (tables : List ℕ × List ℕ) :
    joinVertexFields.run ((first, second), tables) =
      (tables.1.length,
        (joinVertexNumericTables first second tables).1 ++
          (joinVertexNumericTables first second tables).2) := by
  rcases tables with ⟨rotation, pairing⟩
  rfl

private theorem joinVertexFields_correct
    (input : PlanarPottsInput)
    (first second : Fin input.val.dartCount)
    (hseparate : ¬(input.val.rotationPermutation input.property.1).SameCycle
      first second)
    (hsame : (input.val.facePermutation input.property.1).SameCycle
      (input.val.rotation first) (input.val.rotation second)) :
    joinVertexFields.run
        ((first.val, second.val), numericPottsTables input) =
      numericPottsPublicFields
        (joinVertexCornersPlanarPottsInput input first second
          hseparate hsame) := by
  rw [joinVertexFields_run,
    joinVertexNumericTables_correct input first second hseparate hsame]
  simp [numericPottsPublicFields, numericPottsTables,
    joinVertexCornersPlanarPottsInput]

/-- Exact official public-word writer for the certified vertex join. -/
noncomputable def joinVertexWord :=
  publicFieldsWord.comp joinVertexFields

theorem joinVertexWord_correct
    (input : PlanarPottsInput)
    (first second : Fin input.val.dartCount)
    (hseparate : ¬(input.val.rotationPermutation input.property.1).SameCycle
      first second)
    (hsame : (input.val.facePermutation input.property.1).SameCycle
      (input.val.rotation first) (input.val.rotation second)) :
    joinVertexWord.run
        ((first.val, second.val), numericPottsTables input) =
      encodePlanarPottsInput
        (joinVertexCornersPlanarPottsInput input first second
          hseparate hsame) := by
  change publicFieldsWord.run
    (joinVertexFields.run
      ((first.val, second.val), numericPottsTables input)) = _
  rw [joinVertexFields_correct input first second hseparate hsame]
  exact publicFieldsWord_input
    (joinVertexCornersPlanarPottsInput input first second
      hseparate hsame)

/-- The complete official word is printed by a standard TM2 in time
polynomial in the two framed sites and both complete old map tables. -/
theorem joinVertexWord_public_polytime :
    Nonempty (Turing.TM2ComputableInPolyTime
      (Input).encode (id : List Alphabet → List Alphabet)
      joinVertexWord.run) := by
  obtain ⟨constant, exponent, hbound⟩ := joinVertexWord.outputSize
  let bound : Polynomial ℕ :=
    Polynomial.C constant * (Polynomial.X + 1) ^ exponent
  have hmiddle (fields : ((ℕ × ℕ) × (List ℕ × List ℕ))) :
      ((B).encode (joinVertexWord.run fields)).length ≤
        bound.eval ((Input).encode fields).length := by
    simpa [bound, BitEncoding.size,
      Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_pow] using hbound fields
  have hwitness := tm2Polytime_comp_of_output_length
    joinVertexWord.polytime
    ⟨AlphabetDecodeMachine.unbitizeAnyWitness id⟩
    bound hmiddle
  simpa [Function.comp_def] using hwitness

end Undec.Core.Holant.Problem.Potts
