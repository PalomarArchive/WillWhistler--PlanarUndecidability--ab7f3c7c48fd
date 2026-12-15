module

public import Undec.Core.Holant.Problem.PlanarPottsFacePortJoin
public import Undec.Core.Holant.Problem.PlanarPottsVertexCornerWordProgram
public import Undec.Core.Holant.Complexity.Structured.FramedListFirstIndex

/-!
# Costed numeric tables for a certified face-port join

This operation retains the two separate rotation and pairing tables.
It can therefore be composed for subsequent face joins without first
parsing an intermediate public word back into a proof-carrying input.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.Potts

open Undec.Core.Holant.Problem
open Undec.Core.Holant.Complexity.Structured

local notation "N" => natBitEncoding
local notation "NL" => listBitEncoding N
local notation "Rows" => prodBitEncoding NL NL
local notation "Sites" => prodBitEncoding N N
local notation "Input" => prodBitEncoding Sites Rows

/-- Polynomial-time update of the complete numeric map tables for a
face-port join. The ports are numbered darts in the current map. -/
noncomputable def joinFacePortTables :
    Program ((ℕ × ℕ) × (List ℕ × List ℕ))
      (List ℕ × List ℕ) Input Rows := by
  let sites : Program _ _ Input Sites :=
    projectFirst Sites Rows
  let tables : Program _ _ Input Rows :=
    projectSecond Sites Rows
  let left : Program _ _ Input N :=
    (projectFirst N N).comp sites
  let right : Program _ _ Input N :=
    (projectSecond N N).comp sites
  let rotation : Program _ _ Input NL :=
    (projectFirst NL NL).comp tables
  let first : Program _ _ Input N :=
    (firstIndexFramedList N).comp (left.fanout rotation)
  let second : Program _ _ Input N :=
    (firstIndexFramedList N).comp (right.fanout rotation)
  exact joinVertexTables.comp
    ((first.fanout second).fanout tables)

@[simp] theorem joinFacePortTables_run
    (first second : ℕ) (tables : List ℕ × List ℕ) :
    joinFacePortTables.run ((first, second), tables) =
      joinVertexNumericTables
        (tables.1.idxOf first) (tables.1.idxOf second) tables := rfl

/-- The physical numeric output is exactly the two tables of the
certified planar face-port join. -/
theorem joinFacePortTables_correct
    (input : PlanarPottsInput)
    (firstPort secondPort : Fin input.val.dartCount)
    (hseparate :
      ¬(input.val.rotationPermutation input.property.1).SameCycle
        firstPort secondPort)
    (hsame :
      (input.val.facePermutation input.property.1).SameCycle
        firstPort secondPort) :
    joinFacePortTables.run
        ((firstPort.val, secondPort.val), numericPottsTables input) =
      numericPottsTables
        (joinFacePortsPlanarPottsInput input
          firstPort secondPort hseparate hsame) := by
  rw [joinFacePortTables_run]
  change joinVertexNumericTables
    (numericPreviousDart (numericPottsTables input) firstPort.val)
    (numericPreviousDart (numericPottsTables input) secondPort.val)
    (numericPottsTables input) = _
  rw [numericPreviousDart_map, numericPreviousDart_map]
  let first := predecessorCorner input firstPort
  let second := predecessorCorner input secondPort
  have hsame' :
      (input.val.facePermutation input.property.1).SameCycle
        (input.val.rotation first) (input.val.rotation second) := by
    change (input.val.facePermutation input.property.1).SameCycle
      (input.val.rotation (predecessorCorner input firstPort))
      (input.val.rotation (predecessorCorner input secondPort))
    rw [rotation_predecessorCorner, rotation_predecessorCorner]
    exact hsame
  exact joinVertexNumericTables_correct input first second
    (predecessorCorners_separate input firstPort secondPort hseparate)
    hsame'

end Undec.Core.Holant.Problem.Potts
