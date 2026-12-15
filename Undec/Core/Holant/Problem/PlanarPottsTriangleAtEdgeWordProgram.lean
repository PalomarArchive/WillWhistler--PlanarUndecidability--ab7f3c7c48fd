module

public import Undec.Core.Holant.Problem.PlanarPottsTwoCornerTablesProgram
public import Undec.Core.Holant.Problem.PlanarPottsTwoCornerWordProgram
public import Undec.Core.Holant.Problem.PlanarPottsTriangleAtEdgeColouring

/-!
# Physical triangle-completion writer

The source supplies an oriented dart and a predecessor at the other
endpoint. A framed TM2 first inserts a pendant edge, then joins its
leaf to the predecessor corner. The table variant retains both numeric
rows for composition; the word variant prints the exact official public
Potts encoding. Correctness assumes the supplied predecessor certifies
the intended edge, which also certifies planarity of the output.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.Potts

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured

local notation "N" => natBitEncoding
local notation "NL" => listBitEncoding N
local notation "Rows" => prodBitEncoding NL NL
local notation "Sites" => prodBitEncoding N N
local notation "Input" => prodBitEncoding Sites Rows

private noncomputable def sitesField :
    Program ((ℕ × ℕ) × (List ℕ × List ℕ)) (ℕ × ℕ) Input Sites :=
  projectFirst Sites Rows

private noncomputable def siteField :
    Program ((ℕ × ℕ) × (List ℕ × List ℕ)) ℕ Input N :=
  (projectFirst N N).comp sitesField

private noncomputable def predecessorField :
    Program ((ℕ × ℕ) × (List ℕ × List ℕ)) ℕ Input N :=
  (projectSecond N N).comp sitesField

private noncomputable def tablesField :
    Program ((ℕ × ℕ) × (List ℕ × List ℕ)) (List ℕ × List ℕ)
      Input Rows :=
  projectSecond Sites Rows

private noncomputable def oldCount :
    Program ((ℕ × ℕ) × (List ℕ × List ℕ)) ℕ Input N :=
  (lengthFramedList N).comp ((projectFirst NL NL).comp tablesField)

private noncomputable def joinedSites :
    Program ((ℕ × ℕ) × (List ℕ × List ℕ)) (ℕ × ℕ)
      Input Sites :=
  (successor.comp oldCount).fanout predecessorField

private noncomputable def pendantRows :
    Program ((ℕ × ℕ) × (List ℕ × List ℕ)) (List ℕ × List ℕ)
      Input Rows :=
  pendantTables.comp (siteField.fanout tablesField)

/-- Standard TM2 retaining separate rows after triangle completion. -/
@[no_expose] noncomputable def triangleAtEdgeTables :
    Program ((ℕ × ℕ) × (List ℕ × List ℕ)) (List ℕ × List ℕ)
      Input Rows :=
  twoCornerTables.comp (joinedSites.fanout pendantRows)

@[simp]
theorem triangleAtEdgeTables_run (site predecessor : ℕ)
    (tables : List ℕ × List ℕ) :
    triangleAtEdgeTables.run ((site, predecessor), tables) =
      twoCornerNumericTables (tables.1.length + 1) predecessor
        (pendantNumericTables site tables) := by
  rcases tables with ⟨rotation, pairing⟩
  change twoCornerTables.run
      ((rotation.length + 1, predecessor),
        pendantNumericTables site (rotation, pairing)) = _
  exact twoCornerTables_run _ _ _

/-- Standard TM2 printing the literal public word of the completed
triangle. -/
@[no_expose] noncomputable def triangleAtEdgeWord :=
  twoCornerWord.comp (joinedSites.fanout pendantRows)

@[simp]
theorem triangleAtEdgeWord_run (site predecessor : ℕ)
    (tables : List ℕ × List ℕ) :
    triangleAtEdgeWord.run ((site, predecessor), tables) =
      twoCornerWord.run
        ((tables.1.length + 1, predecessor),
          pendantNumericTables site tables) := by
  rcases tables with ⟨rotation, pairing⟩
  rfl

/-- The table program agrees with the two-stage certified map. -/
theorem triangleAtEdgeTables_correct
    (input : PlanarPottsInput)
    (site predecessor : Fin input.val.dartCount)
    (hpredecessor : input.val.rotation predecessor =
      input.val.pairing site)
    (hother : predecessor ≠ site) :
    triangleAtEdgeTables.run
        ((site.val, predecessor.val), numericPottsTables input) =
      numericPottsTables
        (triangleAtEdgePlanarPottsInput input site predecessor
          hpredecessor hother) := by
  let first := pendantPlanarPottsInput input site
  let corner1 : Fin first.val.dartCount := pendantLeafDart input.val
  let corner2 : Fin first.val.dartCount :=
    pendantOldDart input.val predecessor
  have hdistinct : corner1 ≠ corner2 :=
    triangleAtEdge_distinctCorners input.val site predecessor
  have hsame :
      (first.val.facePermutation first.property.1).SameCycle
        (first.val.rotation corner1) (first.val.rotation corner2) :=
    triangleAtEdge_sameFace input.val input.property.1
      site predecessor hpredecessor hother
  have hpend := pendantNumericTables_correct input site
  have hjoin := twoCornerNumericTables_correct first corner1 corner2
    hdistinct hsame
  rw [triangleAtEdgeTables_run]
  have hlength : (numericPottsTables input).1.length =
      input.val.dartCount := by simp [numericPottsTables]
  rw [hlength, hpend]
  exact hjoin

/-- The physical output is exactly the official public word, including
the new dart count and both complete tables. -/
theorem triangleAtEdgeWord_correct
    (input : PlanarPottsInput)
    (site predecessor : Fin input.val.dartCount)
    (hpredecessor : input.val.rotation predecessor =
      input.val.pairing site)
    (hother : predecessor ≠ site) :
    triangleAtEdgeWord.run
        ((site.val, predecessor.val), numericPottsTables input) =
      encodePlanarPottsInput
        (triangleAtEdgePlanarPottsInput input site predecessor
          hpredecessor hother) := by
  let first := pendantPlanarPottsInput input site
  let corner1 : Fin first.val.dartCount := pendantLeafDart input.val
  let corner2 : Fin first.val.dartCount :=
    pendantOldDart input.val predecessor
  have hdistinct : corner1 ≠ corner2 :=
    triangleAtEdge_distinctCorners input.val site predecessor
  have hsame :
      (first.val.facePermutation first.property.1).SameCycle
        (first.val.rotation corner1) (first.val.rotation corner2) :=
    triangleAtEdge_sameFace input.val input.property.1
      site predecessor hpredecessor hother
  have hpend := pendantNumericTables_correct input site
  have hjoin := twoCornerWord_correct first corner1 corner2
    hdistinct hsame
  rw [triangleAtEdgeWord_run]
  have hlength : (numericPottsTables input).1.length =
      input.val.dartCount := by simp [numericPottsTables]
  rw [hlength, hpend]
  exact hjoin

end Undec.Core.Holant.Problem.Potts
