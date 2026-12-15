module

public import Undec.Core.Holant.Bridge.ChallengePaletteRawRecoveryRightEdgeRanks
public import Undec.Core.Holant.Bridge.ChallengePaletteRawRecovery
public import Undec.Core.Holant.Complexity.Structured.Conditional
public import Undec.Core.Holant.Complexity.Structured.FramedList

/-!
# Reversed edge-rank rows

Each source row lists its physical port flags. The false-side client looks
up each flag in the ordered false-side flag list. The true-side client first
uses the pairing table. Both results are then reversed to match the
statement's port-order convention. The standard TM2 is a retained-row map
followed by framed-list reversal.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge
open Undec.Core.Holant
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Diagram

local notation "natRowEncoding" =>
  listBitEncoding natBitEncoding
local notation "contextEncoding" =>
  prodBitEncoding natRowEncoding natRowEncoding
local notation "retainedEncoding" =>
  prodBitEncoding boolBitEncoding contextEncoding

/-- Total edge-rank lookup for one physical flag. -/
def rankFlagByTables
    (side : Bool) (pairing falseFlags : List ℕ)
    (flag : ℕ) : ℕ :=
  if side then falseFlags.idxOf (pairing[flag]?.getD 0)
  else falseFlags.idxOf flag

/-- Standard TM2 client for one physical flag and a retained table context. -/
noncomputable def rankFlagClient :
    Program ((Bool × (List ℕ × List ℕ)) × ℕ) ℕ
      (prodBitEncoding retainedEncoding natBitEncoding)
      natBitEncoding :=
  let inputEncoding := prodBitEncoding retainedEncoding natBitEncoding
  let retained : Program _ _ inputEncoding retainedEncoding :=
    projectFirst retainedEncoding natBitEncoding
  let side : Program _ _ inputEncoding boolBitEncoding :=
    (projectFirst boolBitEncoding contextEncoding).comp retained
  let context : Program _ _ inputEncoding contextEncoding :=
    (projectSecond boolBitEncoding contextEncoding).comp retained
  let pairing : Program _ _ inputEncoding natRowEncoding :=
    (projectFirst natRowEncoding natRowEncoding).comp context
  let falseFlags : Program _ _ inputEncoding natRowEncoding :=
    (projectSecond natRowEncoding natRowEncoding).comp context
  let flag : Program _ _ inputEncoding natBitEncoding :=
    projectSecond retainedEncoding natBitEncoding
  let falseRank : Program _ _ inputEncoding natBitEncoding :=
    (firstIndexFramedList natBitEncoding).comp
      (flag.fanout falseFlags)
  let trueRank : Program _ _ inputEncoding natBitEncoding :=
    (firstIndexFramedList natBitEncoding).comp
      (((selectFramedListGetD natBitEncoding 0).comp
        (flag.fanout pairing)).fanout falseFlags)
  ((selectByBool natBitEncoding).comp
    (side.fanout (trueRank.fanout falseRank))).transport
      (fun input => rankFlagByTables input.1.1 input.1.2.1
        input.1.2.2 input.2)
      (fun _ => rfl)

/-- Edge-rank row in the statement's reversed physical-port order. -/
def rankPortRowByTables
    (side : Bool) (pairing falseFlags row : List ℕ) : List ℕ :=
  (row.map (rankFlagByTables side pairing falseFlags)).reverse

/-- Standard TM2 for the complete reversed edge-rank row. -/
noncomputable def rankPortRowProgram :
    Program ((Bool × (List ℕ × List ℕ)) × List ℕ)
      (List ℕ)
      (prodBitEncoding retainedEncoding natRowEncoding)
      natRowEncoding :=
  ((reverseFramedList natBitEncoding).comp
    (retainedWordRow rankFlagClient)).transport
      (fun input => rankPortRowByTables input.1.1
        input.1.2.1 input.1.2.2 input.2)
      (fun _ => rfl)

/-- False-side flag lookup agrees with semantic left edge numbering. -/
theorem rankFlagByTables_falsePort
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hwell : code.shape.WellFormed)
    (position : code.shape.SidePort (labelledVertexSide code) false) :
    rankFlagByTables false (labelledPairingTable code)
        (falseSidePortFlags code)
        (code.shape.sidePortFlag (labelledVertexSide code) false
          position).val =
      (code.shape.leftEdgeNumbering (labelledVertexSide code)
        position).val := by
  let edge := code.shape.leftEdgeNumbering
    (labelledVertexSide code) position
  let index : Fin (orderedSidePhysicalPortFrames false code).length :=
    Fin.cast (orderedFalsePortFrames_length_edgeCount code).symm edge
  have hcanonical : sidePortAtRank false code index = position := by
    have h := falseSidePortAtEdge_eq_leftEdgeNumbering code edge
    change sidePortAtRank false code index =
      (code.shape.leftEdgeNumbering (labelledVertexSide code)).symm edge at h
    simpa [edge] using h
  have hidx := falseSidePortFlags_idxOf_rank code hwell index
  rw [hcanonical] at hidx
  simpa [rankFlagByTables, edge, index] using hidx

/-- True-side flag lookup agrees with semantic right edge numbering. -/
theorem rankFlagByTables_truePort
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hwell : code.shape.WellFormed)
    (hclosed : code.shape.boundaryCount = 0)
    (hbipartite : code.shape.IsBipartite (labelledVertexSide code))
    (position : code.shape.SidePort (labelledVertexSide code) true) :
    rankFlagByTables true (labelledPairingTable code)
        (falseSidePortFlags code)
        (code.shape.sidePortFlag (labelledVertexSide code) true
          position).val =
      (code.shape.rightEdgeNumbering hwell
        (labelledVertexSide code) hclosed hbipartite
        position).val := by
  change partnerRankByTables (labelledPairingTable code)
    (falseSidePortFlags code) (sidePortFrame true code position) = _
  exact partnerRankByTables_truePort code hwell hclosed
    hbipartite position

/-- The reversed false-side machine row matches the recovered statement
row after erasing only the edge-index bounds. -/
theorem rankPortRowByTables_falseVertex
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hwell : code.shape.WellFormed)
    (vertex : {vertex : Fin code.shape.vertexCount //
      labelledVertexSide code vertex = false}) :
    rankPortRowByTables false (labelledPairingTable code)
        (falseSidePortFlags code)
        ((List.ofFn (code.shape.portFlag vertex.val)).map Fin.val) =
      (recoverFalseRow code vertex).ports.map Fin.val := by
  simp [rankPortRowByTables, List.map_ofFn,
    reverseOfFnRev, recoverFalseRow]
  funext port
  change rankFlagByTables false (labelledPairingTable code)
      (falseSidePortFlags code)
      (code.shape.sidePortFlag (labelledVertexSide code) false
        ⟨vertex, Fin.rev port⟩).val = _
  exact rankFlagByTables_falsePort code hwell ⟨vertex, Fin.rev port⟩

/-- The analogous equality for true-side recovered rows. -/
theorem rankPortRowByTables_trueVertex
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hwell : code.shape.WellFormed)
    (hclosed : code.shape.boundaryCount = 0)
    (hbipartite : code.shape.IsBipartite (labelledVertexSide code))
    (vertex : {vertex : Fin code.shape.vertexCount //
      labelledVertexSide code vertex = true}) :
    rankPortRowByTables true (labelledPairingTable code)
        (falseSidePortFlags code)
        ((List.ofFn (code.shape.portFlag vertex.val)).map Fin.val) =
      (recoverTrueRow code hwell hclosed hbipartite vertex).ports.map
        Fin.val := by
  simp [rankPortRowByTables, List.map_ofFn,
    reverseOfFnRev, recoverTrueRow]
  funext port
  change rankFlagByTables true (labelledPairingTable code)
      (falseSidePortFlags code)
      (code.shape.sidePortFlag (labelledVertexSide code) true
        ⟨vertex, Fin.rev port⟩).val = _
  exact rankFlagByTables_truePort code hwell hclosed hbipartite
    ⟨vertex, Fin.rev port⟩

end Undec.Core.Holant.Bridge
