module

public import Undec.Core.Holant.Bridge.ChallengePaletteRawRecoveryPairingTable
public import Undec.Core.Holant.Complexity.Structured.FramedListFirstIndex
public import Undec.Core.Holant.Complexity.Structured.FramedListMap
public import Undec.Core.Holant.Complexity.Structured.RetainedWordRow

/-!
# Matched edge ranks on the true side

The machine retains the raw pairing table and the ordered false-side flag
list. For each true-side frame, it reads the paired flag and finds that flag's
first index in the false-side list. On a well-formed closed bipartite code,
the uniqueness of port flags and the canonical false-side rank theorem prove
that this index is exactly `ShapeCode.rightEdgeNumbering`.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge
open Undec.Core.Holant
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Diagram

local notation "frameEncoding" =>
  prodBitEncoding natBitEncoding
    (prodBitEncoding natBitEncoding natBitEncoding)
local notation "natRowEncoding" =>
  listBitEncoding natBitEncoding
local notation "contextEncoding" =>
  prodBitEncoding natRowEncoding natRowEncoding

/-- Project the flag field of a physical port frame. -/
noncomputable def frameFlagProgram :
    Program (ℕ × (ℕ × ℕ)) ℕ frameEncoding natBitEncoding :=
  (projectSecond natBitEncoding natBitEncoding).comp
    (projectSecond natBitEncoding
      (prodBitEncoding natBitEncoding natBitEncoding))

/-- Physical flag values on false-side ports, in edge-rank order. -/
def falseSidePortFlags
    (code : LabelledCode (fun _ => Bool × ℕ)) : List ℕ :=
  (orderedSidePhysicalPortFrames false code).map
    fun frame => frame.2.2

/-- Read the ordered false-side flag list from raw-backed code bytes. -/
noncomputable def falseSidePortFlagsProgram :
    Program (LabelledCode (fun _ => Bool × ℕ)) (List ℕ)
      closedLabelledRawBackedBitEncoding natRowEncoding :=
  ((mapFramedList frameFlagProgram).comp
    (sidePortFramesCodeProgram false)).transport
      falseSidePortFlags (fun _ => rfl)

/-- Total partner-rank lookup on arbitrary raw table lists. -/
def partnerRankByTables
    (pairing falseFlags : List ℕ)
    (frame : ℕ × (ℕ × ℕ)) : ℕ :=
  falseFlags.idxOf (pairing[frame.2.2]?.getD 0)

/-- One standard TM2 client for a true-side port frame. -/
noncomputable def partnerRankClient :
    Program ((List ℕ × List ℕ) × (ℕ × (ℕ × ℕ))) ℕ
      (prodBitEncoding contextEncoding frameEncoding)
      natBitEncoding :=
  let inputEncoding := prodBitEncoding contextEncoding frameEncoding
  let context : Program _ _ inputEncoding contextEncoding :=
    projectFirst contextEncoding frameEncoding
  let pairing : Program _ _ inputEncoding natRowEncoding :=
    (projectFirst natRowEncoding natRowEncoding).comp context
  let falseFlags : Program _ _ inputEncoding natRowEncoding :=
    (projectSecond natRowEncoding natRowEncoding).comp context
  let flag : Program _ _ inputEncoding natBitEncoding :=
    frameFlagProgram.comp
      (projectSecond contextEncoding frameEncoding)
  let partner : Program _ _ inputEncoding natBitEncoding :=
    (selectFramedListGetD natBitEncoding 0).comp
      (flag.fanout pairing)
  ((firstIndexFramedList natBitEncoding).comp
    (partner.fanout falseFlags)).transport
      (fun input => partnerRankByTables input.1.1 input.1.2 input.2)
      (fun _ => rfl)

/-- Edge names at true-side physical ports, in source row-major order. -/
def trueSidePortEdgeRanks
    (code : LabelledCode (fun _ => Bool × ℕ)) : List ℕ :=
  (orderedSidePhysicalPortFrames true code).map
    (partnerRankByTables (labelledPairingTable code)
      (falseSidePortFlags code))

/-- Uniform standard TM2 for all true-side edge names. -/
noncomputable def trueSidePortEdgeRanksProgram :
    Program (LabelledCode (fun _ => Bool × ℕ)) (List ℕ)
      closedLabelledRawBackedBitEncoding natRowEncoding :=
  ((retainedWordRow partnerRankClient).comp
    ((labelledPairingTableProgram.fanout
      falseSidePortFlagsProgram).fanout
      (sidePortFramesCodeProgram true))).transport
        trueSidePortEdgeRanks (fun _ => rfl)

/-- The false-side flag list is precisely the flags at typed port ranks. -/
theorem falseSidePortFlags_eq_ofFn
    (code : LabelledCode (fun _ => Bool × ℕ)) :
    falseSidePortFlags code =
      List.ofFn (fun index : Fin
        (orderedSidePhysicalPortFrames false code).length =>
        (code.shape.sidePortFlag (labelledVertexSide code) false
          (sidePortAtRank false code index)).val) := by
  unfold falseSidePortFlags
  calc
    (orderedSidePhysicalPortFrames false code).map
        (fun frame => frame.2.2) =
      (List.ofFn (orderedSidePhysicalPortFrames false code).get).map
        (fun frame => frame.2.2) := by rw [List.ofFn_get]
    _ = List.ofFn (fun index : Fin
        (orderedSidePhysicalPortFrames false code).length =>
        ((orderedSidePhysicalPortFrames false code).get index).2.2) := by
      rw [List.map_ofFn]
      rfl
    _ = _ := by
      apply List.ofFn_inj.mpr
      funext index
      exact congrArg (fun frame : ℕ × (ℕ × ℕ) => frame.2.2)
        (sidePortAtRank_frame false code index).symm

/-- Well-formedness makes these flag values pairwise distinct. -/
theorem falseSidePortFlags_nodup
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hwell : code.shape.WellFormed) :
    (falseSidePortFlags code).Nodup := by
  rw [falseSidePortFlags_eq_ofFn]
  apply List.nodup_ofFn_ofInjective
  intro first second heq
  have hflag :
      code.shape.sidePortFlag (labelledVertexSide code) false
        (sidePortAtRank false code first) =
      code.shape.sidePortFlag (labelledVertexSide code) false
        (sidePortAtRank false code second) := Fin.ext heq
  have hport :=
    code.shape.sidePortFlag_injective hwell
      (labelledVertexSide code) false hflag
  exact (sidePortAtRank_strictMono false code).injective
    (congrArg toLex hport)

/-- Optional indexed lookup reads the typed flag at that rank. -/
theorem falseSidePortFlags_getElem?
    (code : LabelledCode (fun _ => Bool × ℕ))
    (index : Fin (orderedSidePhysicalPortFrames false code).length) :
    (falseSidePortFlags code)[index.val]? =
      some (code.shape.sidePortFlag (labelledVertexSide code) false
        (sidePortAtRank false code index)).val := by
  unfold falseSidePortFlags
  rw [List.getElem?_map]
  rw [List.getElem?_eq_getElem index.isLt]
  exact congrArg (fun frame : ℕ × (ℕ × ℕ) =>
    some frame.2.2) (sidePortAtRank_frame false code index).symm

/-- First-occurrence lookup recovers the rank of every false-side flag. -/
theorem falseSidePortFlags_idxOf_rank
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hwell : code.shape.WellFormed)
    (index : Fin (orderedSidePhysicalPortFrames false code).length) :
    (falseSidePortFlags code).idxOf
        (code.shape.sidePortFlag (labelledVertexSide code) false
          (sidePortAtRank false code index)).val = index.val := by
  have hlt : index.val < (falseSidePortFlags code).length := by
    simp [falseSidePortFlags]
  have hidx := (falseSidePortFlags_nodup code hwell).idxOf_getElem
    index.val hlt
  have hget : (falseSidePortFlags code)[index.val] =
      (code.shape.sidePortFlag (labelledVertexSide code) false
        (sidePortAtRank false code index)).val := by
    have hopt := falseSidePortFlags_getElem? code index
    rw [List.getElem?_eq_getElem hlt] at hopt
    exact Option.some.inj hopt
  rw [hget] at hidx
  exact hidx

/-- Raw pairing-table lookup agrees with the typed numeric pairing. -/
theorem labelledPairingTable_lookup
    (code : LabelledCode (fun _ => Bool × ℕ))
    (flag : Fin code.shape.flagCount) :
    (labelledPairingTable code)[flag.val]?.getD 0 =
      (code.shape.pairing flag).val := by
  simp [labelledPairingTable, RawShapeCode.ofShapeCode]

/-- On a certified true-side port, the computed rank is the semantic edge
name used by the recovered statement code. -/
theorem partnerRankByTables_truePort
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hwell : code.shape.WellFormed)
    (hclosed : code.shape.boundaryCount = 0)
    (hbipartite :
      code.shape.IsBipartite (labelledVertexSide code))
    (position : code.shape.SidePort (labelledVertexSide code) true) :
    partnerRankByTables (labelledPairingTable code)
        (falseSidePortFlags code)
        (sidePortFrame true code position) =
      (code.shape.rightEdgeNumbering hwell
        (labelledVertexSide code) hclosed hbipartite position).val := by
  let falsePort :=
    (code.shape.bipartitePortEquiv hwell
      (labelledVertexSide code) hclosed hbipartite).symm position
  let edge :=
    (code.shape.leftEdgeNumbering (labelledVertexSide code)) falsePort
  let index : Fin (orderedSidePhysicalPortFrames false code).length :=
    Fin.cast (orderedFalsePortFrames_length_edgeCount code).symm edge
  have hcanonical : sidePortAtRank false code index = falsePort := by
    have h := falseSidePortAtEdge_eq_leftEdgeNumbering code edge
    change sidePortAtRank false code index =
      (code.shape.leftEdgeNumbering (labelledVertexSide code)).symm edge at h
    simpa [edge] using h
  have hidx := falseSidePortFlags_idxOf_rank code hwell index
  rw [hcanonical] at hidx
  unfold partnerRankByTables
  change (falseSidePortFlags code).idxOf
    ((labelledPairingTable code)[
      (code.shape.sidePortFlag (labelledVertexSide code) true position).val]?.getD 0) = _
  rw [labelledPairingTable_lookup]
  rw [code.shape.pairing_sidePortFlag_true
    hwell (labelledVertexSide code) hclosed hbipartite position]
  simpa [ShapeCode.rightEdgeNumbering, falsePort, edge, index] using hidx

/-- The same equality for a raw frame known to be in the true-side list. -/
theorem partnerRankByTables_trueFrame
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hwell : code.shape.WellFormed)
    (hclosed : code.shape.boundaryCount = 0)
    (hbipartite :
      code.shape.IsBipartite (labelledVertexSide code))
    (frame : ℕ × (ℕ × ℕ))
    (hframe : frame ∈ orderedSidePhysicalPortFrames true code) :
    partnerRankByTables (labelledPairingTable code)
        (falseSidePortFlags code) frame =
      (code.shape.rightEdgeNumbering hwell
        (labelledVertexSide code) hclosed hbipartite
        (sidePortOfFrame true code frame hframe)).val := by
  calc
    partnerRankByTables (labelledPairingTable code)
        (falseSidePortFlags code) frame =
      partnerRankByTables (labelledPairingTable code)
        (falseSidePortFlags code)
        (sidePortFrame true code
          (sidePortOfFrame true code frame hframe)) := by
        rw [sidePortOfFrame_spec]
    _ = _ := partnerRankByTables_truePort code hwell hclosed
      hbipartite _

/-- Every computed true-side edge name is in range. -/
theorem trueSidePortEdgeRanks_lt_edgeCount
    (code : LabelledCode (fun _ => Bool × ℕ))
    (hwell : code.shape.WellFormed)
    (hclosed : code.shape.boundaryCount = 0)
    (hbipartite :
      code.shape.IsBipartite (labelledVertexSide code))
    (rank : ℕ) (hrank : rank ∈ trueSidePortEdgeRanks code) :
    rank < code.shape.bipartiteEdgeCount (labelledVertexSide code) := by
  obtain ⟨frame, hframe, rfl⟩ := List.mem_map.mp hrank
  rw [partnerRankByTables_trueFrame code hwell hclosed
    hbipartite frame hframe]
  exact Fin.isLt _

theorem trueSidePortEdgeRanks_polytime :
    PolytimeComputable closedLabelledRawBackedBitEncoding
      natRowEncoding trueSidePortEdgeRanks :=
  trueSidePortEdgeRanksProgram.polytime

theorem trueSidePortEdgeRanks_polynomialOutputSize :
    PolynomialOutputSize closedLabelledRawBackedBitEncoding
      natRowEncoding trueSidePortEdgeRanks :=
  trueSidePortEdgeRanksProgram.outputSize

end Undec.Core.Holant.Bridge
