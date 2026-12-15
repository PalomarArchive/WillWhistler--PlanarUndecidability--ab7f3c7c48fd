module

public import Undec.Core.Holant.Problem.PlanarPottsRadialSourceLeafEntryProgram

/-!
# Costed source-rotation leaf pair entry

The left endpoint belongs to a displayed source dart. Its partner is
the right endpoint belonging to that dart's source-rotation successor.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open Undec.Core.Holant.Bridge
open Undec.Core.Holant.Complexity.Structured

local notation "N" => natBitEncoding
local notation "U" => unaryNatBitEncoding
local notation "NL" => listBitEncoding N
local notation "Site" => prodBitEncoding N N
local notation "Source" =>
  prodBitEncoding pottsInputBitEncoding U
local notation "Input" => prodBitEncoding Source Site

/-- One source-indexed pair of physical tile-leaf numbers. -/
noncomputable def radialSourcePairEntryProgram :
    Program ((PlanarPottsInput × ℕ) × (ℕ × ℕ))
      (ℕ × ℕ) Input Site :=
  let sourceWidth := projectFirst Source Site
  let site := projectSecond Source Site
  let pairSource := (projectFirst pottsInputBitEncoding U).comp sourceWidth
  let pairDart := (projectFirst N N).comp site
  let pairIndex := (projectSecond N N).comp site
  let pairRotationRow := (projectFirst NL NL).comp
    (pottsBitizedSourceTablesProgram.comp pairSource)
  let pairNextDart := (selectFramedListGetD N 0).comp
    (pairDart.fanout pairRotationRow)
  let pairRightSite := pairNextDart.fanout pairIndex
  let associate := associateRightProduct Source Site boolBitEncoding
  let pairLeftLeaf := radialSourceLeafEntryProgram.comp
    (associate.comp ((Program.identity Input).fanout
      (constant Input boolBitEncoding false)))
  let pairRightLeaf := radialSourceLeafEntryProgram.comp
    (associate.comp ((sourceWidth.fanout pairRightSite).fanout
      (constant Input boolBitEncoding true)))
  pairLeftLeaf.fanout pairRightLeaf

theorem radialSourcePairEntryProgram_run
    (source : PlanarPottsInput) (k dart index : ℕ) :
    radialSourcePairEntryProgram.run
        ((source, k), (dart, index)) =
      (radialSourceLeafEntryProgram.run
        ((source, k), ((dart, index), false)),
       radialSourceLeafEntryProgram.run
        ((source, k),
          (((Potts.numericPottsTables source).1[dart]?.getD 0,
            index), true))) := by
  simp [radialSourcePairEntryProgram]

/-- The printed pair is the semantic source-rotation leaf pair on
every valid source dart and width index. -/
theorem radialSourcePairEntryProgram_correct
    (source : PlanarPottsInput) (k : ℕ) (hk : 0 < k)
    (dart : Fin source.val.dartCount) (index : Fin k) :
    radialSourcePairEntryProgram.run
        ((source, k), (dart.val, index.val)) =
      ((radialIndexedLeafPair source.val source.property.1
        k hk (dart, index)).1.val,
       (radialIndexedLeafPair source.val source.property.1
        k hk (dart, index)).2.val) := by
  have hrotation :
      ((Potts.numericPottsTables source).1[dart.val]?.getD 0) =
        (source.val.rotation dart).val := by
    simp [Potts.numericPottsTables]
  rw [radialSourcePairEntryProgram_run, hrotation,
    radialSourceLeafEntryProgram_correct source k hk dart index false,
    radialSourceLeafEntryProgram_correct source k hk
      (source.val.rotation dart) index true]
  rfl

end Undec.Core.Holant.Problem
