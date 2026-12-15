module

public import Undec.Core.Holant.Algorithm.Pfaffian.NumericOrbitScanFold
public import Undec.Core.Holant.Complexity.Structured.FramedListRepeat

/-!
# Source-capped numeric orbit powers

An ordered port row follows the inverse rotation from one canonical
seed. This physical program computes its `k`th successor, with `k`
capped by the actual framed table length. The cap prevents a binary
index from asking a two-tape machine to perform exponentially many
steps on malformed inputs. Later callers use physically enumerated
indices below the table length, where the cap is exact.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Algorithm.Pfaffian
open Undec.Core.Holant.Complexity.TM2ThreadedListFold

local notation "N" => natBitEncoding
local notation "NL" => listBitEncoding N
local notation "NN" => prodBitEncoding N N
local notation "Input" => prodBitEncoding NL NN

/-- The `min k table.length`-th successor from a supplied seed,
executed by the audited source-table orbit scan. -/
noncomputable def numericOrbitPowerCapped :
    Program (List ℕ × (ℕ × ℕ)) ℕ Input N := by
  let table : Program _ _ Input NL := projectFirst NL NN
  let params : Program _ _ Input NN := projectSecond NL NN
  let seed : Program _ _ Input N := (projectFirst N N).comp params
  let index : Program _ _ Input N := (projectSecond N N).comp params
  let bound : Program _ _ Input unaryNatBitEncoding :=
    (framedListLengthUnary N).comp table
  let markers : Program _ _ Input
      (listBitEncoding unitBitEncoding) :=
    (boundedReplicateValue unitBitEncoding).comp
      ((constant Input unitBitEncoding ()).fanout
        (index.fanout bound))
  let initial : Program _ _ Input (prodBitEncoding NL NN) :=
    table.fanout (seed.fanout seed)
  let scanned : Program _ _ Input (prodBitEncoding NL NN) :=
    numericOrbitScanFoldProgram.comp (initial.fanout markers)
  exact ((projectFirst N N).comp
    (projectSecond NL NN)).comp scanned

theorem numericOrbitPowerCapped_run
    (table : List ℕ) (seed index : ℕ) :
    numericOrbitPowerCapped.run (table, (seed, index)) =
      (stateAfter numericOrbitMarkerStep
        (table, (seed, seed))
        (List.replicate (min index table.length) ())).2.1 := by
  simp [numericOrbitPowerCapped, boundedReplicateValue_run,
    framedListLengthUnary_run]

end Undec.Core.Holant.Bridge
