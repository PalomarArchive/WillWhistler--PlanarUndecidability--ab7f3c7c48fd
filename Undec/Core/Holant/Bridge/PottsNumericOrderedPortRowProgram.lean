module

public import Undec.Core.Holant.Bridge.PottsNumericOrbitPowerProgram
public import Undec.Core.Holant.Complexity.Structured.FramedListDedup

/-!
# Costed cyclic row from one numbered vertex seed

The caller supplies a complete successor table and a seed. We run
every source-paid orbit power, then remove repeated darts while
preserving their first occurrence. On a permutation table this is
the seed's cyclic orbit in successor order. The exact mathematical
orbit-list comparison is kept separate from the physical writer.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured

local notation "N" => natBitEncoding
local notation "NL" => listBitEncoding N
local notation "NN" => prodBitEncoding N N
local notation "Input" => prodBitEncoding NL N

/-- One indexed source-table position becomes one bounded orbit
power of the retained seed. -/
noncomputable def numericIndexedOrderedPort :
    Program ((List ℕ × ℕ) × (ℕ × ℕ)) ℕ
      (prodBitEncoding Input NN) N := by
  let context : Program _ _ _ Input := projectFirst Input NN
  let indexed : Program _ _ _ NN := projectSecond Input NN
  let table : Program _ _ _ NL := (projectFirst NL N).comp context
  let seed : Program _ _ _ N := (projectSecond NL N).comp context
  let index : Program _ _ _ N := (projectFirst N N).comp indexed
  exact numericOrbitPowerCapped.comp
    (table.fanout (seed.fanout index))

@[simp] theorem numericIndexedOrderedPort_run
    (table : List ℕ) (seed index value : ℕ) :
    numericIndexedOrderedPort.run
        ((table, seed), (index, value)) =
      numericOrbitPowerCapped.run (table, (seed, index)) :=
  rfl

/-- A standard TM2 prints one source-paid cyclic port row from its
physical successor table and selected seed. -/
noncomputable def numericOrderedPortRow :
    Program (List ℕ × ℕ) (List ℕ) Input NL := by
  let table : Program _ _ Input NL := projectFirst NL N
  let indexed : Program _ _ Input (listBitEncoding NN) :=
    (enumerateFramedList N).comp table
  let powers : Program _ _ Input NL :=
    (retainedWordRow numericIndexedOrderedPort).comp
      ((Program.identity Input).fanout indexed)
  exact (dedupFramedList N).comp powers

theorem numericOrderedPortRow_run
    (table : List ℕ) (seed : ℕ) :
    numericOrderedPortRow.run (table, seed) =
      (dedupFramedList N).run
        (table.mapIdx fun index _ =>
          numericOrbitPowerCapped.run (table, (seed, index))) := by
  simp only [numericOrderedPortRow, Program.comp_run,
    Program.fanout_run, Program.identity_run,
    retainedWordRow_run, enumerateFramedList_run]
  rw [List.mapIdx_eq_ofFn, List.map_ofFn,
    List.mapIdx_eq_ofFn]
  rfl

/-- The writer never repeats a dart in the printed row, including on
malformed successor tables. -/
theorem numericOrderedPortRow_nodup
    (table : List ℕ) (seed : ℕ) :
    (numericOrderedPortRow.run (table, seed)).Nodup := by
  rw [numericOrderedPortRow_run]
  exact dedupFramedList_run_nodup N _

end Undec.Core.Holant.Bridge
