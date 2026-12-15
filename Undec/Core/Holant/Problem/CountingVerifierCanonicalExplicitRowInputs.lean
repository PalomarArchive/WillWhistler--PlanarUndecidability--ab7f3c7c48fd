module

public import Undec.Core.Holant.Problem.CountingVerifierCanonicalInitialBitStreams
public import Undec.Core.Holant.Problem.CountingVerifierCanonicalCellRows

/-!
# Physical row-input streams in explicit canonical bit order

The label and state wires have fixed numeric offsets. Cell wires are
printed by the checked variable-slot arithmetic client. This program
produces one input-token stream per entry of the explicit canonical
bit list, in exactly that order, from the public source word.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.VerifierCanonicalExplicitRowInputs

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Problem.TM2CanonicalBitIndex
open Undec.Core.Holant.Problem.VerifierCanonicalCellRows
open Undec.Core.Holant.Problem.VerifierCanonicalInitialBitStreams

local notation "N" => natBitEncoding
local notation "T" => prodBitEncoding N N
local notation "L" => listBitEncoding T
local notation "R" => listBitEncoding L
local notation "B" => bitstringEncoding

/-- Fixed label and state input-wire streams. -/
noncomputable def headProgram
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm) :
    Program (List Bool) (List (List (ℕ × ℕ))) B R := by
  let labels : Program _ _ B R :=
    listFixedPrograms B L
      ((List.ofFn palette.label.symm).map
        (fun label => constant B L
          [(2, (palette.label label).val)]))
  let states : Program _ _ B R :=
    listFixedPrograms B L
      ((List.ofFn palette.state.symm).map
        (fun state => constant B L
          [(2, palette.labelCount +
            (palette.state state).val)]))
  exact (appendFramedList L).comp
    (labels.fanout states)

@[simp] theorem headProgram_run
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (source : List Bool) :
    (headProgram problem palette).run source =
      (List.ofFn palette.label.symm).map
        (fun label => [(2, (palette.label label).val)]) ++
      (List.ofFn palette.state.symm).map
        (fun state =>
          [(2, palette.labelCount +
            (palette.state state).val)]) := by
  simp [headProgram, Function.comp_def]

/-- Complete direct physical row-input stream list. -/
noncomputable def program
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm) :
    Program (List Bool) (List (List (ℕ × ℕ))) B R :=
  (appendFramedList L).comp
    ((headProgram problem palette).fanout
      (sourceCellInputs problem palette))

@[simp] theorem program_run
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (source : List Bool) :
    (program problem palette).run source =
      (headProgram problem palette).run source ++
        (sourceCellInputs problem palette).run source := rfl

/-- Every physical stream is the typed one-hot input token of the
corresponding explicit canonical bit. -/
theorem program_bitList
    (problem : CountingProblem)
    (palette : Palette problem.verifierMachine.tm)
    (source : List Bool) :
    (program problem palette).run source =
      (bitList problem.verifierMachine.tm palette
        (problem.verifierStackPolynomial.eval source.length)).map
        (fun bit =>
          [(2, (palette.wire
            (problem.verifierStackPolynomial.eval source.length)
            bit).val)]) := by
  let width := problem.verifierStackPolynomial.eval source.length
  rw [program_run, headProgram_run,
    sourceCellInputs_run]
  change _ =
    (bitList problem.verifierMachine.tm palette width).map
      (fun bit => [(2, (palette.wire width bit).val)])
  rw [← List.map_coe_finRange_eq_range,
    List.map_map, ← List.ofFn_eq_map]
  unfold bitList
  unfold Undec.Core.Holant.Problem.TM2FiniteBitCoding.BitIndex at *
  rw [List.map_append, List.map_append,
    List.map_flatten]
  simp only [List.map_map, List.map_ofFn,
    Function.comp_def]
  simp [Palette.wire_label_val,
    Palette.wire_state_val,
    Palette.wire_cell_val]
  dsimp [width]
  simp [CountingProblem.verifierStackPolynomial_eval,
    CountingProblem.verifierInputPolynomial_eval]

end Undec.Core.Holant.Problem.VerifierCanonicalExplicitRowInputs
