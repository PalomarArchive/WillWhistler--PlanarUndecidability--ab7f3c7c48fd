module

public import Undec.Core.Holant.Problem.PottsMedialNumericWriterCorrect
public import Undec.Core.Holant.Problem.PlanarPottsDartExpansionNumericProgram
public import Undec.Core.Holant.Bridge.PottsBitizedSourceTablesProgram
public import Undec.Core.Holant.Complexity.Structured.NaturalMultiplication

/-!
# Source-paid numeric medial turn row

The first-index scan of the physical rotation table supplies the
preceding dart. Arithmetic then prints both edge numbers of one binary
equality turn, at a fixed cable width and right-shore palette label.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.PottsMedial

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Bridge
open Undec.Core.Holant.Complexity.Structured

local notation "N" => natBitEncoding
local notation "NN" => prodBitEncoding N N
local notation "NNN" => prodBitEncoding N NN
local notation "Entry" =>
  prodBitEncoding pottsInputBitEncoding NN

/-- Standard-TM2 arithmetic for `((2*dart+role)*u+strand)` at fixed
width `u`. -/
noncomputable def numericCableEdgeProgram (u : ℕ) :
    Program (ℕ × (ℕ × ℕ)) ℕ NNN N := by
  let cableDart := projectFirst N NN
  let cableRole := (projectFirst N N).comp (projectSecond N NN)
  let cableStrand := (projectSecond N N).comp (projectSecond N NN)
  let doubled := Potts.numericDoubleProgram.comp cableDart
  let base := add.comp (doubled.fanout cableRole)
  let scaled := multiplication.comp
    (base.fanout (constant NNN N u))
  exact (add.comp (scaled.fanout cableStrand)).transport
    (fun input => numericCableEdge u input.1 input.2.1 input.2.2)
    (by
      intro input
      rcases input with ⟨dart, role, strand⟩
      simp [doubled, base, scaled, numericCableEdge,
        cableDart, cableRole, cableStrand])

@[simp] theorem numericCableEdgeProgram_run
    (u dart role strand : ℕ) :
    (numericCableEdgeProgram u).run (dart, (role, strand)) =
      numericCableEdge u dart role strand := rfl

/-- Source-paid binary equality row for one dart and one strand. -/
noncomputable def numericTurnRowProgram
    (u turnLabel : ℕ) :
    Program (PlanarPottsInput × (ℕ × ℕ)) NumericRow
      Entry numericRowBitEncoding := by
  let turnSource := projectFirst pottsInputBitEncoding NN
  let turnSite := projectSecond pottsInputBitEncoding NN
  let turnDart := (projectFirst N N).comp turnSite
  let turnStrand := (projectSecond N N).comp turnSite
  let turnTables := pottsBitizedSourceTablesProgram.comp turnSource
  let turnPrevious := Potts.numericEntryPreviousProgram.comp
    (turnTables.fanout turnSite)
  let first := (numericCableEdgeProgram u).comp
    (turnDart.fanout
      ((constant Entry N 0).fanout turnStrand))
  let second := (numericCableEdgeProgram u).comp
    (turnPrevious.fanout
      ((constant Entry N 1).fanout turnStrand))
  let ports := Potts.numericPairPortsProgram.comp
    (first.fanout second)
  exact ((constant Entry N turnLabel).fanout ports).transport
    (fun input => numericTurnRow (Potts.numericPottsTables input.1)
      u turnLabel input.2.1 input.2.2)
    (by
      intro input
      rcases input with ⟨source, dart, strand⟩
      simp [first, second, ports, turnDart, turnStrand,
        turnPrevious, turnTables, turnSite, turnSource,
        numericTurnRow, numericTurnPorts,
        Potts.numericEntryPreviousProgram_run])

@[simp] theorem numericTurnRowProgram_run
    (u turnLabel : ℕ) (source : PlanarPottsInput)
    (dart strand : ℕ) :
    (numericTurnRowProgram u turnLabel).run
        (source, (dart, strand)) =
      numericTurnRow (Potts.numericPottsTables source)
        u turnLabel dart strand := rfl

end Undec.Core.Holant.Problem.PottsMedial
