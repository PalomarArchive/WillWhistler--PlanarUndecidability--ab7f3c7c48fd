module

public import Undec.Core.Holant.Bridge.ChallengeClosedPortTableUniform
public import Undec.Core.Holant.Complexity.Structured.FramedListLength

/-!
# A uniform machine for the closed diagram's arity table

The arity of a row is the physical length of its framed port list. The
generic length scanner is mapped over both sides and their outputs are
appended. The same flat-code byte equality as for the port table transports
one machine to dependent `RawCode` for every edge count.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge.ClosedArityUniform

open Undec.Core.Holant
open Undec.Core.Holant.Statement
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured
open ClosedPortTableUniform

noncomputable def flatRowProgram :
    Program FlatRow ℕ flatRowEncoding natBitEncoding :=
  (lengthFramedList natBitEncoding).comp
    (projectSecond natBitEncoding
      (listBitEncoding natBitEncoding))

noncomputable def flatSideProgram :
    Program (List FlatRow) (List ℕ)
      (listBitEncoding flatRowEncoding)
      (listBitEncoding natBitEncoding) :=
  mapFramedList flatRowProgram

noncomputable def flatSidesProgram :
    Program (List FlatRow × List FlatRow) (List ℕ)
      flatSidesEncoding
      (listBitEncoding natBitEncoding) :=
  (appendFramedList natBitEncoding).comp
    (Program.parallel flatSideProgram flatSideProgram)

noncomputable def flatCodeProgram :
    Program (ℕ × (List FlatRow × List FlatRow))
      (List ℕ)
      flatCodeEncoding
      (listBitEncoding natBitEncoding) :=
  flatSidesProgram.comp
    (projectSecond natBitEncoding flatSidesEncoding)

private theorem flatRowProgram_flattenRow {e : ℕ}
    (row : Row e) :
    flatRowProgram.run (flattenRow row) = row.ports.length := by
  change (row.ports.map Fin.val).length = row.ports.length
  simp

theorem flatCodeProgram_run (code : RawCode) :
    flatCodeProgram.run (flattenCode code) =
      (closedRawShape code).arity := by
  change (code.left.map flattenRow).map
      (fun row => flatRowProgram.run row) ++
    (code.right.map flattenRow).map
      (fun row => flatRowProgram.run row) =
    (closedRawShape code).arity
  simp [closedRawShape, List.map_map,
    Function.comp_def, flatRowProgram_flattenRow]

/-- One standard TM2 program computes all vertex arities from encoded
raw codes, uniformly over their edge counts and including nullary rows. -/
noncomputable def program :
    Program RawCode (List ℕ)
      rawCodeBitEncoding
      (listBitEncoding natBitEncoding) where
  run := fun code => (closedRawShape code).arity
  outputSize :=
    PolynomialOutputSize.transport_encoding
      (inputMap := flattenCode)
      (function := fun code : RawCode => (closedRawShape code).arity)
      flattenCode_encode_eq
      (fun code => by rw [flatCodeProgram_run code])
      flatCodeProgram.outputSize
  polytime :=
    PolytimeComputable.transport_encoding
      (inputMap := flattenCode)
      (function := fun code : RawCode => (closedRawShape code).arity)
      flattenCode_encode_eq
      (fun code => by rw [flatCodeProgram_run code])
      flatCodeProgram.polytime

theorem closedRawShape_arity_polytime :
    PolytimeComputable rawCodeBitEncoding
      (listBitEncoding natBitEncoding)
      (fun code : RawCode => (closedRawShape code).arity) :=
  program.polytime

end Undec.Core.Holant.Bridge.ClosedArityUniform
