module

public import Undec.Core.Holant.Bridge.PottsSourceOrderedArityProgram
public import Undec.Core.Holant.Source.MapCanonicalOrbitAttachment
public import Undec.Core.Holant.Source.NumericMapVertexRepresentativesProgram
public import Undec.Core.Holant.Complexity.Structured.FramedListFirstIndex
public import Undec.Core.Holant.Complexity.Structured.Natural

/-!
# Source-paid vertex attachment codes

For each dart, the closed shape's attachment is twice its ordered
vertex number. Its canonical orbit minimum identifies that vertex;
the first index of the minimum in the distinct root row is therefore
the numeric vertex number. Every scan is paid for by framed source
tables, including the full list of dart identifiers.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Problem
open Undec.Core.Holant.Source
open Undec.Core.Holant.Algorithm.Pfaffian
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured

local notation "N" => natBitEncoding
local notation "NL" => listBitEncoding N

noncomputable def numericOrderedAttachmentCode :
    Program (List ℕ × ℕ) ℕ (prodBitEncoding NL N) N := by
  let targetFirst : Program (List ℕ × ℕ) (ℕ × List ℕ)
      (prodBitEncoding NL N) (prodBitEncoding N NL) :=
    swapProduct NL N
  let index : Program (List ℕ × ℕ) ℕ
      (prodBitEncoding NL N) N :=
    (firstIndexFramedList N).comp targetFirst
  exact add.comp (index.fanout index)

@[simp] theorem numericOrderedAttachmentCode_run
    (roots : List ℕ) (identifier : ℕ) :
    numericOrderedAttachmentCode.run (roots, identifier) =
      2 * roots.idxOf identifier := by
  simp [numericOrderedAttachmentCode, add_run]
  omega

noncomputable def pottsSourceAllVertexIdentifiersProgram :
    Program PlanarPottsInput (List ℕ)
      pottsInputBitEncoding NL :=
  numericVertexAllIdentifiers.comp
    ((projectFirst NL NL).comp pottsBitizedSourceTablesProgram)

theorem pottsSourceAllVertexIdentifiersProgram_correct
    (input : PlanarPottsInput) :
    pottsSourceAllVertexIdentifiersProgram.run input =
      List.ofFn (fun dart : Fin input.val.dartCount =>
        (Undec.Core.Holant.Algorithm.Pfaffian.permutationOrbitId
          input.val.rotation dart).val) := by
  change numericVertexAllIdentifiers.run
    (numericSuccessorTable input.val.rotation) = _
  exact numericVertexAllIdentifiers_mapCode input.val

noncomputable def pottsSourceOrderedAttachmentProgram :
    Program PlanarPottsInput (List ℕ)
      pottsInputBitEncoding NL :=
  (retainedWordRow numericOrderedAttachmentCode).comp
    (pottsSourceVertexRepresentativesProgram.fanout
      pottsSourceAllVertexIdentifiersProgram)

theorem pottsSourceOrderedAttachmentProgram_run
    (input : PlanarPottsInput) :
    pottsSourceOrderedAttachmentProgram.run input =
      (pottsSourceAllVertexIdentifiersProgram.run input).map
        (fun identifier =>
          2 * (pottsSourceVertexRepresentativesProgram.run input).idxOf
            identifier) := by
  simp [pottsSourceOrderedAttachmentProgram]

theorem pottsSourceOrderedAttachmentProgram_rawShape
    (input : PlanarPottsInput) :
    pottsSourceOrderedAttachmentProgram.run input =
      (Undec.Core.Holant.Diagram.RawShapeCode.ofShapeCode
        (pottsSourceOrderedPresentation input).toShapeCode).attach := by
  rw [pottsSourceOrderedAttachmentProgram_run,
    pottsSourceAllVertexIdentifiersProgram_correct,
    pottsSourceVertexRepresentativesProgram_certificate]
  simp only [Undec.Core.Holant.Diagram.RawShapeCode.ofShapeCode,
    List.map_ofFn, Function.comp_def]
  congr 1
  funext dart
  have hrotation : input.val.rotation =
      (input.val.rotationPermutation input.property.1 :
        Fin input.val.dartCount → Fin input.val.dartCount) :=
    funext (input.val.rotationPermutation_apply input.property.1)
  rw [hrotation,
    idxOf_map_injective _ Fin.val_injective]
  exact (input.val.canonicalOrderedAttachmentCode input.property.1 dart).symm

end Undec.Core.Holant.Bridge
