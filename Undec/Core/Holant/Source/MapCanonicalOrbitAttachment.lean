module

public import Undec.Core.Holant.Source.MapCanonicalOrbitRows
public import Undec.Core.Holant.Diagram.Encoding

/-!
# Canonical vertex attachments from orbit minima

The closed shape's vertex index is the position of its rotation-orbit
minimum in the canonical seed list. Thus the raw attachment entry is
twice that physically searchable position.
-/

@[expose] public section

namespace Undec.Core.Holant.Source

open Undec.Core.Holant.Diagram
open Undec.Core.Holant.Algorithm.Pfaffian

theorem idxOf_map_injective
    {α β : Type} [BEq α] [LawfulBEq α]
    [BEq β] [LawfulBEq β]
    (f : α → β) (hf : Function.Injective f)
    (row : List α) (target : α) :
    (row.map f).idxOf (f target) = row.idxOf target := by
  induction row with
  | nil => simp
  | cons head tail ih =>
      by_cases h : head = target
      · subst target
        simp
      · have hne : f head ≠ f target := fun heq => h (hf heq)
        simp [h, hne, ih]

theorem MapCode.canonicalOrderedAttachmentCode
    (code : MapCode) (hwell : code.WellFormed)
    (dart : Fin code.dartCount) :
    RawShapeCode.attachmentCode
        ((code.canonicalOrderedRowsCertificate hwell).toPresentation.toShapeCode.attach dart) =
      2 * (canonicalOrbitSeeds (code.rotationPermutation hwell)).idxOf
        (permutationOrbitId (code.rotationPermutation hwell) dart) := by
  let certificate := code.canonicalOrderedRowsCertificate hwell
  let presentation := certificate.toPresentation
  let slot := presentation.flagEquiv.symm dart
  let vertex := slot.1
  have hflag : presentation.flagEquiv slot = dart :=
    presentation.flagEquiv.apply_symm_apply dart
  have hroot :
      permutationOrbitId (code.rotationPermutation hwell) dart =
        (canonicalOrbitSeeds (code.rotationPermutation hwell)).get
          (vertex.cast (List.length_map
            (as := canonicalOrbitSeeds (code.rotationPermutation hwell))
            (MapCode.orbitPortList
              (code.rotationPermutation hwell).symm))) := by
    rw [← hflag]
    exact canonicalOrbitRows_get_root
      (code.rotationPermutation hwell) vertex _
        (List.get_mem _ _)
  have hindex := List.get_idxOf (canonicalOrbitSeeds_nodup
    (code.rotationPermutation hwell))
      (vertex.cast (List.length_map
        (as := canonicalOrbitSeeds (code.rotationPermutation hwell))
        (MapCode.orbitPortList
          (code.rotationPermutation hwell).symm)))
  change 2 * vertex.val = _
  rw [hroot, hindex]
  simp [Fin.cast]

end Undec.Core.Holant.Source
