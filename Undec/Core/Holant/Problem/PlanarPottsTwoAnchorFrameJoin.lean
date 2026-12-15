module

public import Undec.Core.Holant.Problem.PlanarPottsFacePortColouringIff

/-!
# Two physical face joins for frame anchors

The existing three-port clause-disc substitution connects only its
signals. A false/reference frame must be attached afterward. This
module makes that attachment an actual two-step same-face join, with
both stage certificates and the exact pointwise colouring law.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source

/-- One physical face-port identification on a certified plane map. -/
structure FaceAnchorJoin (input : PlanarPottsInput) where
  hostPort : Fin input.val.dartCount
  cellPort : Fin input.val.dartCount
  separate : ¬(input.val.rotationPermutation input.property.1).SameCycle
    hostPort cellPort
  sameFace : (input.val.facePermutation input.property.1).SameCycle
    hostPort cellPort

namespace FaceAnchorJoin

noncomputable def output {input : PlanarPottsInput}
    (join : FaceAnchorJoin input) : PlanarPottsInput :=
  joinFacePortsPlanarPottsInput input
    join.hostPort join.cellPort join.separate join.sameFace

@[simp] theorem output_dartCount {input : PlanarPottsInput}
    (join : FaceAnchorJoin input) :
    join.output.val.dartCount = input.val.dartCount := rfl

theorem proper_iff {input : PlanarPottsInput}
    (join : FaceAnchorJoin input)
    (colour : Fin input.val.dartCount → Fin 3) :
    ProperThreeColouring join.output.val colour ↔
      ProperThreeColouring input.val colour ∧
        colour join.hostPort = colour join.cellPort :=
  properThreeColouring_joinFacePorts_iff input
    join.hostPort join.cellPort join.separate join.sameFace colour

end FaceAnchorJoin

/-- The second frame join is checked in the map obtained after the
first. Both joins retain the same numbered dart carrier. -/
structure TwoAnchorFrameJoin (input : PlanarPottsInput) where
  falseJoin : FaceAnchorJoin input
  referenceJoin : FaceAnchorJoin falseJoin.output

namespace TwoAnchorFrameJoin

noncomputable def output {input : PlanarPottsInput}
    (joins : TwoAnchorFrameJoin input) : PlanarPottsInput :=
  joins.referenceJoin.output

@[simp] theorem output_dartCount {input : PlanarPottsInput}
    (joins : TwoAnchorFrameJoin input) :
    joins.output.val.dartCount = input.val.dartCount := rfl

/-- The physical joined map filters the old proper colourings by
exactly the two named anchor equalities, with no extra colours. -/
theorem proper_iff {input : PlanarPottsInput}
    (joins : TwoAnchorFrameJoin input)
    (colour : Fin input.val.dartCount → Fin 3) :
    ProperThreeColouring joins.output.val colour ↔
      ProperThreeColouring input.val colour ∧
        colour joins.falseJoin.hostPort =
          colour joins.falseJoin.cellPort ∧
        colour joins.referenceJoin.hostPort =
          colour joins.referenceJoin.cellPort := by
  constructor
  · intro hproper
    obtain ⟨hfirst, hreference⟩ :=
      (joins.referenceJoin.proper_iff colour).mp hproper
    obtain ⟨hbase, hfalse⟩ :=
      (joins.falseJoin.proper_iff colour).mp hfirst
    exact ⟨hbase, hfalse, hreference⟩
  · rintro ⟨hbase, hfalse, hreference⟩
    apply (joins.referenceJoin.proper_iff colour).mpr
    exact ⟨(joins.falseJoin.proper_iff colour).mpr
      ⟨hbase, hfalse⟩, hreference⟩

end TwoAnchorFrameJoin

end Undec.Core.Holant.Problem
