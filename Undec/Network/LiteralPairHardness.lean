module

public import Undec.Network.SelectorSubstitution
public import Undec.Network.PresentationHardness
public import Undec.Statement.Complexity
public import Undec.Core.Holant.Bridge.PaletteLabelTableHardness

/-! Relabel a hard pair of literal tensors and substitute a realized site. -/

@[expose] public section

namespace Undec

open Core.Holant

/-- A hard literal site and wire give a hard target when the wire is listed
and a fixed planar gadget realizes the site up to a nonzero scalar. -/
theorem Presentation.truthTableHard_of_literalPair {q : ℕ} (P : Presentation q)
    (finite : P.palette.equalities = false) (site wire : Signature P.K q)
    (j : Fin P.palette.right.length) (hj : P.palette.right.get j = wire)
    (hard : Statement.IsSharpPHard (P.toHolant.withPalette ⟨[site.toHolant], [wire.toHolant]⟩))
    (cap : Bridge.FixedPaletteSubstitution P.toHolant [site.toHolant] []) : TruthTableHard P := by
  let target := P.appendLeft site
  let source := P.toHolant.withPalette ⟨[site.toHolant], [wire.toHolant]⟩
  let i : Fin target.palette.left.length := ⟨P.palette.left.length, by simp [target, Presentation.appendLeft]⟩
  let i' : Fin target.toHolant.palette.left.length := i.cast (List.length_map _).symm
  let j' : Fin target.toHolant.palette.right.length := j.cast (List.length_map _).symm
  have hl : target.palette.left.get i = site := appendedLeft_get _ _ _
  have hl' : target.toHolant.palette.left.get i' = site.toHolant :=
    (List.getElem_map Signature.toHolant).trans (congrArg Signature.toHolant hl)
  have hr' : target.toHolant.palette.right.get j' = wire.toHolant :=
    (List.getElem_map Signature.toHolant).trans (congrArg Signature.toHolant hj)
  let labels : Statement.PaletteLabelTable source.palette target.toHolant.palette :=
    singletonPaletteLabels source.palette target.toHolant.palette site.toHolant wire.toHolant
      rfl rfl i' j' hl' hr'
  have targetHard : Statement.IsSharpPHard target.toHolant :=
    Bridge.isSharpPHard_mapPaletteLabelTable source _ labels hard
  intro problem
  obtain ⟨reduction⟩ := P.hard_of_appendLeft site cap targetHard problem.toHolant
  exact ⟨TruthTableReduction.ofHolant finite reduction⟩

end Undec
