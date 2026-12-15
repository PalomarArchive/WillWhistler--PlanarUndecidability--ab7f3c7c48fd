module

public import Undec.Network.SixValueTileCodes
public import Undec.Network.StandardPalettes

/-! The decoded palette and rational working presentation of the six-value family. -/

@[expose] public section

namespace Undec.SixValues

open SmallPresentationStatements (FP)

variable {n m : ℕ}

abbrev backgroundWords (P : FP n m) : List (List (Fin 3)) := ThreeValues.backgroundWords P

/-- The fixed relator background, with implicit equalities. -/
def background (P : FP n m) : SetCode := ((backgroundWords P).map tileCode, [])

/-- The switch built from the same test word as the three-value Holant family. -/
def switch (w : Word n) : TensorCode := switchCode (ThreeInvolutions.testString w)

theorem switch_computable : Computable (switch : Word n → TensorCode) :=
  switchCode_primrec.to_comp.comp ThreeInvolutions.testString_computable

/-- The decoded six-value family. -/
def palette (P : FP n m) (K : Type) [CommRing K] (w : Word n) : Palette K 6 :=
  allEqualitiesPalette (tileLoop K (ThreeInvolutions.testString w) :: (backgroundWords P).map (wordTile K))

theorem family_eq (P : FP n m) (w : Word n) : setting.family (background P) (switch w) = palette P Qbar w := by
  change allEqualitiesPalette (setting.tensor (switchCode (ThreeInvolutions.testString w)) ::
    ((backgroundWords P).map tileCode).map setting.tensor) = _
  rw [decode_switchCode, List.map_map]
  have decoded : (backgroundWords P).map (setting.tensor ∘ tileCode) = (backgroundWords P).map (wordTile Qbar) :=
    List.map_congr_left fun word h => decode_tileCode word (ThreeValues.backgroundWords_nonempty P word h)
  rw [decoded]
  rfl

/-- The exact family interpreted over the rationals. -/
noncomputable def workingPresentation (P : FP n m) (w : Word n) : Presentation 6 :=
  Presentation.rational (setting.paletteWithEntries [0, 1, -1, 2, -2] ((switch w) :: (background P).1, []))

theorem workingPresentation_denotation (P : FP n m) (w : Word n) :
    (workingPresentation P w).denotation = palette P Qbar w :=
  (setting.map_paletteWithEntries [0, 1, -1, 2, -2] (algebraMap ℚ Qbar) (by simp) _).trans (family_eq P w)

end Undec.SixValues
