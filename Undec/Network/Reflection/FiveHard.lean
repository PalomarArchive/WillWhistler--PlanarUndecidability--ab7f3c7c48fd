module

public import Undec.Medial.LoopChains
public import Undec.Network.EqualitySelectorHard
public import Undec.Network.PresentationHardness

/-! The exact hardness transfer from the five-value Fourier selector. -/

@[expose] public section

namespace Undec.FiveValues

open Undec.Core.Holant
open Network.EqualitySelectorClosure (selectorFive five_hard_of_cap)

/-- Dense exact hardness from any binary-wire cap for the five-value Fourier selector. -/
theorem allEqualities_truthTableHard_of_selector_cap (original : Presentation 5)
    (cap : HasMarkedSelectorCap (allEqualitiesPalette original.denotation.left)) :
    TruthTableHard original.allEqualities := by
  let Q := original.binaryEquality
  let S := selectorFive Q.K
  obtain ⟨c, valid, plane, _, binaryRows, width, side, scalar, nz, value⟩ :=
    cap
  have binaryValid := c.wellFormed_binary_of_allEqualities valid binaryRows
  have binaryDenotation : Q.denotation = binaryEqualityPalette original.denotation.left := by
    change (binaryEqualityPalette original.palette.left).map original.intoQbar = _
    simp [Palette.map, binaryEqualityPalette, Presentation.denotation]
  have validDenotation : c.WellFormed Q.denotation := binaryDenotation.symm ▸ binaryValid
  have legal : c.WellFormed Q.palette :=
    (Code.wellFormed_map_iff Q.intoQbar Q.palette c).mp validDenotation
  have entries (a : Fin 8 → Fin 5) : Q.intoQbar (S.table a) = (Fourier.selector 2 3).table a :=
    map_natCast Q.intoQbar _
  have nonzero : ∃ x, S.table x ≠ 0 := by
    let x : Fin 8 → Fin 5 := ![0, 0, 0, 0, 0, 0, 2, 2]
    have hx : Fourier.selectorEntry (m := 2) (n := 3) x = 1 := by decide
    refine ⟨x, ?_⟩
    change (Fourier.selectorEntry (m := 2) (n := 3) x : Q.K) ≠ 0
    rw [hx, Nat.cast_one]
    exact one_ne_zero
  obtain ⟨factor, hf, capValue⟩ := c.gadgetScalar_descends Q.intoQbar Q.palette width S.table nonzero
    scalar nz (fun x => by
      change gadgetValue Q.denotation c x = _
      rw [entries, binaryDenotation, gadgetValue_binaryEquality_eq_all binaryValid]
      exact value x)
  let eqLabel : Fin Q.palette.right.length := ⟨0, Nat.succ_pos _⟩
  let cert := c.leftSingletonSubstitution Q S rfl legal plane width side factor hf capValue
  intro problem
  obtain ⟨reduction⟩ := five_hard_of_cap Q rfl eqLabel rfl cert problem.toHolant
  exact ⟨(TruthTableReduction.ofHolant rfl reduction).toAllEqualities (P := original)⟩

/-- A marked selector cap gives all three hard-side conclusions for an exact presentation. -/
theorem hard_of_marked_selector_cap (P : Presentation 5)
    (mode : P.palette.equalities = true) (right : P.palette.right = [])
    (cap : HasMarkedSelectorCap P.denotation) :
    ¬ P.denotation.Vanishes 0 ∧ ¬ P.denotation.FiniteType ∧ TruthTableHard P := by
  have paletteShape (p : Palette P.K 5) (hp : p.equalities = true) (hr : p.right = []) :
      p = allEqualitiesPalette p.left := by
    obtain ⟨left, right, equalities⟩ := p
    change equalities = true at hp
    change right = [] at hr
    subst right
    subst equalities
    rfl
  have shape := paletteShape P.palette mode right
  have denotes : P.denotation = allEqualitiesPalette P.denotation.left :=
    congrArg (Palette.map P.intoQbar) shape
  have same : P.allEqualities = P :=
    (congrArg P.withPalette shape.symm).trans (by cases P; rfl)
  have selected : HasMarkedSelectorCap (allEqualitiesPalette P.denotation.left) := denotes ▸ cap
  have loop := realizes_loop_binary_of_selector_cap selected
  rw [denotes]
  exact ⟨not_vanishes_of_marked_binary_loop loop, not_finiteType_of_marked_binary_loop loop,
    same ▸ allEqualities_truthTableHard_of_selector_cap P selected⟩

end Undec.FiveValues
