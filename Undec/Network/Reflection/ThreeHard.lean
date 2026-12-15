module

public import Undec.Network.Reflection.ThreeWorking
public import Undec.Network.Reflection.ThreeCaps
public import Undec.Network.PresentationHardness

/-! Exact truth-table hardness from the three-value caps. -/

@[expose] public section

namespace Undec.Reflection.Three

open Undec.Core.Holant
open SmallPresentationStatements (FP Word)

variable {n m : ℕ} (i : Qbar) (hiRoot : IsPrimitiveRoot i 4) (P : FP n m)
  (hn : ∀ j, TwoLetters.displayed P j ≠ 1) (hi : Function.Injective (TwoLetters.displayed P))

include hn hi in
theorem workingPresentation_truthTableHard (w : Word n) (hw : P.wordProblem w) :
    TruthTableHard (workingPresentation i hiRoot P w) := by
  let Q := workingPresentation i hiRoot P w
  let S := selector Q.K
  obtain ⟨c, _, s, hs, h⟩ := realizes_selector P hn hi i hiRoot w hw
  have denotation : Q.denotation = family i P w := workingPresentation_denotation i hiRoot P w
  have validDenotation : c.WellFormed Q.denotation := denotation.symm ▸ h.wellFormed
  have legal : c.WellFormed Q.palette :=
    (Code.wellFormed_map_iff Q.intoQbar Q.palette c).mp validDenotation
  have entries (a : Fin 8 → Fin 3) : Q.intoQbar (S.table a) = (Fourier.selector 2 1).table a :=
    map_natCast Q.intoQbar _
  have nonzero : ∃ a, S.table a ≠ 0 := by
    let x : Fin 8 → Fin 3 := ![0, 0, 0, 0, 0, 0, 2, 2]
    have hx : Fourier.selectorEntry (m := 2) (n := 1) x = 1 := by decide
    refine ⟨x, ?_⟩
    change (Fourier.selectorEntry (m := 2) (n := 1) x : Q.K) ≠ 0
    rw [hx, Nat.cast_one]
    exact one_ne_zero
  have width : c.legs.length = 8 := h.width
  obtain ⟨factor, hf, capValue⟩ := c.gadgetScalar_descends Q.intoQbar Q.palette width S.table nonzero
    s hs (fun x =>
      calc
        gadgetValue Q.denotation c x = gadgetValue (family i P w) c x :=
          congrArg (fun p => gadgetValue p c x) denotation
        _ = s * (Fourier.selector 2 1).table (x ∘ (finCongr width).symm) := h.value x
        _ = _ := congrArg (s * ·) (entries (x ∘ (finCongr width).symm)).symm)
  let j : Fin Q.palette.right.length := ⟨0, Nat.succ_pos _⟩
  have finite : Q.palette.equalities = false := workingPresentation_finite i hiRoot P w
  let cap := c.leftSingletonSubstitution Q S finite legal h.plane width
    (fun t => h.structural _ (List.get_mem _ _)) factor hf capValue
  have two_ne_zero : (2 : Q.K) ≠ 0 := by
    intro hzero
    have mapped : (2 : Qbar) = 0 := by
      simpa only [map_ofNat, map_zero] using congrArg Q.intoQbar hzero
    exact (by norm_num : (2 : Qbar) ≠ 0) mapped
  have hard : Statement.IsSharpPHard Q.toHolant :=
    Network.EqualitySelectorClosure.hard_of_cap Q (pairs := 2) (by decide) (Or.inr rfl) finite j rfl
      S.table cap 2 two_ne_zero selector_sum
  intro problem
  obtain ⟨R⟩ := hard problem.toHolant
  exact ⟨TruthTableReduction.ofHolant finite R⟩

end Undec.Reflection.Three
