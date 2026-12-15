module

public import Undec.Network.StandardEasy
public import Undec.Network.BipartiteHard
public import Undec.Network.ThreeValueCaps
public import Undec.Network.FiveValueCaps
public import Undec.Network.FiveValueEasy
public import Undec.Network.EqualitySelectorHard
public import Undec.Network.PresentationHardness
public import Undec.Network.Reflection.FiveHard

/-! The costed reductions in the exact working presentations of the three families. -/

@[expose] public section

namespace Undec

open Undec.Core.Holant
open SmallPresentationStatements (FP Word)

private theorem truthTableHard_of_holant {q : ℕ} {P : Presentation q}
    (finite : P.palette.equalities = false) (hard : Statement.IsSharpPHard P.toHolant) :
    TruthTableHard P := by
  intro problem
  obtain ⟨R⟩ := hard problem.toHolant
  exact ⟨TruthTableReduction.ofHolant finite R⟩

namespace TwoValues

variable {n m : ℕ} (P : FP n m) (hn : ∀ i, TwoLetters.displayed P i ≠ 1)
  (hi : Function.Injective (TwoLetters.displayed P))

include hn hi in
theorem workingPresentation_truthTableHard (w : Word n) (trivial : P.wordProblem w) :
    TruthTableHard (workingPresentation P w) := by
  let Q := workingPresentation P w
  let j : Fin Q.palette.right.length := ⟨0, Nat.succ_pos _⟩
  let hub : Fin Q.palette.left.length := ⟨0, Nat.succ_pos _⟩
  apply truthTableHard_of_holant rfl
  exact Network.BipartiteCaps.hard_of_trivial_testString Q P hn hi w trivial rfl j rfl
    (fun i => (cappingTiles_mem P (K := Q.K) w i).1)
    (fun i => (cappingTiles_mem P (K := Q.K) w i).2) hub rfl

end TwoValues

namespace ThreeValues

open StandardSwitch (selectorThree selectingGate)

variable {n m : ℕ} (P : FP n m) (hn : ∀ i, TwoLetters.displayed P i ≠ 1)
  (hi : Function.Injective (TwoLetters.displayed P))

include hn hi in
theorem workingPresentation_truthTableHard (w : Word n) (trivial : P.wordProblem w) :
    TruthTableHard (workingPresentation P w) := by
  let Q := workingPresentation P w
  let S := selectorThree Q.K
  obtain ⟨c, valid, plane, _, width, side, scalar, nz, value⟩ := palette_realizes_selector P hn hi w trivial
  have denotation : Q.denotation = palette P Qbar w := workingPresentation_denotation P w
  have validDenotation : c.WellFormed Q.denotation := denotation.symm ▸ valid
  have legal : c.WellFormed Q.palette :=
    (Code.wellFormed_map_iff Q.intoQbar Q.palette c).mp validDenotation
  have entries (a : Fin 6 → Fin 3) : Q.intoQbar (S.table a) = (selectorThree Qbar).table a := by
    change Q.intoQbar (if selectingGate 3 a then 1 else 0) = _
    by_cases h : selectingGate 3 a <;> simp [selectorThree, BooleanTensors.tensor, h]
  have nonzero : ∃ x, S.table x ≠ 0 := by
    refine ⟨fun _ => 0, ?_⟩
    have h : selectingGate 3 (fun _ => 0) := by decide
    change (if selectingGate 3 (fun _ => 0) then (1 : Q.K) else 0) ≠ 0
    exact (ite_eq_left h).trans_ne one_ne_zero
  obtain ⟨factor, hf, capValue⟩ := c.gadgetScalar_descends Q.intoQbar Q.palette width S.table nonzero
    scalar nz (fun x => by
      change gadgetValue Q.denotation c x = _
      rw [entries, denotation]
      exact value x)
  let eqLabel : Fin Q.palette.right.length := ⟨0, Nat.succ_pos _⟩
  let cert := c.leftSingletonSubstitution Q S rfl legal plane width side factor hf capValue
  exact truthTableHard_of_holant rfl (Network.EqualitySelectorClosure.three_hard_of_cap Q rfl eqLabel rfl cert)

end ThreeValues

namespace FiveValues


variable {n m : ℕ} (P : FP n m) [Group.IsPerfect P.Group] (hn : ∀ i, TwoLetters.displayed P i ≠ 1)
  (hi : Function.Injective (TwoLetters.displayed P)) (ω : Qbar) (hω : IsPrimitiveRoot ω 3)

theorem familyPresentation_truthTableHard (w : Word n) (trivial : P.wordProblem w) :
    TruthTableHard (familyPresentation P hn hi ω hω w) := by
  let Q := familyPresentation P hn hi ω hω w
  have cap : HasMarkedSelectorCap Q.denotation :=
    (familyPresentation_denotation P hn hi ω hω w).symm ▸
      family_realizes_selector_binary P hn hi ω hω w trivial
  exact (hard_of_marked_selector_cap Q rfl rfl cap).2.2

end FiveValues

end Undec
