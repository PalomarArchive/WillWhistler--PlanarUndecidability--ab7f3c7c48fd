module

public import Undec.Network.Reflection.TwoPalettes
public import Undec.Network.BipartiteHard
public import Undec.Medial.LoopChains
public import Undec.Network.PresentationHardness

/-! Plane caps and restricted-cable hardness for the reflected binary family. -/

@[expose] public section

namespace Undec.Reflection.TwoValues

open SmallPresentationStatements (FP Word)
open SmallPresentationStatements.Word (eval)
open Network.BipartiteCaps (bitTile bitSwitch BitPicture wordValue_of_positivePresentation)
open Medial.RestrictedCables (junction selector payload selectorClosure_table)

variable {n m : ℕ} (P : FP n m)
  (hn : ∀ i, TwoLetters.displayed P i ≠ 1) (hi : Function.Injective (TwoLetters.displayed P))

local notation "D" => ReflectedHNN.presentation P

private theorem signedSquare :
    PresentedGroup.of (rels := (D).relSet) 1 * PresentedGroup.of (rels := (D).relSet) 1 = 1 := by
  have h := (D).eval_relator 0
  change eval (PresentedGroup.of (rels := (D).relSet))
    (SmallPresentationStatements.Word.power (SmallPresentationStatements.Word.gen 1) 2) = 1 at h
  simpa [pow_two] using h

include hn hi in
/-- A trivial input word caps the unreflected switch, with the marked label retained. -/
theorem realizes_selector {K : Type} [CommSemiring K] (w : Word n) (trivial : P.wordProblem w) :
    ∃ c : Code, c.Contains 0 ∧ c.Realizes (palette P K w) (selector K).table := by
  have ht := ReflectedHNN.testCode_trivial P hn hi w trivial
  have hsigned : (D).wordProblem (ReflectedHNN.testCode w) := by
    simpa only [(D).eval_of, FP.wordProblem] using ht
  have hpositive := (positiveCode_wordProblem_iff D (signedSquare P) _).mpr hsigned
  have heval : eval (PresentedGroup.of (rels := (positivePresentation D).relSet))
      (TwoLetters.unsigned (testString w)) = 1 := by
    simpa only [(positivePresentation D).eval_of, FP.wordProblem, testString] using hpositive
  obtain ⟨picture⟩ : Nonempty (BitPicture (positiveRows D) (testString w)) :=
    Network.Caps.numbered_picture_of_trivial _ Network.BipartiteCaps.dual_involutive _ _
      (wordValue_of_positivePresentation (positiveRows D) (testString w) heval)
  let p := palette P K w
  let hub : Fin p.left.length := ⟨0, Nat.succ_pos _⟩
  have hhub : p.left.get hub = bitSwitch (testString w) (selector K).table := signature_eq_bitSwitch K w
  obtain ⟨c, width, hw, hp, contains, side, value⟩ := picture.attached_realizes_with_hub p
    (positiveRows_ne_nil D) rfl (fun i => (cappingTiles_mem P (K := K) w i).1)
    (fun i => (cappingTiles_mem P (K := K) w i).2) (selector K).table hub hhub
  exact ⟨c, contains, width, hw, hp, fun _ hd => by
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hd
    exact hi ▸ side i, value⟩

include hn hi in
/-- Joining the two selector cables yields the exact cabled loop tensor. -/
theorem realizes_payload (w : Word n) (trivial : P.wordProblem w) :
    ∃ c : Code, c.Contains 0 ∧ c.Realizes (palette P Qbar w) (payload Qbar).table := by
  let p := palette P Qbar w
  let j : Fin p.right.length := ⟨0, Nat.succ_pos _⟩
  obtain ⟨c, hc, h⟩ := realizes_selector P hn hi (K := Qbar) w trivial
  exact ⟨c.closeBoundaryTail 8 j.val, hc,
    (h.close (n := 8) j (junction Qbar).table rfl).congr selectorClosure_table⟩

include hn hi in
theorem family_not_vanishes (w : Word n) (trivial : P.wordProblem w) : ¬ (family P w).Vanishes 0 := by
  rw [family_eq]
  let p := palette P Qbar w
  let j : Fin p.right.length := ⟨0, Nat.succ_pos _⟩
  obtain ⟨c, hc, h⟩ := realizes_payload P hn hi w trivial
  have he : c.Realizes p (fun a => 1 * (payload Qbar).table a) :=
    h.congr fun _ => (one_mul _).symm
  obtain ⟨valid, value⟩ := he.closeCableLoop 1 j rfl
  intro vanish
  have hz := vanish _ valid hc
  change holant p _ = 0 at hz
  rw [value] at hz
  norm_num at hz

include hn hi in
theorem family_not_finiteType (w : Word n) (trivial : P.wordProblem w) : ¬(family P w).FiniteType := by
  rw [family_eq]
  obtain ⟨c, _, h⟩ := realizes_payload P hn hi w trivial
  exact Medial.infinite_type_of_cable_loop ⟨0, Nat.succ_pos _⟩ rfl h

include hn hi in
theorem workingPresentation_truthTableHard (w : Word n) (trivial : P.wordProblem w) :
    TruthTableHard (workingPresentation P w) := by
  let Q := workingPresentation P w
  let j : Fin Q.palette.right.length := ⟨0, Nat.succ_pos _⟩
  obtain ⟨c, _, width, h, hp, side, value⟩ := realizes_selector P hn hi (K := Q.K) w trivial
  have cap := c.leftSingletonSubstitution Q (selector Q.K) rfl h hp width
    (fun i => side _ (List.get_mem _ _)) 1 one_ne_zero (by
      intro input
      rw [one_mul]
      exact value input)
  intro problem
  obtain ⟨R⟩ := Network.BipartiteCaps.hard_of_selector_cap Q rfl j rfl cap problem.toHolant
  exact ⟨TruthTableReduction.ofHolant rfl R⟩

end Undec.Reflection.TwoValues
