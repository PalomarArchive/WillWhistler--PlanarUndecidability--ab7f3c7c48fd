module

public import Undec.Network.Reflection.Code
public import Undec.Network.Lettering

/-! Change of basis commutes with reversing tensor ports. -/

@[expose] public section

namespace Undec.Lettering

variable {q : ℕ} {Γ : Type} (L : Lettering q Γ)

theorem coefficient_reflect (S : Signature Qbar q) (a : Fin S.arity → Fin q) :
    L.coefficient S.reflect a = L.coefficient S (a ∘ Fin.rev) := by
  let revState : (Fin S.arity → Fin q) ≃ (Fin S.arity → Fin q) :=
    ⟨(· ∘ Fin.rev), (· ∘ Fin.rev), fun x => by ext i; simp [Function.comp_def],
      fun x => by ext i; simp [Function.comp_def]⟩
  let revPort : Fin S.arity ≃ Fin S.arity := ⟨Fin.rev, Fin.rev, Fin.rev_involutive, Fin.rev_involutive⟩
  unfold coefficient Signature.onLetters
  refine Fintype.sum_equiv revState _ _ fun x => ?_
  change S.table (x ∘ Fin.rev) * (∏ j, L.dualLetter (a j) (x j)) =
    S.table (x ∘ Fin.rev) * ∏ j, L.dualLetter (a (Fin.rev j)) (x (Fin.rev j))
  congr 1
  apply Fintype.prod_equiv revPort
  intro j
  change L.dualLetter (a j) (x j) = L.dualLetter (a j.rev.rev) (x j.rev.rev)
  rw [Fin.rev_rev]

theorem tile_congr_length {k l : ℕ} (h : k = l) (a : Fin k → Fin q) (b : Fin l → Fin q)
    (same : ∀ i, a (Fin.cast h.symm i) = b i) : L.tile a = L.tile b := by
  subst l
  have hab : a = b := funext same
  rw [hab]

theorem tile_reflect {n : ℕ} (a : Fin n → Fin q) : (L.tile a).reflect = L.tile (a ∘ Fin.rev) := by
  let revPort : Fin n ≃ Fin n := ⟨Fin.rev, Fin.rev, Fin.rev_involutive, Fin.rev_involutive⟩
  apply congrArg (Signature.mk n)
  funext x
  change (∏ j, L.letter (a j) (x (Fin.rev j))) = ∏ j, L.letter (a (Fin.rev j)) (x j)
  apply Fintype.prod_equiv revPort
  intro j
  change L.letter (a j) (x j.rev) = L.letter (a j.rev.rev) (x j.rev)
  rw [Fin.rev_rev]

theorem wordTile_reflect {α : Type} (letter : α → Fin q) (word : List α) :
    (L.tile (letter ∘ word.get)).reflect = L.tile (letter ∘ word.reverse.get) := by
  rw [L.tile_reflect]
  refine L.tile_congr_length (List.length_reverse).symm _ _ fun i => ?_
  simp only [Function.comp_apply, List.get_eq_getElem, Fin.val_rev, Fin.val_cast, List.getElem_reverse]
  congr 2
  omega

end Undec.Lettering
