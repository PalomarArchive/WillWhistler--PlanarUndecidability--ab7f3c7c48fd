module

public import Undec.Statement.Defs
public import SmallPresentation.Basic
public import TauCeti.Computability.RE
public import TauCeti.GroupTheory.FreeGroup.Computability

/-! Triviality in a finite presentation has finite certificates in the free group. -/

@[expose] public section

namespace Undec

/-- A conjugating word, a relator index, and the sign of the relator. -/
abbrev RelatorFactor (n m : ℕ) := Word n × Fin m × Bool

namespace RelatorFactor

variable {n : ℕ} (relators : List (Word n))

/-- The word for a conjugate of the chosen signed relator. -/
def word (factor : RelatorFactor n relators.length) : Word n :=
  let relator := relators.get factor.2.1
  (factor.1 ++ (bif factor.2.2 then relator else FreeGroup.invRev relator)) ++
    FreeGroup.invRev factor.1

private theorem primrec_word : Primrec (word relators) := by
  have lookup : Primrec fun factor : RelatorFactor n relators.length =>
      relators.get factor.2.1 :=
    (Primrec.dom_finite relators.get).comp (Primrec.fst.comp Primrec.snd)
  have signed := Primrec.cond (Primrec.snd.comp Primrec.snd) lookup
    (FreeGroup.primrec_invRev.comp lookup)
  exact Primrec.list_append.comp
    (Primrec.list_append.comp Primrec.fst signed)
    (FreeGroup.primrec_invRev.comp Primrec.fst)

private theorem mk_word_mem_normalClosure (factor : RelatorFactor n relators.length) :
    FreeGroup.mk (word relators factor) ∈
      Subgroup.normalClosure {r | ∃ v ∈ relators, FreeGroup.mk v = r} := by
  rcases factor with ⟨u, i, sign⟩
  let closure := Subgroup.normalClosure {r | ∃ v ∈ relators, FreeGroup.mk v = r}
  have normal : closure.Normal := inferInstanceAs (Subgroup.normalClosure _).Normal
  have hrel : FreeGroup.mk (relators.get i) ∈ closure :=
    Subgroup.subset_normalClosure ⟨_, List.get_mem relators i, rfl⟩
  cases sign
  · simpa only [word, Bool.cond_false, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk]
      using normal.conj_mem _ (closure.inv_mem hrel) (FreeGroup.mk u)
  · simpa only [word, Bool.cond_true, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk]
      using normal.conj_mem _ hrel (FreeGroup.mk u)

private theorem mk_word_flip (factor : RelatorFactor n relators.length) :
    FreeGroup.mk (word relators (factor.1, factor.2.1, !factor.2.2)) =
      (FreeGroup.mk (word relators factor))⁻¹ := by
  rcases factor with ⟨u, i, sign⟩
  cases sign <;> simp [word, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk, mul_inv_rev, mul_assoc]

end RelatorFactor

variable {n : ℕ}

/-- Concatenate the conjugates in a certificate in their given order. -/
def relatorProduct (relators : List (Word n))
    (factors : List (RelatorFactor n relators.length)) : Word n :=
  factors.flatMap (RelatorFactor.word relators)

private theorem primrec_relatorProduct (relators : List (Word n)) :
    Primrec (relatorProduct relators) :=
  Primrec.list_flatMap Primrec.id
    ((RelatorFactor.primrec_word relators).comp Primrec.snd).to₂

private theorem mk_relatorProduct_append (relators : List (Word n))
    (xs ys : List (RelatorFactor n relators.length)) :
    FreeGroup.mk (relatorProduct relators (xs ++ ys)) =
      FreeGroup.mk (relatorProduct relators xs) * FreeGroup.mk (relatorProduct relators ys) := by
  rw [relatorProduct, List.flatMap_append, ← FreeGroup.mul_mk]
  rfl

private theorem mk_relatorProduct_cons (relators : List (Word n))
    (factor : RelatorFactor n relators.length) (factors : List (RelatorFactor n relators.length)) :
    FreeGroup.mk (relatorProduct relators (factor :: factors)) =
      FreeGroup.mk (factor.word relators) * FreeGroup.mk (relatorProduct relators factors) := by
  rw [relatorProduct, List.flatMap_cons, ← FreeGroup.mul_mk]
  rfl

private theorem exists_inverse_relatorProduct (relators : List (Word n))
    (factors : List (RelatorFactor n relators.length)) :
    ∃ inverseFactors, FreeGroup.mk (relatorProduct relators inverseFactors) =
      (FreeGroup.mk (relatorProduct relators factors))⁻¹ := by
  induction factors with
  | nil => exact ⟨[], by simp [relatorProduct, ← FreeGroup.one_eq_mk]⟩
  | cons factor factors ih =>
    obtain ⟨inverseFactors, hinverse⟩ := ih
    refine ⟨inverseFactors ++ [(factor.1, factor.2.1, !factor.2.2)], ?_⟩
    rw [mk_relatorProduct_append, mk_relatorProduct_cons, mk_relatorProduct_cons, hinverse,
      RelatorFactor.mk_word_flip, mul_inv_rev]
    simp [relatorProduct, ← FreeGroup.one_eq_mk]

private theorem mem_normalClosure_iff_exists_relatorProduct (relators : List (Word n))
    (x : FreeGroup (Fin n)) :
    x ∈ Subgroup.normalClosure {r | ∃ v ∈ relators, FreeGroup.mk v = r} ↔
      ∃ factors, FreeGroup.mk (relatorProduct relators factors) = x := by
  constructor
  · intro hx
    change x ∈ Subgroup.closure (Group.conjugatesOfSet _) at hx
    induction hx using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨r, ⟨v, hv, rfl⟩, hconj⟩ := Group.mem_conjugatesOfSet_iff.mp hx
      obtain ⟨g, rfl⟩ := isConj_iff.mp hconj
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp hv
      have hget : relators[i.val] = v := hi
      refine ⟨[(g.toWord, i, true)], ?_⟩
      simp [relatorProduct, RelatorFactor.word, hget, ← FreeGroup.mul_mk,
        ← FreeGroup.inv_mk, FreeGroup.mk_toWord, mul_assoc]
    | one => exact ⟨[], FreeGroup.one_eq_mk.symm⟩
    | mul x y _ _ ihx ihy =>
      obtain ⟨xs, rfl⟩ := ihx
      obtain ⟨ys, rfl⟩ := ihy
      exact ⟨xs ++ ys, mk_relatorProduct_append relators xs ys⟩
    | inv x _ ih =>
      obtain ⟨xs, rfl⟩ := ih
      exact exists_inverse_relatorProduct relators xs
  · rintro ⟨factors, rfl⟩
    induction factors with
    | nil => simp [relatorProduct, ← FreeGroup.one_eq_mk]
    | cons factor factors ih =>
      rw [mk_relatorProduct_cons]
      exact mul_mem (RelatorFactor.mk_word_mem_normalClosure relators factor) ih

/-- A trivial word is freely equal to a finite product of conjugates of signed relators. -/
theorem isTrivialWord_iff_exists_relatorProduct (relators : List (Word n)) (w : Word n) :
    IsTrivialWord relators w ↔
      ∃ factors, FreeGroup.mk (relatorProduct relators factors) = FreeGroup.mk w :=
  PresentedGroup.mk_eq_one_iff.trans (mem_normalClosure_iff_exists_relatorProduct relators _)

/-- A word problem is recursively enumerable by enumerating and checking the certificates. -/
theorem isTrivialWord_rePred (relators : List (Word n)) : REPred (IsTrivialWord relators) := by
  have check : ComputablePred fun pair : Word n × List (RelatorFactor n relators.length) =>
      FreeGroup.mk (relatorProduct relators pair.2) = FreeGroup.mk pair.1 :=
    ((FreeGroup.primrecRel_mk_eq_mk).comp
      ((primrec_relatorProduct relators).comp Primrec.snd) Primrec.fst).computablePred
  exact check.to_re.exists.of_eq fun w =>
    (isTrivialWord_iff_exists_relatorProduct relators w).symm

open SmallPresentationStatements (FP)

/-- The indexed relators and the list of those relators define the same presentation. -/
theorem wordProblem_iff_isTrivialWord {m : ℕ} (P : FP n m) (w : Word n) :
    P.wordProblem w ↔ IsTrivialWord (List.ofFn P.relator) w := by
  have h : P.relSet = {r | ∃ v ∈ List.ofFn P.relator, FreeGroup.mk v = r} := by
    ext r
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
      exact ⟨i, rfl⟩
  rw [FP.wordProblem, IsTrivialWord, h]

theorem wordProblem_rePred {m : ℕ} (P : FP n m) : REPred P.wordProblem :=
  (isTrivialWord_rePred _).of_eq fun w => (wordProblem_iff_isTrivialWord P w).symm

end Undec
