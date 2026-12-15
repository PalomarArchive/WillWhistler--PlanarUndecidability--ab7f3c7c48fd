module

public import Undec.Group.NovikovBoone
public import SmallPresentation.PerfectificationConsequences

/-! A common perfect base presentation for the switch families. -/

@[expose] public section

namespace Undec

open SmallPresentationStatements (FP)
open SmallPresentationStatements.Conversion
open SmallPresentationStatements.Word (eval subst subst_computable)

/-- Substitution by the literal perfectification words reduces the original word problem
to that of the perfectification. -/
theorem wordProblem_reduces_to_perfectification {n m : ℕ} (P : FP n m) :
    ManyOneReducible P.wordProblem (perfectification P).wordProblem := by
  refine ⟨subst perfectCode, subst_computable perfectCode, fun w => ?_⟩
  let Q := perfectification P
  let f := perfectificationHom P
  let x := PresentedGroup.mk P.relSet (FreeGroup.mk w)
  have hexact : f x = PresentedGroup.mk Q.relSet (FreeGroup.mk (subst perfectCode w)) := by
    dsimp only [x]
    rw [← P.eval_of, ← Q.eval_of]
    simp only [f, Q, perfectificationHom, presentationHom_eval,
      SmallPresentationStatements.Word.eval_subst]
  change x = 1 ↔ PresentedGroup.mk Q.relSet (FreeGroup.mk (subst perfectCode w)) = 1
  rw [← hexact, ← f.map_one]
  exact (perfectificationHom_injective P).eq_iff.symm

private theorem not_cyclic_of_complete_perfect {n m : ℕ} {P : FP n m}
    (hcomplete : Sigma01Complete P.wordProblem) (hperfect : commutator P.Group = ⊤) :
    ¬ IsCyclic P.Group := by
  intro hcyclic
  have := hcyclic
  have hbot : commutator P.Group = ⊥ := commutator_eq_bot _
  have htop : (⊤ : Subgroup P.Group) = ⊥ := hperfect.symm.trans hbot
  have all_one (x : P.Group) : x = 1 := by
    have hx : x ∈ (⊤ : Subgroup P.Group) := trivial
    simpa [htop] using hx
  have constant : ComputablePred (fun _ : Word n => True) :=
    ⟨fun _ => inferInstance, Computable.const true⟩
  exact hcomplete.not_computable (constant.of_eq fun w => iff_of_true trivial (all_one _))

private theorem two_generators_of_complete_perfect {m : ℕ} {P : FP 2 m}
    (hcomplete : Sigma01Complete P.wordProblem) (hperfect : commutator P.Group = ⊤) :
    ∀ i : Fin 2, PresentedGroup.of (rels := P.relSet) i ≠ 1 ∧
      ∀ j : Fin 2, PresentedGroup.of (rels := P.relSet) i = PresentedGroup.of j → i = j := by
  let generator : Fin 2 → P.Group := PresentedGroup.of
  have not_generated_by_one (g : P.Group) (h : ∀ i, generator i ∈ Subgroup.zpowers g) : False :=
    not_cyclic_of_complete_perfect hcomplete hperfect
      (isCyclic_iff_exists_zpowers_eq_top.mpr ⟨g, top_unique fun x _ =>
        PresentedGroup.generated_by P.relSet _ h x⟩)
  intro i
  constructor
  · intro hi
    change generator i = 1 at hi
    apply not_generated_by_one (generator (Fin.rev i))
    intro j
    by_cases hji : j = i
    · rw [hji, hi]
      exact one_mem _
    · have hrev : j = i.rev := by
        simp only [Fin.ext_iff, Fin.val_rev] at hji ⊢
        omega
      rw [hrev]
      exact Subgroup.mem_zpowers _
  · intro j hij
    change generator i = generator j at hij
    by_contra hne
    apply not_generated_by_one (generator i)
    intro k
    have hk : k = i ∨ k = j := by
      simp only [Fin.ext_iff] at hne ⊢
      omega
    rcases hk with rfl | rfl
    · exact Subgroup.mem_zpowers _
    · rw [← hij]
      exact Subgroup.mem_zpowers _

/-- A two-generator perfect base group with complete word problem and
distinct nonidentity displayed generators. -/
theorem exists_perfect_base_group :
    ∃ P : FP 2 16,
      Sigma01Complete P.wordProblem ∧ commutator P.Group = ⊤ ∧
      (∀ i : Fin 2, PresentedGroup.of (rels := P.relSet) i ≠ 1) ∧
      Function.Injective (PresentedGroup.of (rels := P.relSet)) := by
  obtain ⟨P, hP⟩ := exists_sigma01Complete_wordProblem
  let Q := perfectification P
  have hcomplete : Sigma01Complete Q.wordProblem :=
    hP.of_reduction (wordProblem_reduces_to_perfectification P) (wordProblem_rePred Q)
  have hperfect : commutator Q.Group = ⊤ := perfectification_commutator_eq_top P
  have generators := two_generators_of_complete_perfect hcomplete hperfect
  exact ⟨Q, hcomplete, hperfect, fun i => (generators i).1, fun i j => (generators i).2 j⟩

end Undec
