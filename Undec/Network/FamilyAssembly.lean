module

public import Undec.Group.PerfectBase
public import Undec.Recognition.Counterexamples

/-! Transport a certified family to the two public undecidability statements. -/

@[expose] public section

namespace Undec

open SmallPresentationStatements (FP Word)

/-- The list of relators used in the public family has the same complete word problem. -/
theorem publicWordProblem_complete {n m : ℕ} (P : FP n m)
    (complete : Sigma01Complete P.wordProblem) :
    Sigma01Complete (IsTrivialWord (List.ofFn P.relator)) :=
  complete.of_reduction ⟨id, Computable.id, wordProblem_iff_isTrivialWord P⟩ (isTrivialWord_rePred _)

/-- Assemble the two semantic branches and the costed reduction for a given
family, retaining its concrete switch and relators. -/
theorem assemble_concreteSwitchFamily {s : Setting} {n m : ℕ} (P : FP n m)
    (complete : Sigma01Complete P.wordProblem) (background : SetCode) (switch : Word n → TensorCode)
    (computable : Computable switch) (tests : Recognition.CounterexampleTests s) (zero : s.entries.getD 0 0 = 0)
    (easyCase : ∀ w, ¬P.wordProblem w → let S := s.family background (switch w)
      S.Vanishes 0 ∧ S.PolynomialTime ∧ S.FiniteType)
    (hardCase : ∀ w, P.wordProblem w → let S := s.family background (switch w)
      ¬S.Vanishes 0 ∧ ¬S.FiniteType ∧ ∃ Q : Presentation s.domain, Q.denotation = S ∧ TruthTableHard Q) :
    IsSwitchFamily s (List.ofFn P.relator) background switch ∧ UndecidabilityStatement s := by
  let relators := List.ofFn P.relator
  have completePublic : Sigma01Complete (IsTrivialWord relators) := publicWordProblem_complete P complete
  have hardPublic (w : Word n) (hw : IsTrivialWord relators w) :
      let S := s.family background (switch w)
      ¬S.Vanishes 0 ∧ ¬S.FiniteType ∧ ∃ Q : Presentation s.domain, Q.denotation = S ∧ TruthTableHard Q :=
    hardCase w ((wordProblem_iff_isTrivialWord P w).mpr hw)
  have family : IsSwitchFamily s relators background switch := by
    refine ⟨Sigma01Complete.not_computable completePublic, computable, ?_, ?_⟩
    · intro w hw
      exact easyCase w (fun h => hw ((wordProblem_iff_isTrivialWord P w).mp h))
    · intro w hw
      obtain ⟨present, infinite, Q, denotation, costed⟩ := hardPublic w hw
      exact ⟨present, denotation ▸ Q.sharpPHard_of_truthTableHard costed, infinite⟩
  exact ⟨family,
    Recognition.undecidability_of_family tests family completePublic zero (fun w hw => (hardPublic w hw).2.2)⟩

/-- Both public results follow once the two branches and the costed hard
reduction have been certified on the same literal family. -/
theorem assemble_switchFamily {s : Setting} {n m : ℕ} (P : FP n m)
    (complete : Sigma01Complete P.wordProblem) (background : SetCode) (switch : Word n → TensorCode)
    (computable : Computable switch) (tests : Recognition.CounterexampleTests s) (zero : s.entries.getD 0 0 = 0)
    (easyCase : ∀ w, ¬P.wordProblem w → let S := s.family background (switch w)
      S.Vanishes 0 ∧ S.PolynomialTime ∧ S.FiniteType)
    (hardCase : ∀ w, P.wordProblem w → let S := s.family background (switch w)
      ¬S.Vanishes 0 ∧ ¬S.FiniteType ∧ ∃ Q : Presentation s.domain, Q.denotation = S ∧ TruthTableHard Q) :
    SwitchFamilyStatement s ∧ UndecidabilityStatement s := by
  obtain ⟨family, undecidability⟩ := assemble_concreteSwitchFamily P complete background switch computable tests
    zero easyCase hardCase
  exact ⟨⟨n, List.ofFn P.relator, background, switch, family⟩, undecidability⟩

end Undec
