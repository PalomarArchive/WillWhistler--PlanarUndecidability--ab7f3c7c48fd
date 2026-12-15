module

public import Undec.Group.HNN.ReflectedPresentation

/-! The cubed pair-count test in the symmetric HNN presentation. -/

@[expose] public section

namespace Undec.ReflectedHNN

open SmallPresentationStatements (FP Word)
open SmallPresentationStatements.Word (gen inverse power subst eval map_eval)
open ThreeInvolutions (Data Extension PresentationData stable middle flip associatedIso firstCopy firstEmbedding)
open TwoLetters (displayed)

variable {n m : ℕ}

/-- The substituted pair-count word `w a w a w a⁻²`. -/
def pairCode (w : Word n) : Word 2 :=
  let v := subst generatorCode w
  v ++ gen 0 ++ v ++ gen 0 ++ v ++ inverse (power (gen 0) 2)

/-- A signed test word with homogeneous pair count three for a nontrivial input. -/
def testCode (w : Word n) : Word 2 := power (pairCode w) 3

theorem testCode_primrec : Primrec (testCode : Word n → Word 2) := by
  have hv := SmallPresentationStatements.Word.subst_primrec (generatorCode : Fin n → Word 2)
  have ha : Primrec fun _ : Word n => (gen 0 : Word 2) := Primrec.const _
  have hi : Primrec fun _ : Word n => inverse (power (gen 0) 2 : Word 2) := Primrec.const _
  have hp : Primrec (pairCode : Word n → Word 2) :=
    Primrec.list_append.comp (Primrec.list_append.comp (Primrec.list_append.comp
      (Primrec.list_append.comp (Primrec.list_append.comp hv ha) hv) ha) hv) hi
  have cube : Primrec fun w : Word 2 => power w 3 := by
    simpa [power, List.replicate_succ, List.flatten_cons] using
      Primrec.list_append.comp Primrec.id (Primrec.list_append.comp Primrec.id
        (Primrec.list_append.comp Primrec.id (Primrec.const ([] : Word 2))))
  exact cube.comp hp

theorem testCode_ne_nil (w : Word n) : testCode w ≠ [] := by
  simp [testCode, pairCode, power, gen]

private theorem length_subst_le (w : Word n) (C : ℕ)
    (hC : ∀ i : Fin n, (generatorCode i).length ≤ C) :
    (subst generatorCode w).length ≤ C * w.length := by
  induction w with
  | nil => simp [subst]
  | cons a w ih =>
    obtain ⟨i, b⟩ := a
    have hi := hC i
    cases b <;> simp only [subst, List.flatMap_cons, Bool.false_eq_true, ite_false, ite_true,
      List.length_append, inverse, List.length_map, List.length_reverse, List.length_cons, Nat.mul_succ] at *
    all_goals omega

theorem testCode_linear_length (n : ℕ) :
    ∃ C D : ℕ, ∀ w : Word n, (testCode w).length ≤ C * w.length + D := by
  let C := Finset.univ.sup fun j : Fin n => (generatorCode j).length
  refine ⟨9 * C, 12, fun w => ?_⟩
  have hC (j : Fin n) : (generatorCode j).length ≤ C :=
    Finset.le_sup (f := fun j => (generatorCode j).length) (Finset.mem_univ j)
  have hlen : (testCode w).length = 9 * (subst generatorCode w).length + 12 := by
    simp [testCode, pairCode, power, gen, inverse, List.replicate_succ, List.flatten_cons]
    omega
  rw [hlen, Nat.mul_assoc]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left 9 (length_subst_le w C hC)) _

noncomputable section

variable {G : Type} [Group G] (d : Data G n)

/-- The homogeneous pair count of the symmetric group. -/
abbrev pairCount : Quasimorphism (Extension d) := HNN.homogeneousPairQuasimorphism (associatedIso d)

theorem pairCount_homogeneous : Quasimorphism.Homogeneous (pairCount d) :=
  HNN.homogeneousPairQuasimorphism_homogeneous _

/-- Inversion after applying the symmetry preserves the homogeneous pair count. -/
theorem pairCount_inverse_flip (x : Extension d) : pairCount d ((flip d x)⁻¹) = pairCount d x := by
  rw [(pairCount_homogeneous d).antisymmetric]
  change -(HNN.homogeneousPairQuasimorphism (associatedIso d)
    ((ThreeInvolutions.reversingData d).extensionHom x)) = _
  rw [HNN.ReversingData.homogeneousPair_extensionHom, neg_neg]

variable (P : FP n m) (hn : ∀ i, displayed P i ≠ 1) (hi : Function.Injective (displayed P))

local notation "D" => PresentationData P hn hi

theorem testCode_value (w : Word n) :
    eval ![stable D, middle D] (testCode w) =
      HNN.pairTestWord (associatedIso D) (firstCopy (eval (displayed P) w)) ^ 3 := by
  simp only [testCode, pairCode, SmallPresentationStatements.Word.eval_power,
    SmallPresentationStatements.Word.eval_append, SmallPresentationStatements.Word.eval_inverse,
    SmallPresentationStatements.Word.eval_gen, Matrix.cons_val_zero, eval_substitution]
  simp [HNN.pairTestWord_eq, firstEmbedding, stable, mul_assoc]

private theorem eval_input_eq_one (P : FP n m) (w : Word n) :
    eval (displayed P) w = 1 ↔ P.wordProblem w := by
  rw [displayed, P.eval_of]
  rfl

include hn hi in
/-- Trivial input words have trivial cubed test words in the simplified presentation. -/
theorem testCode_trivial (w : Word n) (hw : P.wordProblem w) :
    eval (PresentedGroup.of (rels := (presentation P).relSet)) (testCode w) = 1 := by
  apply (presentationEquiv P hn hi).injective
  change (presentationEquiv P hn hi).toMonoidHom (eval PresentedGroup.of (testCode w)) =
    (presentationEquiv P hn hi).toMonoidHom 1
  rw [map_eval, map_one]
  simp only [MulEquiv.coe_toMonoidHom, presentationEquiv_of, testCode_value,
    (eval_input_eq_one P w).mpr hw, map_one, HNN.pairTestWord_one, one_pow]

/-- The homogeneous pair-count test takes value three on every nontrivial input. -/
theorem testCode_pairCount (w : Word n) (hw : ¬ P.wordProblem w) :
    pairCount D (eval ![stable D, middle D] (testCode w)) = 3 := by
  have he : eval (displayed P) w ≠ 1 := fun h => hw ((eval_input_eq_one P w).mp h)
  rw [testCode_value, (pairCount_homogeneous D).map_pow, ((ThreeInvolutions.test_words D _).2 he).1]
  norm_num

end

end Undec.ReflectedHNN
