module

public import Undec.Group.HNN.ThreeInvolutionPresentation

/-! The capping and window-count witness for the three-value family. -/

@[expose] public section

namespace Undec.ThreeInvolutions

open SmallPresentationStatements (FP Word)
open SmallPresentationStatements.Word (gen inverse power subst eval map_eval)
open TwoLetters (unsigned eval_unsigned_map_fst)
open HNNExtension (of)

variable {n m : ℕ}

/-- The window test word after substitution into the generators `t₀,t₁,t₂`. -/
def windowCode (w : Word n) : Word 3 :=
  let v := subst generatorCode w
  v ++ stableCode ++ v ++ power stableCode 2 ++ v ++ inverse stableCode ++ v ++ inverse (power stableCode 2)

/-- The three-value payload string, obtained by cubing the window word and removing signs. -/
def testString (w : Word n) : List (Fin 3) := (power (windowCode w) 3).map Prod.fst

theorem testString_ne_nil (w : Word n) : testString w ≠ [] := by
  simp [testString, power, windowCode, stableCode, gen]

theorem testString_computable : Computable (testString : Word n → List (Fin 3)) := by
  have hv := SmallPresentationStatements.Word.subst_primrec (generatorCode : Fin n → Word 3)
  have hstep (s : Word 3) : Primrec fun _ : Word n => s := Primrec.const _
  have hp : Primrec (windowCode : Word n → Word 3) :=
    Primrec.list_append.comp (Primrec.list_append.comp (Primrec.list_append.comp
      (Primrec.list_append.comp (Primrec.list_append.comp (Primrec.list_append.comp
        (Primrec.list_append.comp hv (hstep stableCode)) hv) (hstep (power stableCode 2)))
        hv) (hstep (inverse stableCode))) hv) (hstep (inverse (power stableCode 2)))
  have h3 : Primrec fun w : Word 3 => power w 3 := by
    simpa [power, List.replicate_succ, List.flatten_cons] using
      Primrec.list_append.comp Primrec.id (Primrec.list_append.comp Primrec.id
        (Primrec.list_append.comp Primrec.id (Primrec.const ([] : Word 3))))
  exact ((Primrec.list_map Primrec.id (Primrec.fst.comp Primrec.snd).to₂).comp (h3.comp hp)).to_comp

noncomputable section

variable (P : FP n m) (hn : ∀ i, TwoLetters.displayed P i ≠ 1)
  (hi : Function.Injective (TwoLetters.displayed P))

local notation "d" => PresentationData P hn hi

private theorem eval_substitution (w : Word n) :
    eval (letters d) (subst generatorCode w) = inclusion d (firstEmbedding d (eval (TwoLetters.displayed P) w)) := by
  rw [SmallPresentationStatements.Word.eval_subst, map_eval, map_eval]
  simp only [eval_generatorCode_ambient]

theorem windowCode_value (w : Word n) : eval (letters d) (windowCode w) =
    inclusion d (HNN.windowTestWord (associatedIso d) (firstCopy (eval (TwoLetters.displayed P) w))) := by
  simp only [windowCode, SmallPresentationStatements.Word.eval_append, eval_substitution,
    stableCode_letters, SmallPresentationStatements.Word.eval_power, SmallPresentationStatements.Word.eval_inverse,
    ← map_inv, ← map_pow, ← map_mul]
  congr 1
  simp [HNN.windowTestWord_eq, firstEmbedding, stable, mul_assoc]

/-- The even group element carried by the concrete three-value string. -/
def testElement (w : Word n) : even d :=
  evenEquiv d (HNN.windowTestWord (associatedIso d) (firstCopy (eval (TwoLetters.displayed P) w)) ^ 3)

theorem testString_value (w : Word n) : eval (letters d) (unsigned (testString w)) =
    (testElement P hn hi w : Ambient d) := by
  simp only [testString, eval_unsigned_map_fst _ (letters_square d), SmallPresentationStatements.Word.eval_power,
    windowCode_value, ← map_pow, testElement, evenEquiv_val]

/-- The literal string represents one in the capping presentation for a trivial input word.
For a nontrivial input word, its homogeneous window value is six and its defect bound is four. -/
theorem testString_capping (w : Word n) :
    (P.wordProblem w → eval (PresentedGroup.of (rels := (presentation P).relSet))
      (unsigned (testString w)) = 1) ∧
    (¬ P.wordProblem w → windowCount d (testElement P hn hi w) = 6) := by
  have h := test_words d (eval (TwoLetters.displayed P) w)
  have hw : eval (TwoLetters.displayed P) w = 1 ↔ P.wordProblem w := by
    rw [TwoLetters.displayed, P.eval_of]; rfl
  constructor
  · intro hp
    apply (presentationEquiv P hn hi).injective
    change intoAmbient P hn hi (eval PresentedGroup.of (unsigned (testString w))) = intoAmbient P hn hi 1
    rw [map_eval, map_one]
    simp only [intoAmbient_of, testString_value, testElement,
      (h.1 (hw.mpr hp)).2, one_pow, map_one, Subgroup.coe_one]
  · intro hp
    rw [testElement, windowCount_evenEquiv, (HNN.homogeneousWindowQuasimorphism_homogeneous _).map_pow,
      (h.2 (fun he => hp (hw.mp he))).2]
    norm_num

end

end Undec.ThreeInvolutions
