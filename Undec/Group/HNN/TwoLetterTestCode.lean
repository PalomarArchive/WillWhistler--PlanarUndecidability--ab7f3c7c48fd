module

public import Undec.Group.HNN.TwoLetterPresentation

/-! The positive relators and test strings used both for capping and for the count. -/

@[expose] public section

namespace Undec.TwoLetters

open SmallPresentationStatements (FP Word)
open SmallPresentationStatements.Word (gen inverse power subst eval map_eval)
open SmallPresentationStatements.Conversion (presentationHom)
open BinaryCoproduct (left)
open HNNExtension (of)

variable {n m : ℕ} {K : Type*} [Group K]

/-- The positive block representing one signed generator. -/
protected def positiveBlock (a : Fin 2 × Bool) : List (Fin 2) :=
  if a.1 = 0 then if a.2 then [0] else [1, 0, 1] else [0, 1]

open Undec.TwoLetters (positiveBlock)

/-- Translate words in `a,u₀` into positive words in `a,a⁻¹u₀`. -/
def positiveCode (w : Word 2) : List (Fin 2) := w.flatMap positiveBlock

theorem positiveCode_primrec : Primrec positiveCode :=
  Primrec.list_flatMap Primrec.id ((Primrec.dom_finite positiveBlock).comp Primrec.snd).to₂

theorem positiveCode_ne_nil {w : Word 2} (h : w ≠ []) : positiveCode w ≠ [] := by
  cases w with
  | nil => exact (h rfl).elim
  | cons a w =>
    rcases a with ⟨i, b⟩
    fin_cases i <;> cases b <;> simp [positiveCode, positiveBlock]

theorem positiveCode_length_le (w : Word 2) : (positiveCode w).length ≤ 3 * w.length := by
  induction w with
  | nil => simp [positiveCode]
  | cons a w ih =>
    have ha : (positiveBlock a).length ≤ 3 := by
      obtain ⟨i, b⟩ := a
      fin_cases i <;> cases b <;> simp [positiveBlock]
    change (positiveBlock a ++ positiveCode w).length ≤ 3 * (a :: w).length
    simp only [List.length_append, List.length_cons]
    omega

private theorem positiveBlock_value (a b : K) (h : (a * b) * (a * b) = 1) (c : Fin 2 × Bool) :
    ((positiveBlock c).map ![a, b]).prod =
      if c.2 then (![a, a * b] : Fin 2 → K) c.1 else ((![a, a * b] : Fin 2 → K) c.1)⁻¹ := by
  have ha : b * (a * b) = a⁻¹ := by
    calc
      _ = a⁻¹ * ((a * b) * (a * b)) := by group
      _ = _ := by rw [h, mul_one]
  have hu : (a * b)⁻¹ = a * b := inv_eq_of_mul_eq_one_right h
  obtain ⟨i, c⟩ := c
  fin_cases i <;> cases c <;> simp [positiveBlock, ha, hu]

/-- The translation preserves evaluation whenever the letters satisfy `0101`. -/
theorem positiveCode_value (a b : K) (h : (a * b) * (a * b) = 1) (w : Word 2) :
    ((positiveCode w).map ![a, b]).prod = eval ![a, a * b] w := by
  induction w with
  | nil => simp [positiveCode]
  | cons c w ih =>
    change ((positiveBlock c ++ positiveCode w).map ![a, b]).prod = eval ![a, a * b] (c :: w)
    rw [List.map_append, List.prod_append, positiveBlock_value a b h, ih,
      SmallPresentationStatements.Word.eval_cons]

/-- Treat a string as a word with all letters positive. -/
def unsigned {k : ℕ} (w : List (Fin k)) : Word k := w.map (·, true)

@[simp] theorem eval_unsigned {k : ℕ} (f : Fin k → K) (w : List (Fin k)) :
    eval f (unsigned w) = (w.map f).prod := by
  induction w with
  | nil => simp [unsigned]
  | cons i w ih => simpa [unsigned] using congrArg (f i * ·) ih

theorem eval_unsigned_map_fst {k : ℕ} (f : Fin k → K) (hf : ∀ i, f i ^ 2 = 1) (w : Word k) :
    eval f (unsigned (w.map Prod.fst)) = eval f w := by
  have hi (i : Fin k) : (f i)⁻¹ = f i :=
    inv_eq_of_mul_eq_one_right (by simpa [pow_two] using hf i)
  induction w with
  | nil => simp
  | cons a w ih =>
    obtain ⟨i, s⟩ := a
    cases s <;> simp [unsigned, hi, ← ih]

/-- The positive spelling of the involution relation. -/
protected def fourBits : List (Fin 2) := [0, 1, 0, 1]

open Undec.TwoLetters (fourBits)

/-- The capping strings. Appending `0101` ensures a nonempty string even for an empty base relator. -/
def cappingString (P : FP n m) : Fin (m + 1) → List (Fin 2) :=
  Fin.cases fourBits (fun i => positiveCode (subst generatorCode (P.relator i)) ++ fourBits)

theorem cappingString_ne_nil (P : FP n m) (i : Fin (m + 1)) : cappingString P i ≠ [] := by
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [cappingString, fourBits]

/-- The positive presentation on `a,a⁻¹u₀` for the capping lemma. -/
def cappingPresentation (P : FP n m) : FP 2 (m + 1) := ⟨fun i => unsigned (cappingString P i)⟩

section Capping

variable (P : FP n m)

private def p₀ : (cappingPresentation P).Group := PresentedGroup.of 0

private def p₁ : (cappingPresentation P).Group := PresentedGroup.of 1

private def s₀ : (presentation P).Group := PresentedGroup.of 0

private def s₁ : (presentation P).Group := PresentedGroup.of 1

private theorem p_square : (p₀ P * p₁ P) * (p₀ P * p₁ P) = 1 := by
  have h := (cappingPresentation P).eval_relator 0
  change eval (PresentedGroup.of (rels := (cappingPresentation P).relSet)) (unsigned fourBits) = 1 at h
  simpa [fourBits, p₀, p₁, mul_assoc] using h

private theorem s_square : s₁ P * s₁ P = 1 := by
  have h := (presentation P).eval_relator 0
  change eval (PresentedGroup.of (rels := (presentation P).relSet)) (power (gen 1) 2) = 1 at h
  simpa [s₁, pow_two] using h

private theorem p_letters : PresentedGroup.of (rels := (cappingPresentation P).relSet) = ![p₀ P, p₁ P] := by
  funext i
  fin_cases i <;> rfl

private theorem s_letters : PresentedGroup.of (rels := (presentation P).relSet) = ![s₀ P, s₁ P] := by
  funext i
  fin_cases i <;> rfl

private theorem neutral_bits (a b : K) (h : (a * b) * (a * b) = 1) :
    (fourBits.map ![a, b]).prod = 1 := by simpa [fourBits, mul_assoc] using h

private def toSigned : (cappingPresentation P).Group →* (presentation P).Group :=
  presentationHom _ ![s₀ P, (s₀ P)⁻¹ * s₁ P] (by
    intro i
    have hmul : s₀ P * ((s₀ P)⁻¹ * s₁ P) = s₁ P := by simp
    have hsq : (s₀ P * ((s₀ P)⁻¹ * s₁ P)) * (s₀ P * ((s₀ P)⁻¹ * s₁ P)) = 1 := by
      rw [hmul]
      exact s_square P
    refine Fin.cases ?_ (fun j => ?_) i
    · change eval ![s₀ P, (s₀ P)⁻¹ * s₁ P] (unsigned fourBits) = 1
      exact (eval_unsigned _ _).trans (neutral_bits _ _ hsq)
    · change eval ![s₀ P, (s₀ P)⁻¹ * s₁ P]
        (unsigned (positiveCode (subst generatorCode (P.relator j)) ++ fourBits)) = 1
      rw [eval_unsigned, List.map_append, List.prod_append, neutral_bits _ _ hsq, mul_one,
        positiveCode_value _ _ hsq, hmul, ← s_letters P]
      exact (presentation P).eval_relator j.succ)

private def toPositive : (presentation P).Group →* (cappingPresentation P).Group :=
  presentationHom _ ![p₀ P, p₀ P * p₁ P] (by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · change eval ![p₀ P, p₀ P * p₁ P] (power (gen 1) 2) = 1
      simpa [pow_two] using p_square P
    · have h := (cappingPresentation P).eval_relator j.succ
      change eval (PresentedGroup.of (rels := (cappingPresentation P).relSet))
        (unsigned (positiveCode (subst generatorCode (P.relator j)) ++ fourBits)) = 1 at h
      rw [p_letters, eval_unsigned, List.map_append, List.prod_append, neutral_bits _ _ (p_square P),
        mul_one, positiveCode_value _ _ (p_square P)] at h
      exact h)

/-- The positive strings present the same group, with the second generator `a⁻¹u₀`. -/
@[no_expose] def cappingEquiv : (cappingPresentation P).Group ≃* (presentation P).Group where
  toFun := toSigned P
  invFun := toPositive P
  map_mul' := map_mul (toSigned P)
  left_inv := by
    have he : (toPositive P).comp (toSigned P) = MonoidHom.id _ := by
      apply PresentedGroup.ext
      intro i
      fin_cases i <;> simp [toSigned, toPositive, p₀, p₁, s₀, s₁]
    exact DFunLike.congr_fun he
  right_inv := by
    have he : (toSigned P).comp (toPositive P) = MonoidHom.id _ := by
      apply PresentedGroup.ext
      intro i
      fin_cases i <;> simp [toSigned, toPositive, p₀, p₁, s₀, s₁]
    exact DFunLike.congr_fun he

@[simp] theorem cappingEquiv_zero : cappingEquiv P (PresentedGroup.of 0) = PresentedGroup.of 0 := by
  simp [cappingEquiv, toSigned, s₀]

@[simp] theorem cappingEquiv_one : cappingEquiv P (PresentedGroup.of 1) =
    (PresentedGroup.of 0)⁻¹ * PresentedGroup.of 1 := by
  simp [cappingEquiv, toSigned, s₀, s₁]

end Capping

/-- The signed pair test word after substituting the displayed base generators. -/
def pairCode (w : Word n) : Word 2 :=
  let v := subst generatorCode w
  v ++ gen 0 ++ v ++ gen 0 ++ v ++ inverse (power (gen 0) 2)

/-- The test string of the two-value family, with homogeneous pair-count value three. -/
def testString (w : Word n) : List (Fin 2) := positiveCode (power (pairCode w) 3)

theorem testString_computable : Computable (testString : Word n → List (Fin 2)) := by
  have hv := SmallPresentationStatements.Word.subst_primrec (generatorCode : Fin n → Word 2)
  have hg : Primrec fun _ : Word n => (gen 0 : Word 2) := Primrec.const _
  have ht : Primrec fun _ : Word n => inverse (power (gen 0) 2 : Word 2) := Primrec.const _
  have hp : Primrec (pairCode : Word n → Word 2) :=
    Primrec.list_append.comp (Primrec.list_append.comp (Primrec.list_append.comp
      (Primrec.list_append.comp (Primrec.list_append.comp hv hg) hv) hg) hv) ht
  have h3 : Primrec fun w : Word 2 => power w 3 := by
    simpa [power, List.replicate_succ, List.flatten_cons] using
      Primrec.list_append.comp Primrec.id (Primrec.list_append.comp Primrec.id
        (Primrec.list_append.comp Primrec.id (Primrec.const ([] : Word 2))))
  exact (positiveCode_primrec.comp (h3.comp hp)).to_comp

theorem testString_ne_nil (w : Word n) : testString w ≠ [] := by
  apply positiveCode_ne_nil
  simp [pairCode, power, gen]

noncomputable section

variable (P : FP n m) (hn : ∀ i, displayed P i ≠ 1) (hi : Function.Injective (displayed P))

local notation "d" => PresentationData P hn hi

/-- The capping presentation realizes the extension on the positive letters. -/
def cappingExtensionEquiv : (cappingPresentation P).Group ≃* Extension d :=
  (cappingEquiv P).trans (presentationEquiv P hn hi)

@[simp] theorem cappingExtensionEquiv_zero :
    cappingExtensionEquiv P hn hi (PresentedGroup.of 0) = stable d := by
  simp only [cappingExtensionEquiv, MulEquiv.trans_apply, cappingEquiv_zero]
  exact intoExtension_a P hn hi

@[simp] theorem cappingExtensionEquiv_one :
    cappingExtensionEquiv P hn hi (PresentedGroup.of 1) = secondLetter d := by
  simp only [cappingExtensionEquiv, MulEquiv.trans_apply, cappingEquiv_one, map_mul, map_inv]
  change (intoExtension P hn hi (PresentedGroup.of 0))⁻¹ * intoExtension P hn hi (PresentedGroup.of 1) = _
  simp [secondLetter]

private theorem eval_pairCode (w : Word n) : eval ![stable d, involution d] (pairCode w) =
    HNN.pairTestWord (associatedIso d) (left (eval (displayed P) w)) := by
  have he : eval ![stable d, involution d] (subst generatorCode w) = baseEmbedding d (eval (displayed P) w) := by
    rw [SmallPresentationStatements.Word.eval_subst, map_eval]
    simp only [eval_generatorCode_extension]
  simp only [pairCode, SmallPresentationStatements.Word.eval_append,
    SmallPresentationStatements.Word.eval_gen, SmallPresentationStatements.Word.eval_power,
    SmallPresentationStatements.Word.eval_inverse, Matrix.cons_val_zero, he]
  simp [HNN.pairTestWord_eq, baseEmbedding, stable, mul_assoc]

/-- Evaluating the literal bit string in the two-letter group gives the cube of the test word. -/
theorem testString_value (w : Word n) :
    ((testString w).map ![stable d, secondLetter d]).prod =
      HNN.pairTestWord (associatedIso d) (left (eval (displayed P) w)) ^ 3 := by
  have hu : stable d * secondLetter d = involution d := by simp [secondLetter]
  have hs : (stable d * secondLetter d) * (stable d * secondLetter d) = 1 := by rw [hu, involution_mul_self]
  rw [testString, positiveCode_value _ _ hs, hu, SmallPresentationStatements.Word.eval_power, eval_pairCode]

/-- The concrete capping test for the two-value family. The same computable string
spells the identity on the hard side and has value three on the easy side. -/
theorem testString_capping (w : Word n) :
    let read := ((testString w).map ![stable d, secondLetter d]).prod
    (P.wordProblem w → eval (PresentedGroup.of (rels := (cappingPresentation P).relSet))
      (unsigned (testString w)) = 1) ∧
      (¬ P.wordProblem w → HNN.homogeneousPairQuasimorphism (associatedIso d) read = 3) := by
  dsimp only
  have h := pair_test_word (displayed P) hn hi (eval (displayed P) w)
  have hw : eval (displayed P) w = 1 ↔ P.wordProblem w := by rw [displayed, P.eval_of]; rfl
  constructor
  · intro hp
    apply (cappingExtensionEquiv P hn hi).injective
    let e := (cappingExtensionEquiv P hn hi).toMonoidHom
    change e (eval (PresentedGroup.of (rels := (cappingPresentation P).relSet)) (unsigned (testString w))) = e 1
    rw [map_eval e, map_one]
    have he : (fun i => e (PresentedGroup.of i)) = ![stable d, secondLetter d] := by
      funext i
      fin_cases i <;> simp [e]
    rw [he, eval_unsigned, testString_value, h.1 (hw.mpr hp), one_pow]
  · intro hp
    rw [testString_value, (HNN.homogeneousPairQuasimorphism_homogeneous _).map_pow,
      h.2 (fun he => hp (hw.mp he))]
    norm_num

end

end Undec.TwoLetters
