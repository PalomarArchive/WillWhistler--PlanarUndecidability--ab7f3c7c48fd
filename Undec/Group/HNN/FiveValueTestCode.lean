module

public import Undec.Group.HNN.FiveValuePresentation

/-! The capping and quasimorphism witness for the five-value family. -/

@[expose] public section

namespace Undec.FiveValues

open SmallPresentationStatements (FP Word)
open SmallPresentationStatements.Word (gen inverse power conjugate subst eval map_eval)
open CoordinateLift (firstCoordinate cyclicTuple windowWord)
open TwoLetters (unsigned)
open HNNExtension (of t)

noncomputable section

variable {n m : ℕ} (P : FP n m) [Group.IsPerfect P.Group]
  (hn : ∀ i, TwoLetters.displayed P i ≠ 1) (hi : Function.Injective (TwoLetters.displayed P))

local notation "d" => ThreeInvolutions.PresentationData P hn hi
local notation "Γ" => ThreeInvolutions.Ambient d
local notation "letters₃" => ThreeInvolutions.letters d
abbrev DegreeGroup := (presentation P hn hi).Group
local notation "Δ" => DegreeGroup P hn hi

def windowCode (w : Word n) : Word 2 :=
  let v := subst (liftCode P hn hi) w
  v ++ liftedStableCode ++ v ++ power liftedStableCode 2 ++ v ++ inverse liftedStableCode ++
    v ++ inverse (power liftedStableCode 2)

def testCode (w : Word n) : Word 2 := power (windowCode P hn hi w) 7

/-- The active Fourier letters are the involution, the cycle, and the inverse cycle. -/
def alphabetIndex (a : Fin 2 × Bool) : Fin 3 := if a.1 = 0 then 0 else if a.2 then 1 else 2

def testString (w : Word n) : List (Fin 3) := (testCode P hn hi w).map alphabetIndex

theorem testString_ne_nil (w : Word n) : testString P hn hi w ≠ [] := by
  intro h
  have hword : windowCode P hn hi w ≠ [] := by
    intro h
    simp only [windowCode, List.append_eq_nil_iff] at h
    have ha : liftedStableCode ≠ [] := by decide
    exact ha (by tauto)
  have hp := List.map_eq_nil_iff.mp h
  change (List.replicate 7 (windowCode P hn hi w)).flatten = [] at hp
  rw [List.replicate_succ, List.flatten_cons, List.append_eq_nil_iff] at hp
  exact hword hp.1

/-- Repetition by a fixed exponent is primitive recursive. -/
theorem power_primrec (k : ℕ) : Primrec (fun w : Word 2 => power w k) := by
  induction k with
  | zero => exact Primrec.const []
  | succ k ih => simpa [power, List.replicate_succ] using Primrec.list_append.comp Primrec.id ih

theorem testString_computable : Computable (testString P hn hi : Word n → List (Fin 3)) := by
  have hv := SmallPresentationStatements.Word.subst_primrec (liftCode P hn hi)
  have hstep (s : Word 2) : Primrec fun _ : Word n => s := Primrec.const _
  have hp : Primrec (windowCode P hn hi) :=
    Primrec.list_append.comp (Primrec.list_append.comp (Primrec.list_append.comp
      (Primrec.list_append.comp (Primrec.list_append.comp (Primrec.list_append.comp
        (Primrec.list_append.comp hv (hstep liftedStableCode)) hv) (hstep (power liftedStableCode 2)))
        hv) (hstep (inverse liftedStableCode))) hv) (hstep (inverse (power liftedStableCode 2)))
  exact ((Primrec.list_map Primrec.id ((Primrec.dom_finite alphabetIndex).comp Primrec.snd).to₂).comp
    ((power_primrec 7).comp hp)).to_comp

private theorem eval_windowCode {K : Type*} [Group K] (f : Fin 2 → K) (w : Word n) :
    eval f (windowCode P hn hi w) = windowWord (eval f liftedStableCode) (eval f (subst (liftCode P hn hi) w)) := by
  simp [windowCode, windowWord, mul_assoc]

/-- The two presented generators of the degree group. -/
protected def deltaLetters : Fin 2 → Δ := PresentedGroup.of

open Undec.FiveValues (deltaLetters)

/-- The degrees of the three active letters in the capping presentation. -/
def degreeAlphabet : Fin 3 → Δ := ![deltaLetters P hn hi 0, deltaLetters P hn hi 1, (deltaLetters P hn hi 1)⁻¹]

theorem degreeAlphabet_zero_square : degreeAlphabet P hn hi 0 ^ 2 = 1 := by
  have h := (presentation P hn hi).eval_relator 0
  change eval (deltaLetters P hn hi) (power (gen 0) 2) = 1 at h
  simpa [degreeAlphabet] using h

theorem degreeAlphabet_one_cube : degreeAlphabet P hn hi 1 ^ 3 = 1 := by
  have h := (presentation P hn hi).eval_relator 1
  change eval (deltaLetters P hn hi) (power (gen 1) 3) = 1 at h
  simpa [degreeAlphabet] using h

@[simp] theorem degreeAlphabet_two : degreeAlphabet P hn hi 2 = (degreeAlphabet P hn hi 1)⁻¹ := rfl

/-- The cycle relation and the lifted base relations on the active Fourier letters. -/
def cappingString : Fin (m + 1) → List (Fin 3) :=
  Fin.cases [1, 1, 1] (fun j => ((subst (liftCode P hn hi) (P.relator j)).map alphabetIndex) ++ [1, 1, 1])

theorem cappingString_ne_nil (i : Fin (m + 1)) : cappingString P hn hi i ≠ [] := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [cappingString]
  · change ((subst (liftCode P hn hi) (P.relator j)).map alphabetIndex) ++ [1, 1, 1] ≠ []
    simp

/-- The Fourier alphabet interprets a signed two-generator word with an involutory first letter. -/
theorem eval_alphabet {K : Type*} [Group K] (u s : K) (hu : u ^ 2 = 1) (w : Word 2) :
    eval ![u, s, s⁻¹] (unsigned (w.map alphabetIndex)) = eval ![u, s] w := by
  have hui : u⁻¹ = u := inv_eq_of_mul_eq_one_right (by simpa [pow_two] using hu)
  induction w with
  | nil => simp [unsigned]
  | cons a w ih =>
    obtain ⟨i, b⟩ := a
    fin_cases i <;> cases b <;> simp [unsigned, alphabetIndex, hui, ← ih]

theorem cappingString_value (i : Fin (m + 1)) :
    eval (degreeAlphabet P hn hi) (unsigned (cappingString P hn hi i)) = 1 := by
  have hs : eval (degreeAlphabet P hn hi) (unsigned [1, 1, 1]) = 1 := by
    have he := degreeAlphabet_one_cube P hn hi
    rw [TwoLetters.eval_unsigned]
    simpa [pow_succ, mul_assoc] using he
  refine Fin.cases hs (fun j => ?_) i
  change eval (degreeAlphabet P hn hi) (unsigned (((subst (liftCode P hn hi) (P.relator j)).map
    alphabetIndex) ++ [1, 1, 1])) = 1
  have hu : deltaLetters P hn hi 0 ^ 2 = 1 := degreeAlphabet_zero_square P hn hi
  have hf : ![deltaLetters P hn hi 0, deltaLetters P hn hi 1] = deltaLetters P hn hi := by
    funext i
    fin_cases i <;> rfl
  have h := (presentation P hn hi).eval_relator j.succ.succ
  change eval (deltaLetters P hn hi) (subst (liftCode P hn hi) (P.relator j)) = 1 at h
  rw [show unsigned (((subst (liftCode P hn hi) (P.relator j)).map alphabetIndex) ++ [1, 1, 1]) =
      unsigned ((subst (liftCode P hn hi) (P.relator j)).map alphabetIndex) ++ unsigned [1, 1, 1] from
    List.map_append, SmallPresentationStatements.Word.eval_append, hs, mul_one,
    degreeAlphabet, eval_alphabet _ _ hu, hf, h]

/-- The element read by the literal five-value string in the capping presentation. -/
def testRead (w : Word n) : Δ := eval (degreeAlphabet P hn hi) (unsigned (testString P hn hi w))

theorem testRead_eq (w : Word n) : testRead P hn hi w = eval (deltaLetters P hn hi) (testCode P hn hi w) := by
  have he : ![deltaLetters P hn hi 0, deltaLetters P hn hi 1] = deltaLetters P hn hi := by
    funext i
    fin_cases i <;> rfl
  have hu : deltaLetters P hn hi 0 ^ 2 = 1 := degreeAlphabet_zero_square P hn hi
  change eval (degreeAlphabet P hn hi) (unsigned ((testCode P hn hi w).map alphabetIndex)) = _
  rw [degreeAlphabet, eval_alphabet _ _ hu, he]

/-- The window test word before embedding it into the cyclic triple group. -/
protected def originalWindow (w : Word n) : ThreeInvolutions.Extension d :=
  HNN.windowTestWord (ThreeInvolutions.associatedIso d)
    (ThreeInvolutions.firstCopy (eval (TwoLetters.displayed P) w))

open Undec.FiveValues (originalWindow)

theorem eval_windowCode_ambient (w : Word n) :
    eval (ambientLetters P hn hi) (windowCode P hn hi w) =
      SemidirectProduct.inl (firstCoordinate (ThreeInvolutions.inclusion d (originalWindow P hn hi w))) := by
  let a := cyclicTuple letters₃ 0 * cyclicTuple letters₃ 1
  let x := baseEmbedding P hn hi (eval (TwoLetters.displayed P) w)
  have ha : a 0 = ThreeInvolutions.inclusion d (ThreeInvolutions.stable d) := by
    change letters₃ (0 + 0) * letters₃ (1 + 0) = _
    simp [mul_assoc]
  have he : windowWord (a 0) x = ThreeInvolutions.inclusion d (originalWindow P hn hi w) := by
    change windowWord (a 0) (ThreeInvolutions.inclusion d
      (ThreeInvolutions.firstEmbedding d (eval (TwoLetters.displayed P) w))) = _
    rw [ha, ← CoordinateLift.map_windowWord]
    congr 1
    simp [originalWindow, HNN.windowTestWord_eq, ThreeInvolutions.firstEmbedding, ThreeInvolutions.stable,
      windowWord, mul_assoc]
  rw [eval_windowCode, eval_liftedStableCode, eval_liftSubst, ← CoordinateLift.map_windowWord,
    CoordinateLift.windowWord_firstCoordinate]
  exact congrArg SemidirectProduct.inl (congrArg firstCoordinate he)

theorem testRead_ambient (w : Word n) :
    (CoordinateLift.rotatingSubgroup letters₃).subtype (intoRotating P hn hi (testRead P hn hi w)) =
      SemidirectProduct.inl (firstCoordinate (ThreeInvolutions.inclusion d ((originalWindow P hn hi w) ^ 7))) := by
  rw [testRead_eq]
  change (CoordinateLift.rotatingSubgroup letters₃).subtype (intoRotating P hn hi
    (eval (PresentedGroup.of (rels := (presentation P hn hi).relSet)) (testCode P hn hi w))) = _
  rw [eval_presented_into_ambient, testCode, SmallPresentationStatements.Word.eval_power,
    eval_windowCode_ambient]
  simp only [map_pow]

def coordinateSubgroup : Subgroup (CoordinateLift.rotatingSubgroup letters₃) :=
  CoordinateLift.coordinateSubgroup letters₃ (ThreeInvolutions.even d)

/-- The finite-index subgroup of the degree group on which the count is defined. -/
def degreeSubgroup : Subgroup Δ := (coordinateSubgroup P hn hi).comap (intoRotating P hn hi)

instance : (degreeSubgroup P hn hi).Normal := by
  unfold degreeSubgroup coordinateSubgroup
  infer_instance

instance : (degreeSubgroup P hn hi).FiniteIndex := by
  unfold degreeSubgroup coordinateSubgroup
  infer_instance

def toCoordinateSubgroup : degreeSubgroup P hn hi →* coordinateSubgroup P hn hi :=
  ((intoRotating P hn hi).comp (degreeSubgroup P hn hi).subtype).codRestrict
    (coordinateSubgroup P hn hi) (fun x => x.property)

/-- The sum of the three homogeneous window counts pulled back to the degree group. -/
def degreeQuasimorphism : Quasimorphism (degreeSubgroup P hn hi) where
  toFun x := CoordinateLift.coordinateSum letters₃ (ThreeInvolutions.even d) (ThreeInvolutions.windowCount d)
    (toCoordinateSubgroup P hn hi x)
  defectBound := 12
  defectBound_nonneg := by norm_num
  defect_le x y := by
    let q := CoordinateLift.coordinateSum letters₃ (ThreeInvolutions.even d) (ThreeInvolutions.windowCount d)
    let f := toCoordinateSubgroup P hn hi
    have h : q.defectBound = 12 := by norm_num [q]
    change |q (f (x * y)) - q (f x) - q (f y)| ≤ 12
    rw [map_mul, ← h]
    exact q.defect_le (f x) (f y)

@[simp] theorem degreeQuasimorphism_defectBound : (degreeQuasimorphism P hn hi).defectBound = 12 := rfl

theorem degreeQuasimorphism_homogeneous : Quasimorphism.Homogeneous (degreeQuasimorphism P hn hi) := by
  intro x k
  change CoordinateLift.coordinateSum letters₃ (ThreeInvolutions.even d) (ThreeInvolutions.windowCount d)
    (toCoordinateSubgroup P hn hi (x ^ k)) = _
  rw [map_zpow]
  exact CoordinateLift.coordinateSum_homogeneous _ _ _ (ThreeInvolutions.windowCount_homogeneous d) _ _

def degreeConjugate (g : Δ) (x : degreeSubgroup P hn hi) : degreeSubgroup P hn hi :=
  ⟨g * x.val * g⁻¹, Subgroup.Normal.conj_mem inferInstance _ x.property g⟩

theorem degreeQuasimorphism_invariant (g : Δ) (x : degreeSubgroup P hn hi) :
    degreeQuasimorphism P hn hi (degreeConjugate P hn hi g x) = degreeQuasimorphism P hn hi x := by
  have he : toCoordinateSubgroup P hn hi (degreeConjugate P hn hi g x) =
      CoordinateLift.conjugate letters₃ (ThreeInvolutions.even d) (intoRotating P hn hi g)
        (toCoordinateSubgroup P hn hi x) := by
    apply Subtype.ext
    change intoRotating P hn hi (g * x.val * g⁻¹) = _
    simp only [map_mul, map_inv]
    rfl
  change CoordinateLift.coordinateSum letters₃ (ThreeInvolutions.even d) (ThreeInvolutions.windowCount d)
    (toCoordinateSubgroup P hn hi (degreeConjugate P hn hi g x)) = _
  rw [he]
  exact CoordinateLift.coordinateSum_conjugate _ _ _ (ThreeInvolutions.windowCount_invariant d) _ _

theorem testRead_in_degreeSubgroup (w : Word n) : testRead P hn hi w ∈ degreeSubgroup P hn hi := by
  change intoRotating P hn hi (testRead P hn hi w) ∈ CoordinateLift.coordinateSubgroup letters₃ (ThreeInvolutions.even d)
  rw [CoordinateLift.mem_coordinateSubgroup]
  have he := testRead_ambient P hn hi w
  refine ⟨congrArg SemidirectProduct.right he, ?_⟩
  intro i
  have hl := congrArg SemidirectProduct.left he
  change (intoRotating P hn hi (testRead P hn hi w)).val.left = _ at hl
  rw [hl]
  change firstCoordinate (ThreeInvolutions.inclusion d ((originalWindow P hn hi w) ^ 7)) i ∈ _
  by_cases h : i = 0
  · subst i
    rw [CoordinateLift.firstCoordinate_zero]
    exact ⟨_, rfl⟩
  · simp [h]

def testElement (w : Word n) : degreeSubgroup P hn hi := ⟨testRead P hn hi w, testRead_in_degreeSubgroup P hn hi w⟩

/-- The same literal string caps in `Δ` for a trivial input and has homogeneous value fourteen
for a nontrivial input. Its quasimorphism has defect at most twelve. -/
theorem testString_capping (w : Word n) :
    (P.wordProblem w → testRead P hn hi w = 1) ∧
    (¬ P.wordProblem w → degreeQuasimorphism P hn hi (testElement P hn hi w) = 14) := by
  have hw : eval (TwoLetters.displayed P) w = 1 ↔ P.wordProblem w := by
    rw [TwoLetters.displayed, P.eval_of]; rfl
  constructor
  · intro hp
    rw [testRead_eq, testCode, SmallPresentationStatements.Word.eval_power, eval_windowCode]
    change windowWord (eval (deltaLetters P hn hi) liftedStableCode)
      (eval (PresentedGroup.of (rels := (presentation P hn hi).relSet)) (subst (liftCode P hn hi) w)) ^ 7 = 1
    rw [eval_subst_presentation, hw.mpr hp, map_one, CoordinateLift.windowWord_one, one_pow]
  · intro hp
    let y := ThreeInvolutions.evenEquiv d ((originalWindow P hn hi w) ^ 7)
    have h := CoordinateLift.coordinateSum_firstCoordinate letters₃ (ThreeInvolutions.even d)
      (ThreeInvolutions.windowCount d) (ThreeInvolutions.windowCount_homogeneous d)
      (toCoordinateSubgroup P hn hi (testElement P hn hi w)) y
    have hh : degreeQuasimorphism P hn hi (testElement P hn hi w) = ThreeInvolutions.windowCount d y :=
      h (congrArg SemidirectProduct.left (testRead_ambient P hn hi w))
    have htest := ThreeInvolutions.test_words d (eval (TwoLetters.displayed P) w)
    rw [hh, show y = ThreeInvolutions.evenEquiv d ((originalWindow P hn hi w) ^ 7) from rfl,
      ThreeInvolutions.windowCount_evenEquiv, (HNN.homogeneousWindowQuasimorphism_homogeneous _).map_pow,
      originalWindow, (htest.2 (fun he => hp (hw.mp he))).2]
    norm_num

end

end Undec.FiveValues
