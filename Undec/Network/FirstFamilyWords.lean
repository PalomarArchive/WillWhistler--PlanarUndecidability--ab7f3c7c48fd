module

public import Undec.Group.FirstFamilyCounts
public import Undec.Network.PresentedCaps

/-! The signed alphabet, relator words, and switching word of the first family. -/

@[expose] public section

namespace Undec.FirstFamily

open SmallPresentationStatements (FP)
open SmallPresentationStatements.Word (eval)
open Network.Caps

variable {n m : ℕ}

/-- The input generators and the extra generator, each with two formal signs. -/
abbrev alphabetSize (n : ℕ) := (n + 1) * 2

/-- The value associated to an unsigned generator and a formal sign. -/
def signedIndex (n : ℕ) : Fin (n + 1) × Bool ≃ Fin (alphabetSize n) :=
  (Equiv.prodCongr (Equiv.refl _) finTwoEquiv.symm).trans finProdFinEquiv

def letter (i : Fin (n + 1)) (positive : Bool) : Fin (alphabetSize n) :=
  signedIndex n (i, positive)

/-- The formal inverse of a letter. -/
def dual (a : Fin (alphabetSize n)) : Fin (alphabetSize n) :=
  let p := (signedIndex n).symm a
  letter p.1 (!p.2)

@[simp] theorem dual_letter (i : Fin (n + 1)) (s : Bool) : dual (letter i s) = letter i (!s) := by
  simp [dual, letter]

theorem dual_involutive (n : ℕ) : Function.Involutive (dual (n := n)) := by
  intro a
  obtain ⟨⟨i, s⟩, rfl⟩ := (signedIndex n).surjective a
  change dual (dual (letter i s)) = letter i s
  simp

def extra (n : ℕ) : Fin (alphabetSize n) := letter (Fin.last n) true

/-- The displayed generator in the free extension before reading its sign. -/
def positiveDegree (P : FP n m) (i : Fin (n + 1)) : FreeExtension P.Group :=
  Fin.lastCases (freeLetter P.Group) (fun j => BinaryCoproduct.left (PresentedGroup.of j)) i

/-- The degrees of letters in the free extension of the input group. -/
def degree (P : FP n m) (a : Fin (alphabetSize n)) : FreeExtension P.Group :=
  let p := (signedIndex n).symm a
  if p.2 then positiveDegree P p.1 else (positiveDegree P p.1)⁻¹

@[simp] private theorem degree_letter (P : FP n m) (i : Fin (n + 1)) (s : Bool) :
    degree P (letter i s) = if s then positiveDegree P i else (positiveDegree P i)⁻¹ := by
  simp [degree, letter]

theorem degree_dual (P : FP n m) (a : Fin (alphabetSize n)) : degree P (dual a) = (degree P a)⁻¹ := by
  obtain ⟨⟨i, s⟩, rfl⟩ := (signedIndex n).surjective a
  change degree P (dual (letter i s)) = (degree P (letter i s))⁻¹
  cases s <;> simp

@[simp] theorem degree_extra (P : FP n m) : degree P (extra n) = freeLetter P.Group := by
  simp [extra, positiveDegree]

/-- Replace the sign bit of each input generator by the corresponding value. -/
def encodeInput (w : Word n) : List (Fin (alphabetSize n)) :=
  w.map fun p => letter p.1.castSucc p.2

theorem encodeInput_primrec : Primrec (encodeInput : Word n → List (Fin (alphabetSize n))) :=
  Primrec.list_map Primrec.id ((Primrec.dom_finite
    (fun p : Fin n × Bool => letter p.1.castSucc p.2)).comp Primrec.snd).to₂

private theorem encodeInput_eq_interpretWord (w : Word n) :
    encodeInput w = interpretWord (fun i => letter i.castSucc true) dual w := by
  unfold encodeInput interpretWord
  apply List.map_congr_left
  rintro ⟨i, s⟩ _
  cases s <;> simp

theorem encodeInput_reading (P : FP n m) (w : Word n) :
    ((encodeInput w).map (degree P)).prod = BinaryCoproduct.left (eval PresentedGroup.of w) := by
  induction w with
  | nil => simp [encodeInput]
  | cons p w ih =>
    obtain ⟨i, s⟩ := p
    change degree P (letter i.castSucc s) * ((encodeInput w).map (degree P)).prod = _
    rw [ih, SmallPresentationStatements.Word.eval_cons, map_mul]
    cases s <;> simp [positiveDegree]

/-- The literal string `w a w a w a⁻¹ a⁻¹`. -/
def testBlock (w : Word n) : List (Fin (alphabetSize n)) :=
  let v := encodeInput w
  let a := extra n
  v ++ [a] ++ v ++ [a] ++ v ++ [dual a, dual a]

/-- The switch tile spells three copies of the test block. -/
def testString (w : Word n) : List (Fin (alphabetSize n)) :=
  testBlock w ++ (testBlock w ++ testBlock w)

theorem testString_length (w : Word n) : (testString w).length = 9 * w.length + 12 := by
  simp only [testString, testBlock, encodeInput, List.length_append, List.length_map, List.length_cons,
    List.length_nil]
  omega

theorem testString_ne_nil (w : Word n) : testString w ≠ [] := by
  intro h
  have length := testString_length w
  rw [h, List.length_nil] at length
  omega

theorem testString_primrec : Primrec (testString : Word n → List (Fin (alphabetSize n))) := by
  have word := encodeInput_primrec (n := n)
  have a : Primrec (fun _ : Word n => [extra n]) := Primrec.const _
  have aa : Primrec (fun _ : Word n => [dual (extra n), dual (extra n)]) := Primrec.const _
  have block : Primrec (testBlock : Word n → List (Fin (alphabetSize n))) :=
    Primrec.list_append.comp (Primrec.list_append.comp (Primrec.list_append.comp
      (Primrec.list_append.comp (Primrec.list_append.comp word a) word) a) word) aa
  exact Primrec.list_append.comp block (Primrec.list_append.comp block block)

theorem testBlock_reading (P : FP n m) (w : Word n) :
    ((testBlock w).map (degree P)).prod = testElement (eval PresentedGroup.of w : P.Group) := by
  simp only [testBlock, List.map_append, List.prod_append, encodeInput_reading P, List.map_cons,
    degree_extra, degree_dual, List.map_nil, List.prod_cons, List.prod_nil, mul_one, testElement, pow_two]

theorem testString_reading (P : FP n m) (w : Word n) :
    ((testString w).map (degree P)).prod = testElement (eval PresentedGroup.of w : P.Group) ^ 3 := by
  simp only [testString, List.map_append, List.prod_append, testBlock_reading P, pow_succ, pow_zero,
    one_mul, mul_assoc]

theorem testString_count (P : FP n m) (w : Word n) (h : ¬ P.wordProblem w) :
    homogeneousSyllableCount P.Group ((testString w).map (degree P)).prod = 3 := by
  have nontrivial : (eval PresentedGroup.of w : P.Group) ≠ 1 := by simpa [FP.wordProblem] using h
  rw [testString_reading, (homogeneousSyllableCount_homogeneous _).map_pow, testElement_count _ nontrivial]
  norm_num

/-- The literal input relators. Empty words contribute no tensor or group relation. -/
def relatorWords (P : FP n m) : List (List (Fin (alphabetSize n))) :=
  (List.ofFn (encodeInput ∘ P.relator)).filter (· ≠ [])

/-- The relator tiles in both orientations. -/
def backgroundWords (P : FP n m) : List (List (Fin (alphabetSize n))) :=
  relatorWords P ++ (relatorWords P).map (inverseWord dual)

private theorem relatorWords_ne_nil (P : FP n m) {row : List (Fin (alphabetSize n))}
    (h : row ∈ relatorWords P) : row ≠ [] :=
  of_decide_eq_true (List.mem_filter.mp h).2

theorem backgroundWords_ne_nil (P : FP n m) {row : List (Fin (alphabetSize n))}
    (h : row ∈ backgroundWords P) : row ≠ [] := by
  rcases List.mem_append.mp h with h | h
  · exact relatorWords_ne_nil P h
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
    simpa [inverseWord] using relatorWords_ne_nil P hv

theorem backgroundWords_reading (P : FP n m) {row : List (Fin (alphabetSize n))}
    (h : row ∈ backgroundWords P) : (row.map (degree P)).prod = 1 := by
  have relator (v : List (Fin (alphabetSize n))) (hv : v ∈ relatorWords P) :
      (v.map (degree P)).prod = 1 := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (List.mem_filter.mp hv).1
    change ((encodeInput (P.relator i)).map (degree P)).prod = 1
    rw [encodeInput_reading, P.eval_relator, map_one]
  rcases List.mem_append.mp h with h | h
  · exact relator row h
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
    rw [inverseWord, List.map_map, List.map_reverse]
    change (v.map fun a => degree P (dual a)).reverse.prod = 1
    simp only [degree_dual]
    have h := List.prod_inv_reverse (v.map (degree P))
    rw [List.map_map, relator v hv, inv_one] at h
    exact h.symm

/-- The capping presentation proves the literal hub word trivial for each trivial input. -/
theorem testString_capping (P : FP n m) (w : Word n) (hw : P.wordProblem w) :
    wordValue dual {row | row ∈ relatorWords P} (testString w) = 1 := by
  let rels : Set (List (Fin (alphabetSize n))) := {row | row ∈ relatorWords P}
  have relator (i : Fin m) :
      wordValue dual rels (interpretWord (fun j => letter j.castSucc true) dual (P.relator i)) = 1 := by
    rw [← encodeInput_eq_interpretWord]
    by_cases empty : encodeInput (P.relator i) = []
    · rw [empty]
      rfl
    · apply wordValue_eq_one_of_rel
      change encodeInput (P.relator i) ∈ relatorWords P
      exact List.mem_filter.mpr ⟨List.mem_ofFn.mpr ⟨i, rfl⟩, decide_eq_true empty⟩
  have trivial : wordValue dual rels (encodeInput w) = 1 := by
    rw [encodeInput_eq_interpretWord]
    exact wordValue_of_presentation P (fun j => letter j.castSucc true) dual rels relator w
      ((P.eval_of w).trans hw)
  have block : wordValue dual rels (testBlock w) = 1 := by
    simp only [testBlock, wordValue_append, trivial, one_mul, mul_one]
    simp only [wordValue_eq_prod, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      generator_dual]
    group
  change wordValue dual rels (testString w) = 1
  simp only [testString, wordValue_append, block, mul_one]

/-- A numbered cap picture with the test string at its hub. -/
theorem testString_picture (P : FP n m) (w : Word n) (hw : P.wordProblem w) :
    Nonempty (NumberedPicture dual (orientedRelators dual {row | row ∈ relatorWords P}) (testString w)) :=
  numbered_picture_of_trivial dual (dual_involutive n) _ _ (testString_capping P w hw)

end Undec.FirstFamily
