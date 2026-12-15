module

public import Undec.Group.HNN.FiveValueReflectionLift
public import Undec.Group.HNN.FiveValueTestCode

/-! Literal capping and test strings for the reflection-closed five-value family. -/

@[expose] public section

namespace Undec.FiveValues.Reflection

open SmallPresentationStatements (FP Word)
open SmallPresentationStatements.Word (gen inverse power subst eval map_eval)
open SmallPresentationStatements.Conversion (presentationHom)
open CoordinateLift (windowWord)
open FiniteCoordinate (point)
open TwoLetters (unsigned)

noncomputable section

variable {n m : ℕ} (P : FP n m)
  (hn : ∀ i, TwoLetters.displayed P i ≠ 1) (hi : Function.Injective (TwoLetters.displayed P))

local notation "d" => ThreeInvolutions.PresentationData P hn hi
local notation "t₀" => ThreeInvolutions.letters d
local notation "H" => DihedralCoordinate.Carrier t₀
local notation "t₁" => DihedralCoordinate.letters t₀
local notation "D₆" => ReflectionTriples.D
local notation "Γ" => AmbientGroup P hn hi
local notation "aL" => ambientLetters P hn hi

/-- A fixed tuple word whose identity coordinate is the inner stable element. -/
def stableWord : List (Fin 3) := Classical.choose (exists_stableWord P hn hi)

def stableCode : Word 2 := (stableWord P hn hi).flatMap FiveValues.hatCode

def cycleCode : Word 2 := power (gen 1) 3

private theorem hatCode_value (i : Fin 3) :
    eval aL (FiveValues.hatCode i) = SemidirectProduct.inl (ReflectionTriples.tuple t₁ i) := by
  simp only [FiveValues.hatCode, SmallPresentationStatements.Word.eval_conjugate,
    SmallPresentationStatements.Word.eval_gen, SmallPresentationStatements.Word.eval_inverse,
    SmallPresentationStatements.Word.eval_power, inv_inv]
  exact ReflectionTriples.letters_one_pow_conj t₁ i

private theorem tupleCode_value (v : List (Fin 3)) :
    eval aL (v.flatMap FiveValues.hatCode) =
      SemidirectProduct.inl ((v.map (ReflectionTriples.tuple t₁)).prod) := by
  change eval aL (v.map FiveValues.hatCode).flatten = _
  simp only [SmallPresentationStatements.Word.eval_flatten, List.map_map, Function.comp_def, hatCode_value]
  change (List.map ((SemidirectProduct.inl : (D₆ → H) →* Γ) ∘ ReflectionTriples.tuple t₁) v).prod = _
  rw [← List.map_map, map_list_prod]

theorem stableCode_value :
    eval aL (stableCode P hn hi) =
      SemidirectProduct.inl (((stableWord P hn hi).map (ReflectionTriples.tuple t₁)).prod) :=
  tupleCode_value P hn hi _

theorem stableWord_identity_coordinate :
    ((stableWord P hn hi).map (ReflectionTriples.tuple t₁)).prod 1 =
      DihedralCoordinate.stable t₀ := by
  change Pi.evalMonoidHom (fun _ : D₆ => H) 1
    (((stableWord P hn hi).map (ReflectionTriples.tuple t₁)).prod) = _
  rw [map_list_prod, List.map_map]
  exact Classical.choose_spec (exists_stableWord P hn hi)

section Coding

variable [Group.IsPerfect P.Group]

/-- Fixed words for the isolated lifts of the source generators. -/
def liftWord (j : Fin n) : List (Fin 3) := Classical.choose (exists_outerWord P hn hi j)

def liftCode (j : Fin n) : Word 2 := (liftWord P hn hi j).flatMap FiveValues.hatCode

theorem liftCode_value (j : Fin n) :
    eval aL (liftCode P hn hi j) =
      SemidirectProduct.inl (point (1 : D₆) (innerEmbedding P hn hi (TwoLetters.displayed P j))) := by
  rw [liftCode, tupleCode_value]
  exact congrArg (SemidirectProduct.inl : (D₆ → H) →* Γ)
    (Classical.choose_spec (exists_outerWord P hn hi j))

theorem liftSubst_value (w : Word n) :
    eval aL (subst (liftCode P hn hi) w) =
      SemidirectProduct.inl (point (1 : D₆) (innerEmbedding P hn hi (eval (TwoLetters.displayed P) w))) := by
  rw [SmallPresentationStatements.Word.eval_subst]
  simp only [liftCode_value, map_eval]

def windowCode (w : Word n) : Word 2 :=
  let v := subst (liftCode P hn hi) w
  let a := stableCode P hn hi
  v ++ a ++ v ++ power a 2 ++ v ++ inverse a ++ v ++ inverse (power a 2)

private theorem windowCode_value {G : Type*} [Group G] (f : Fin 2 → G) (w : Word n) :
    eval f (windowCode P hn hi w) =
      windowWord (eval f (stableCode P hn hi)) (eval f (subst (liftCode P hn hi) w)) := by
  simp [windowCode, windowWord, mul_assoc]

theorem windowCode_ambient (w : Word n) :
    eval aL (windowCode P hn hi w) =
      (ambientWindow P hn hi (eval (TwoLetters.displayed P) w)).val := by
  rw [windowCode_value, stableCode_value, liftSubst_value]
  exact windowWord_outer_point P hn hi _ (stableWord_identity_coordinate P hn hi) _

def testCode (w : Word n) : Word 2 := power (windowCode P hn hi w) 100 ++ cycleCode

/-- The active Fourier letters of the switch. -/
def testString (w : Word n) : List (Fin 3) := (testCode P hn hi w).map FiveValues.alphabetIndex

theorem testString_ne_nil (w : Word n) : testString P hn hi w ≠ [] := by
  simp [testString, testCode, cycleCode, power, gen]

theorem testString_computable : Computable (testString P hn hi) := by
  let a := stableCode P hn hi
  have hv := SmallPresentationStatements.Word.subst_primrec (liftCode P hn hi)
  have hstep (s : Word 2) : Primrec fun _ : Word n => s := Primrec.const _
  have hp : Primrec (windowCode P hn hi) :=
    Primrec.list_append.comp (Primrec.list_append.comp (Primrec.list_append.comp
      (Primrec.list_append.comp (Primrec.list_append.comp (Primrec.list_append.comp
        (Primrec.list_append.comp hv (hstep a)) hv) (hstep (power a 2)))
        hv) (hstep (inverse a))) hv) (hstep (inverse (power a 2)))
  have hc : Primrec (testCode P hn hi) :=
    Primrec.list_append.comp ((FiveValues.power_primrec 100).comp hp) (hstep cycleCode)
  exact ((Primrec.list_map Primrec.id ((Primrec.dom_finite FiveValues.alphabetIndex).comp
    Primrec.snd).to₂).comp hc).to_comp

private theorem length_power (w : Word 2) (k : ℕ) : (power w k).length = k * w.length := by
  induction k with
  | zero => simp [power]
  | succ k ih =>
    change ((List.replicate (k + 1) w).flatten).length = _
    rw [List.replicate_succ, List.flatten_cons, List.length_append,
      show ((List.replicate k w).flatten).length = k * w.length from ih]
    rw [Nat.succ_mul, Nat.add_comm]

private theorem length_subst_le (c : Fin n → Word 2) (k : ℕ)
    (hk : ∀ j, (c j).length ≤ k) (w : Word n) :
    (subst c w).length ≤ k * w.length := by
  induction w with
  | nil => simp [subst]
  | cons h w ih =>
    rcases h with ⟨i, b⟩
    have hb := hk i
    cases b <;>
      simp only [subst, List.flatMap_cons, Bool.false_eq_true, ite_false, ite_true, inverse,
        List.length_append, List.length_map, List.length_reverse, List.length_cons, Nat.mul_succ] at ih ⊢ <;>
      omega

/-- The literal switch word has an affine length bound uniform in the input word. -/
theorem testString_length_le :
    ∃ A B : ℕ, ∀ w : Word n, (testString P hn hi w).length ≤ A * w.length + B := by
  let k := Finset.univ.sup fun j => (liftCode P hn hi j).length
  let a := (stableCode P hn hi).length
  refine ⟨400 * k, 600 * a + 3, fun w => ?_⟩
  have hs := length_subst_le (liftCode P hn hi) k
    (fun j => Finset.le_sup (f := fun i => (liftCode P hn hi i).length) (Finset.mem_univ j)) w
  have hwindow : (windowCode P hn hi w).length =
      4 * (subst (liftCode P hn hi) w).length + 6 * a := by
    simp only [windowCode, inverse, List.length_append, List.length_map, List.length_reverse, length_power]
    change _ = _ + 6 * (stableCode P hn hi).length
    omega
  simp only [testString, testCode, List.length_map, List.length_append, length_power, hwindow,
    cycleCode, gen, List.length_cons, List.length_nil, Nat.mul_assoc]
  omega

/-- The finite capping presentation. The neutral cycle keeps each base row nonempty. -/
def presentation : FP 2 (m + 2) where
  relator := Fin.cases (power (gen 0) 2)
    (Fin.cases cycleCode (fun j => subst (liftCode P hn hi) (P.relator j) ++ cycleCode))

local notation "cL" => PresentedGroup.of (rels := FP.relSet (presentation P hn hi))

/-- Capping strings in the alphabet `u,s,s⁻¹`. -/
def cappingString (i : Fin (m + 2)) : List (Fin 3) :=
  ((presentation P hn hi).relator i).map FiveValues.alphabetIndex

theorem cappingString_computable : Computable (cappingString P hn hi) :=
  (Primrec.dom_finite (cappingString P hn hi)).to_comp

theorem cappingString_ne_nil (i : Fin (m + 2)) : cappingString P hn hi i ≠ [] := by
  refine Fin.cases ?_ (fun j => Fin.cases ?_ ?_ j) i
  · change [0, 0] ≠ ([] : List (Fin 3))
    simp
  · change [1, 1, 1] ≠ ([] : List (Fin 3))
    simp
  · intro j
    change List.map FiveValues.alphabetIndex
      (subst (liftCode P hn hi) (P.relator j) ++ cycleCode) ≠ []
    simp [cycleCode, power, gen]

def cappingEmbedding : P.Group →* (presentation P hn hi).Group :=
  presentationHom P (fun j => eval cL (liftCode P hn hi j)) (by
    intro j
    rw [← SmallPresentationStatements.Word.eval_subst]
    have hc := (presentation P hn hi).eval_relator (1 : Fin (m + 2))
    have hj := (presentation P hn hi).eval_relator j.succ.succ
    change eval cL cycleCode = 1 at hc
    change eval cL (subst (liftCode P hn hi) (P.relator j) ++ cycleCode) = 1 at hj
    rwa [SmallPresentationStatements.Word.eval_append, hc, mul_one] at hj)

theorem eval_testCode_capping (w : Word n) (hw : P.wordProblem w) :
    eval cL (testCode P hn hi w) = 1 := by
  have hc := (presentation P hn hi).eval_relator (1 : Fin (m + 2))
  change eval cL cycleCode = 1 at hc
  have hw' : eval (TwoLetters.displayed P) w = 1 := by
    rwa [TwoLetters.displayed, P.eval_of]
  have he : eval cL (subst (liftCode P hn hi) w) =
      cappingEmbedding P hn hi (eval (TwoLetters.displayed P) w) := by
    rw [SmallPresentationStatements.Word.eval_subst, map_eval]
    simp [cappingEmbedding, TwoLetters.displayed]
  simp only [testCode, SmallPresentationStatements.Word.eval_append, SmallPresentationStatements.Word.eval_power,
    hc, mul_one, windowCode_value, he, hw', map_one, CoordinateLift.windowWord_one, one_pow]

end Coding

/-- Keep the positive-orientation subgroup of the outer ambient group. -/
def DegreeGroup : Subgroup Γ := (ReflectionTriples.signHom H).ker

def degreeLetters (i : Fin 2) : DegreeGroup P hn hi :=
  ⟨aL i, ReflectionTriples.signHom_letters t₁ i⟩

def degreeAlphabet : Fin 3 → DegreeGroup P hn hi :=
  ![degreeLetters P hn hi 0, degreeLetters P hn hi 1, (degreeLetters P hn hi 1)⁻¹]

theorem degreeAlphabet_zero_square : degreeAlphabet P hn hi 0 ^ 2 = 1 :=
  Subtype.ext (ReflectionTriples.letters_zero_square t₁
    (DihedralCoordinate.letters_square t₀ (ThreeInvolutions.letters_square d)))

theorem degreeAlphabet_one_cube : degreeAlphabet P hn hi 1 ^ 3 = 1 :=
  Subtype.ext (ReflectionTriples.letters_one_cube t₁)

@[simp] theorem degreeAlphabet_two : degreeAlphabet P hn hi 2 = (degreeAlphabet P hn hi 1)⁻¹ := rfl

/-- The degree of an unsigned Fourier word. -/
def read (word : List (Fin 3)) : DegreeGroup P hn hi := eval (degreeAlphabet P hn hi) (unsigned word)

theorem read_signed (w : Word 2) :
    read P hn hi (w.map FiveValues.alphabetIndex) = eval (degreeLetters P hn hi) w := by
  have h : ![degreeLetters P hn hi 0, degreeLetters P hn hi 1] = degreeLetters P hn hi := by
    funext i
    fin_cases i <;> rfl
  have hu : degreeLetters P hn hi 0 ^ 2 = 1 := degreeAlphabet_zero_square P hn hi
  change eval ![degreeLetters P hn hi 0, degreeLetters P hn hi 1, (degreeLetters P hn hi 1)⁻¹]
    (unsigned (w.map FiveValues.alphabetIndex)) = _
  rw [FiveValues.eval_alphabet _ _ hu, h]

theorem read_signed_val (w : Word 2) :
    (read P hn hi (w.map FiveValues.alphabetIndex)).val = eval aL w := by
  rw [read_signed]
  change (DegreeGroup P hn hi).subtype (eval (degreeLetters P hn hi) w) = _
  rw [map_eval]
  rfl

private theorem mirror_degree (i : Fin 3) :
    ReflectionTriples.mirror H (degreeAlphabet P hn hi i).val = (degreeAlphabet P hn hi i).val⁻¹ := by
  fin_cases i
  · have h := ReflectionTriples.letters_zero_square t₁
      (DihedralCoordinate.letters_square t₀ (ThreeInvolutions.letters_square d))
    change ReflectionTriples.mirror H (ReflectionTriples.letters t₁ 0) =
      (ReflectionTriples.letters t₁ 0)⁻¹
    rw [ReflectionTriples.mirror_zero]
    exact (inv_eq_of_mul_eq_one_right (by simpa [pow_two] using h)).symm
  · exact ReflectionTriples.mirror_one t₁
  · change ReflectionTriples.mirror H ((ReflectionTriples.letters t₁ 1)⁻¹) = _
    rw [map_inv, ReflectionTriples.mirror_one]
    rfl

/-- Reversing a literal word applies the ambient mirror and then takes the inverse. -/
theorem read_reverse (w : List (Fin 3)) :
    (read P hn hi w.reverse).val = (ReflectionTriples.mirror H (read P hn hi w).val)⁻¹ := by
  induction w with
  | nil => simp [read, unsigned]
  | cons i w ih =>
    change (DegreeGroup P hn hi).subtype (read P hn hi (i :: w).reverse) =
      (ReflectionTriples.mirror H ((DegreeGroup P hn hi).subtype (read P hn hi (i :: w))))⁻¹
    have happ (v u : List (Fin 3)) :
        read P hn hi (v ++ u) = read P hn hi v * read P hn hi u := by
      simp [read, unsigned]
    have hletter : read P hn hi [i] = degreeAlphabet P hn hi i := by simp [read, unsigned]
    have hcons : read P hn hi (i :: w) = degreeAlphabet P hn hi i * read P hn hi w :=
      (happ [i] w).trans (by rw [hletter])
    simp only [List.reverse_cons, happ, hcons, hletter, map_mul, mul_inv_rev]
    change (read P hn hi w.reverse).val * (degreeAlphabet P hn hi i).val =
      (ReflectionTriples.mirror H (read P hn hi w).val)⁻¹ *
        (ReflectionTriples.mirror H (degreeAlphabet P hn hi i).val)⁻¹
    rw [ih, mirror_degree P hn hi i, inv_inv]

/-- The normal finite-index subgroup carrying the homogeneous count. -/
def degreeSubgroup : Subgroup (DegreeGroup P hn hi) :=
  (ambientSubgroup P hn hi).comap (DegreeGroup P hn hi).subtype

instance : (degreeSubgroup P hn hi).Normal := by unfold degreeSubgroup; infer_instance

instance : (degreeSubgroup P hn hi).FiniteIndex := by unfold degreeSubgroup; infer_instance

def degreeToAmbient : degreeSubgroup P hn hi →* ambientSubgroup P hn hi :=
  ((DegreeGroup P hn hi).subtype.comp (degreeSubgroup P hn hi).subtype).codRestrict
    _ (fun x => x.property)

@[simp] theorem degreeToAmbient_val (x : degreeSubgroup P hn hi) :
    (degreeToAmbient P hn hi x).val = x.val.val := rfl

def degreeQuasimorphism : Quasimorphism (degreeSubgroup P hn hi) :=
  (ambientCount P hn hi).pullback (degreeToAmbient P hn hi)

@[simp] theorem degreeQuasimorphism_defectBound : (degreeQuasimorphism P hn hi).defectBound = 192 :=
  ambientCount_defectBound P hn hi

theorem degreeQuasimorphism_homogeneous : Quasimorphism.Homogeneous (degreeQuasimorphism P hn hi) :=
  (ambientCount_homogeneous P hn hi).pullback _

def degreeConjugate (g : DegreeGroup P hn hi) (x : degreeSubgroup P hn hi) :
    degreeSubgroup P hn hi := ⟨g * x.val * g⁻¹, Subgroup.Normal.conj_mem inferInstance _ x.property g⟩

theorem degreeQuasimorphism_invariant (g : DegreeGroup P hn hi) (x : degreeSubgroup P hn hi) :
    degreeQuasimorphism P hn hi (degreeConjugate P hn hi g x) = degreeQuasimorphism P hn hi x :=
  ambientCount_positive_conj P hn hi g.val (degreeToAmbient P hn hi x) g.property

section Readings

variable [Group.IsPerfect P.Group]

theorem cappingString_value (i : Fin (m + 2)) : read P hn hi (cappingString P hn hi i) = 1 := by
  apply Subtype.ext
  rw [cappingString, read_signed_val]
  refine Fin.cases ?_ (fun j => Fin.cases ?_ ?_ j) i
  · change eval aL (power (gen 0) 2) = 1
    simp only [SmallPresentationStatements.Word.eval_power, SmallPresentationStatements.Word.eval_gen]
    exact ReflectionTriples.letters_zero_square t₁
      (DihedralCoordinate.letters_square t₀ (ThreeInvolutions.letters_square d))
  · change eval aL (power (gen 1) 3) = 1
    rw [SmallPresentationStatements.Word.eval_power, SmallPresentationStatements.Word.eval_gen]
    exact ReflectionTriples.letters_one_cube t₁
  · intro j
    change eval aL (subst (liftCode P hn hi) (P.relator j) ++ cycleCode) = 1
    rw [SmallPresentationStatements.Word.eval_append, liftSubst_value, cycleCode,
      SmallPresentationStatements.Word.eval_power, SmallPresentationStatements.Word.eval_gen]
    have h : eval (TwoLetters.displayed P) (P.relator j) = 1 := P.eval_relator j
    have hcycle : aL 1 ^ 3 = 1 := ReflectionTriples.letters_one_cube t₁
    rw [h, map_one, map_one, map_one, hcycle, one_mul]

theorem cappingString_reverse_value (i : Fin (m + 2)) :
    read P hn hi (cappingString P hn hi i).reverse = 1 := by
  apply Subtype.ext
  rw [read_reverse, cappingString_value]
  simp

def testRead (w : Word n) : DegreeGroup P hn hi := read P hn hi (testString P hn hi w)

def reflectedRead (w : Word n) : DegreeGroup P hn hi := read P hn hi (testString P hn hi w).reverse

def ambientTestElement (w : Word n) : ambientSubgroup P hn hi :=
  ambientWindow P hn hi (eval (TwoLetters.displayed P) w) ^ 100

omit [Group.IsPerfect P.Group] in
/-- Reverse the reading, as the reflection followed by inversion. -/
def ambientReverse (x : ambientSubgroup P hn hi) : ambientSubgroup P hn hi :=
  (RegularCoordinate.conjugate (innerSubgroup P hn hi) (SemidirectProduct.inr ReflectionTriples.reflection)
    x)⁻¹

omit [Group.IsPerfect P.Group] in
theorem ambientReverse_val (x : ambientSubgroup P hn hi) :
    (ambientReverse P hn hi x).val = (ReflectionTriples.mirror H x.val)⁻¹ := by
  let y : ambientSubgroup P hn hi := RegularCoordinate.conjugate (innerSubgroup P hn hi)
    (SemidirectProduct.inr ReflectionTriples.reflection) x
  exact (map_inv (ambientSubgroup P hn hi).subtype y).trans
    (congrArg (fun g : Γ => g⁻¹) (show y.val = ReflectionTriples.mirror H x.val from rfl))

def ambientReflectedElement (w : Word n) : ambientSubgroup P hn hi :=
  ambientReverse P hn hi (ambientTestElement P hn hi w)

theorem ambientReflectedElement_val (w : Word n) :
    (ambientReflectedElement P hn hi w).val =
      (ReflectionTriples.mirror H (ambientTestElement P hn hi w).val)⁻¹ :=
  ambientReverse_val P hn hi (ambientTestElement P hn hi w)

theorem testRead_val (w : Word n) :
    (testRead P hn hi w).val = (ambientTestElement P hn hi w).val := by
  rw [testRead, testString, read_signed_val, testCode, SmallPresentationStatements.Word.eval_append,
    SmallPresentationStatements.Word.eval_power, windowCode_ambient, cycleCode,
    SmallPresentationStatements.Word.eval_power, SmallPresentationStatements.Word.eval_gen]
  have hcycle : aL 1 ^ 3 = 1 := ReflectionTriples.letters_one_cube t₁
  rw [hcycle, mul_one]
  exact (map_pow (ambientSubgroup P hn hi).subtype
    (ambientWindow P hn hi (eval (TwoLetters.displayed P) w)) 100).symm

theorem reflectedRead_val (w : Word n) :
    (reflectedRead P hn hi w).val = (ambientReflectedElement P hn hi w).val := by
  rw [reflectedRead, read_reverse, ambientReflectedElement_val]
  exact congrArg (fun g : Γ => (ReflectionTriples.mirror H g)⁻¹) (testRead_val P hn hi w)

theorem testRead_in_degreeSubgroup (w : Word n) : testRead P hn hi w ∈ degreeSubgroup P hn hi := by
  apply Subgroup.mem_comap.mpr
  exact Eq.mpr (congrArg (fun g : Γ => g ∈ ambientSubgroup P hn hi) (testRead_val P hn hi w))
    (ambientTestElement P hn hi w).property

theorem reflectedRead_in_degreeSubgroup (w : Word n) :
    reflectedRead P hn hi w ∈ degreeSubgroup P hn hi := by
  apply Subgroup.mem_comap.mpr
  exact Eq.mpr (congrArg (fun g : Γ => g ∈ ambientSubgroup P hn hi) (reflectedRead_val P hn hi w))
    (ambientReflectedElement P hn hi w).property

def testElement (w : Word n) : degreeSubgroup P hn hi :=
  ⟨testRead P hn hi w, by exact testRead_in_degreeSubgroup P hn hi w⟩

def reflectedElement (w : Word n) : degreeSubgroup P hn hi :=
  ⟨reflectedRead P hn hi w, by exact reflectedRead_in_degreeSubgroup P hn hi w⟩

@[simp] theorem reflectedElement_val (w : Word n) :
    (reflectedElement P hn hi w).val = reflectedRead P hn hi w := rfl

omit [Group.IsPerfect P.Group] in
theorem ambientReverse_count (x : ambientSubgroup P hn hi) :
    ambientCount P hn hi (ambientReverse P hn hi x) = ambientCount P hn hi x := by
  let y := RegularCoordinate.conjugate (innerSubgroup P hn hi)
    (SemidirectProduct.inr ReflectionTriples.reflection) x
  have hneg := (ambientCount_homogeneous P hn hi).antisymmetric y
  have hm := ambientCount_mirror P hn hi x
  exact hneg.trans ((congrArg Neg.neg hm).trans (neg_neg _))

private theorem ambientCount_window_pow (x : P.Group) (hx : x ≠ 1) (k : ℕ) :
    ambientCount P hn hi (ambientWindow P hn hi x ^ k) = (k : ℝ) * 2 :=
  ((ambientCount_homogeneous P hn hi).map_pow (ambientWindow P hn hi x) k).trans
    (congrArg (fun a : ℝ => (k : ℝ) * a) (ambientCount_window P hn hi x hx))

private theorem ambientTestElement_count (w : Word n) (hw : ¬ P.wordProblem w) :
    ambientCount P hn hi (ambientTestElement P hn hi w) = 200 := by
  have hb : eval (TwoLetters.displayed P) w ≠ 1 := by
    rwa [TwoLetters.displayed, P.eval_of]
  rw [ambientTestElement, ambientCount_window_pow P hn hi _ hb 100]
  norm_num

/-- The count has value two hundred on both orientations of a nontrivial test. -/
theorem testString_count (w : Word n) (hw : ¬ P.wordProblem w) :
    degreeQuasimorphism P hn hi (testElement P hn hi w) = 200 ∧
      degreeQuasimorphism P hn hi (reflectedElement P hn hi w) = 200 := by
  have he : degreeToAmbient P hn hi (testElement P hn hi w) = ambientTestElement P hn hi w :=
    Subtype.ext (testRead_val P hn hi w)
  have hr : degreeToAmbient P hn hi (reflectedElement P hn hi w) =
      ambientReflectedElement P hn hi w := by
    apply Subtype.ext
    rw [degreeToAmbient_val, reflectedElement_val]
    exact reflectedRead_val P hn hi w
  simp only [degreeQuasimorphism, Quasimorphism.pullback_apply, he, hr, ambientReflectedElement,
    ambientReverse_count, ambientTestElement_count P hn hi w hw, and_self]

end Readings

end

end Undec.FiveValues.Reflection
