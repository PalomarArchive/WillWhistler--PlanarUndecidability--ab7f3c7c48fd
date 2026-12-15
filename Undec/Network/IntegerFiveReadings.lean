module

public import Undec.Network.IntegerFiveFamilyData
public import Undec.Group.HNN.FiveValueMirrorFacts
public import Undec.Network.FiniteIndexSwitch
public import Undec.Network.ClosingUpCaps
public import Undec.Network.TilePrograms

/-! The reflection-invariant count and the capping relations of the integer-entry family. -/

@[expose] public section

namespace Undec.IntegerFiveValues

open SmallPresentationStatements (FP Word)
open Undec.FiveValues
open Undec.Network.Caps
open TileAlgorithm (firstLabel)

variable {n m : ℕ} (P : FP n m) [Group.IsPerfect P.Group]
  (hn : ∀ i, TwoLetters.displayed P i ≠ 1) (hi : Function.Injective (TwoLetters.displayed P))

local notation "A" => Reflection.alphabet P hn hi
local notation "G" => Reflection.DegreeGroup P hn hi
local notation "H" => Reflection.degreeSubgroup P hn hi

noncomputable section

omit [Group.IsPerfect P.Group] in
private theorem read_append (u v : List (Fin 3)) : (A).read (u ++ v) = (A).read u * (A).read v := by
  simp [FiveValues.Alphabet.read]

private theorem literal_cubic : Reflection.cappingString P hn hi (1 : Fin (m + 2)) = cubicWord := rfl

private theorem literal_relator (j : Fin m) : Reflection.cappingString P hn hi j.succ.succ =
    liftedRelator P hn hi j ++ cubicWord := by
  simp only [Reflection.cappingString, Reflection.presentation, Fin.cases_succ, List.map_append, liftedRelator]
  rfl

theorem cubic_read : (A).read cubicWord = 1 := by
  rw [← literal_cubic P hn hi, Reflection.alphabet_read, Reflection.cappingString_value]

private theorem paddedRelator_read (j : Fin m) : (A).read (paddedRelator P hn hi j) = 1 := by
  have neutral : (A).read (liftedRelator P hn hi j ++ cubicWord) = 1 := by
    rw [← literal_relator P hn hi j, Reflection.alphabet_read, Reflection.cappingString_value]
  dsimp only [paddedRelator]
  split_ifs
  · simpa only [read_append, cubic_read, mul_one] using neutral
  · exact neutral

private theorem relator_read {word : List (Fin 3)} (mem : word ∈ relatorWords P hn hi) : (A).read word = 1 := by
  rcases List.mem_cons.mp mem with rfl | mem
  · exact cubic_read P hn hi
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp mem
    exact paddedRelator_read P hn hi j

theorem background_read {word : List (Fin 3)} (mem : word ∈ backgroundWords P hn hi) : (A).read word = 1 := by
  rcases List.mem_append.mp mem with mem | mem
  · exact relator_read P hn hi mem
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp mem
    rw [(A).read_inverseString, relator_read P hn hi hr, inv_one]

omit [Group.IsPerfect P.Group] in
private theorem read_dual (word : List (Fin 3)) : (A).read (word.map dualIndex) = ((A).read word.reverse)⁻¹ := by
  simpa only [inverseString, List.reverse_reverse] using (A).read_inverseString word.reverse

private theorem background_dual_read {word : List (Fin 3)} (mem : word ∈ backgroundWords P hn hi) :
    (A).read (word.map dualIndex) = 1 := by
  have neutral := background_read P hn hi mem
  apply Subtype.ext
  rw [read_dual, Subgroup.coe_inv, Reflection.alphabet_read, Reflection.read_reverse, inv_inv,
    ← Reflection.alphabet_read, neutral, Subgroup.coe_one, map_one]

private theorem interpret_alphabet (w : Word 2) :
    interpretWord Fin.castSucc dualIndex w = w.map alphabetIndex := by
  apply List.map_congr_left
  rintro ⟨i, b⟩ _
  fin_cases i <;> cases b <;> decide

/-- The odd-padding relations give the same capping certificate for the test word. -/
theorem testString_wordValue (w : Word n) (trivial : P.wordProblem w) :
    wordValue dualIndex (Network.ClosingUp.relators (relatorWords P hn hi))
      (Reflection.testString P hn hi w) = 1 := by
  let rels := Network.ClosingUp.relators (relatorWords P hn hi)
  have cubic : wordValue dualIndex rels cubicWord = 1 :=
    wordValue_eq_one_of_rel _ _ List.mem_cons_self
  have holds (i : Fin (m + 2)) :
      wordValue dualIndex rels (interpretWord Fin.castSucc dualIndex
        ((Reflection.presentation P hn hi).relator i)) = 1 := by
    rw [interpret_alphabet]
    change wordValue dualIndex rels (Reflection.cappingString P hn hi i) = 1
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
    · exact wordValue_duality dualIndex rels (0 : Fin 3)
    · exact cubic
    · rw [literal_relator]
      have mem : paddedRelator P hn hi k ∈ rels := List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨k, rfl⟩)
      have padded := wordValue_eq_one_of_rel dualIndex rels mem
      dsimp only [paddedRelator] at padded
      by_cases odd : OddWord (liftedRelator P hn hi k)
      · rw [ite_eq_left odd] at padded
        rw [wordValue_append, padded, cubic, mul_one]
      · rwa [ite_eq_right odd] at padded
  have check := wordValue_of_presentation (Reflection.presentation P hn hi) Fin.castSucc dualIndex
    rels holds (Reflection.testCode P hn hi w) (Reflection.eval_testCode_capping P hn hi w trivial)
  simpa only [interpret_alphabet, Reflection.testString] using check

/-- The sum with every outer coordinate carrying weight one is invariant
under reflection as well as under conjugation by the degree group. -/
def evenAmbientCount : Quasimorphism (Reflection.ambientSubgroup P hn hi) :=
  RegularCoordinate.weightedSum (Reflection.innerSubgroup P hn hi) (Reflection.innerCount P hn hi)
    (fun _ : ReflectionTriples.D => 1) (by simp)

def evenCount : Quasimorphism H := (evenAmbientCount P hn hi).pullback (Reflection.degreeToAmbient P hn hi)

omit [Group.IsPerfect P.Group] in
theorem evenCount_defectBound : (evenCount P hn hi).defectBound = 192 := by
  norm_num [evenCount, Quasimorphism.pullback, evenAmbientCount, Reflection.innerCount_defectBound,
    ReflectionTriples.D, Fintype.card_perm]

omit [Group.IsPerfect P.Group] in
private theorem evenAmbient_homogeneous : Quasimorphism.Homogeneous (evenAmbientCount P hn hi) :=
  RegularCoordinate.weightedSum_homogeneous _ _ (Reflection.innerCount_homogeneous P hn hi) _ _

omit [Group.IsPerfect P.Group] in
theorem evenCount_homogeneous : Quasimorphism.Homogeneous (evenCount P hn hi) :=
  (evenAmbient_homogeneous P hn hi).pullback _

omit [Group.IsPerfect P.Group] in
private theorem evenAmbient_conjugate (g : Reflection.AmbientGroup P hn hi)
    (x : Reflection.ambientSubgroup P hn hi) : evenAmbientCount P hn hi
      (RegularCoordinate.conjugate (Reflection.innerSubgroup P hn hi) g x) = evenAmbientCount P hn hi x := by
  simpa only [evenAmbientCount, one_mul] using RegularCoordinate.weightedSum_conjugate
    (Reflection.innerSubgroup P hn hi) (Reflection.innerCount P hn hi)
    (Reflection.innerCount_invariant P hn hi) (fun _ : ReflectionTriples.D => 1) (by simp) g x 1 (by simp)

omit [Group.IsPerfect P.Group] in
theorem evenCount_invariant (g : G) (x : H) :
    evenCount P hn hi (Reflection.degreeConjugate P hn hi g x) = evenCount P hn hi x :=
  evenAmbient_conjugate P hn hi g.val (Reflection.degreeToAmbient P hn hi x)

omit [Group.IsPerfect P.Group] in
theorem evenCount_mirror (x : H) : evenCount P hn hi (Reflection.subgroupMirror P hn hi x) = evenCount P hn hi x := by
  rw [evenCount, Quasimorphism.pullback_apply, Reflection.degreeToAmbient_subgroupMirror]
  exact evenAmbient_conjugate P hn hi _ _

private theorem evenAmbient_window (x : P.Group) (nontrivial : x ≠ 1) :
    evenAmbientCount P hn hi (Reflection.ambientWindow P hn hi x) = 2 := by
  have value := RegularCoordinate.weightedSum_point (Reflection.innerSubgroup P hn hi)
    (Reflection.innerCount P hn hi) (Reflection.innerCount_homogeneous P hn hi)
    (fun _ : ReflectionTriples.D => 1) (by simp)
    (Reflection.ambientWindow P hn hi x) 1 (Reflection.innerWindowElement P hn hi x) rfl
  simpa only [evenAmbientCount, one_mul, Reflection.innerCount_window P hn hi x nontrivial] using value

private theorem evenAmbient_test (w : Word n) (nontrivial : ¬ P.wordProblem w) :
    evenAmbientCount P hn hi (Reflection.ambientTestElement P hn hi w) = 200 := by
  have hv : SmallPresentationStatements.Word.eval (TwoLetters.displayed P) w ≠ 1 := by
    rwa [TwoLetters.displayed, P.eval_of]
  rw [Reflection.ambientTestElement, (evenAmbient_homogeneous P hn hi).map_pow,
    evenAmbient_window P hn hi _ hv]
  norm_num

theorem evenCount_test (w : Word n) (nontrivial : ¬ P.wordProblem w) :
    evenCount P hn hi (Reflection.testElement P hn hi w) = 200 := by
  have eq : Reflection.degreeToAmbient P hn hi (Reflection.testElement P hn hi w) =
      Reflection.ambientTestElement P hn hi w := Subtype.ext (Reflection.testRead_val P hn hi w)
  simpa only [evenCount, Quasimorphism.pullback_apply, eq] using evenAmbient_test P hn hi w nontrivial

omit [Group.IsPerfect P.Group] in
private theorem evenAmbient_inverseReverse (x : Reflection.ambientSubgroup P hn hi) :
    evenAmbientCount P hn hi (Reflection.ambientReverse P hn hi x)⁻¹ = evenAmbientCount P hn hi x := by
  let g : Reflection.AmbientGroup P hn hi := SemidirectProduct.inr ReflectionTriples.reflection
  let y : Reflection.ambientSubgroup P hn hi := RegularCoordinate.conjugate (Reflection.innerSubgroup P hn hi) g x
  change evenAmbientCount P hn hi y⁻¹⁻¹ = evenAmbientCount P hn hi x
  exact (congrArg (evenAmbientCount P hn hi).toFun (inv_inv y)).trans (evenAmbient_conjugate P hn hi g x)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
theorem evenCount_dual_test (w : Word n) (nontrivial : ¬ P.wordProblem w) :
    ∃ mem : (A).read ((Reflection.testString P hn hi w).map dualIndex) ∈ H,
      evenCount P hn hi ⟨(A).read ((Reflection.testString P hn hi w).map dualIndex), mem⟩ = 200 := by
  have reading : (A).read ((Reflection.testString P hn hi w).map dualIndex) =
      (Reflection.reflectedRead P hn hi w)⁻¹ := by
    rw [read_dual, Reflection.alphabet_read, Reflection.reflectedRead]
  have mem : (A).read ((Reflection.testString P hn hi w).map dualIndex) ∈ H := by
    rw [reading]
    exact (H).inv_mem (Reflection.reflectedRead_in_degreeSubgroup P hn hi w)
  refine ⟨mem, ?_⟩
  have shifted : Reflection.degreeToAmbient P hn hi ⟨(A).read ((Reflection.testString P hn hi w).map dualIndex), mem⟩ =
      (Reflection.ambientReflectedElement P hn hi w)⁻¹ := by
    apply Subtype.ext
    rw [Reflection.degreeToAmbient_val]
    exact (congrArg Subtype.val reading).trans (congrArg Inv.inv (Reflection.reflectedRead_val P hn hi w))
  simp only [evenCount, Quasimorphism.pullback_apply, shifted, Reflection.ambientReflectedElement,
    evenAmbient_inverseReverse P hn hi, evenAmbient_test P hn hi w nontrivial]

variable (ω : Qbar) (primitive : IsPrimitiveRoot ω 3)

local notation "L" => Alphabet.lettering (Reflection.alphabet P hn hi) ω primitive

omit [Group.IsPerfect P.Group] in
private theorem dual_reading (word : List (Fin 3)) :
    (L).constraintReading (fun i : Fin word.length => activeLetter (dualIndex (word.get i))) =
      (A).read (word.map dualIndex) := by
  simp only [Lettering.constraintReading, Alphabet.lettering_active_degree]
  change (List.ofFn ((A).degree ∘ dualIndex ∘ word.get)).prod = _
  rw [← List.map_ofFn, ← List.map_ofFn, List.ofFn_get]
  rfl

omit [Group.IsPerfect P.Group] in
private theorem realTile_reading (word : List (Fin 3)) (a : Fin word.length → Fin 5)
    (nonzero : (L).coefficient (realTile word) a ≠ 0) :
    (L).constraintReading a = (A).read word ∨
      (L).constraintReading a = (A).read (word.map dualIndex) := by
  classical
  by_cases fromWord : (fun i : Fin word.length => activeLetter (word.get i)) = a
  · rw [← fromWord, (A).reading_activeString]
    exact Or.inl rfl
  by_cases fromDual : (fun i : Fin word.length => activeLetter (dualIndex (word.get i))) = a
  · rw [← fromDual, dual_reading P hn hi ω primitive]
    exact Or.inr rfl
  exact (nonzero (by rw [realTile_coefficient (A) ω primitive, ite_eq_right fromWord,
    ite_eq_right fromDual, sub_self, zero_div])).elim

set_option maxHeartbeats 1000000 in
/-- Both configurations of the real switch have count at least 200 for a nontrivial word. -/
theorem family_switchReadings (w : Word n) (nontrivial : ¬ P.wordProblem w) :
    (family P hn hi w).SubgroupSwitchReadings (L) firstLabel (H) (evenCount P hn hi) 200 := by
  constructor
  · rw [family_left]
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.val_zero, firstLabel, decide_true, ite_true, List.get_cons_zero]
      intro a support
      let accept (g : G) := ∃ mem : g ∈ H, 200 ≤ evenCount P hn hi ⟨g, mem⟩
      change accept ((L).constraintReading a)
      rcases realTile_reading P hn hi ω primitive _ a support with reading | reading
      · apply (congrArg accept (reading.trans (Reflection.alphabet_read P hn hi _))).mpr
        exact ⟨Reflection.testRead_in_degreeSubgroup P hn hi w, (evenCount_test P hn hi w nontrivial).ge⟩
      · apply (congrArg accept reading).mpr
        obtain ⟨mem, value⟩ := evenCount_dual_test P hn hi w nontrivial
        exact ⟨mem, value.ge⟩
    · rw [ite_eq_right (show ¬ firstLabel j.succ.val by simp [firstLabel])]
      change (L).ConstraintReadsTrivially (((backgroundWords P hn hi).map realTile).get j)
      obtain ⟨word, mem, eq⟩ := List.mem_map.mp (List.get_mem _ j)
      rw [← eq]
      intro a support
      rcases realTile_reading P hn hi ω primitive _ a support with reading | reading
      · exact reading.trans (background_read P hn hi mem)
      · exact reading.trans (background_dual_read P hn hi mem)
  · intro S mem
    exact (List.not_mem_nil mem).elim
  · intro _ k positive
    exact (A).lettering_grades ω primitive k positive

include ω primitive in
/-- For a nontrivial word there is no closed plane witness with the designated switch. -/
theorem family_vanishes (w : Word n) (nontrivial : ¬ P.wordProblem w) :
    (family P hn hi w).Vanishes 0 := by
  have inert := (family_switchReadings P hn hi ω primitive w nontrivial).inert
    (evenCount_invariant P hn hi) (evenCount_homogeneous P hn hi)
    (by rw [evenCount_defectBound]; norm_num)
  exact inert.vanishes 0 (by decide)

end

end Undec.IntegerFiveValues
