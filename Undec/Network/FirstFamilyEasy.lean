module

public import Undec.Network.FirstFamilyPalette
public import Undec.Network.FiniteStructuralProgram
public import Undec.Network.FiniteType
public import Undec.Network.PresentationAlgorithms

/-! Readings, vanishing, and the finite-type algorithm for the first family. -/

@[expose] public section

namespace Undec.FirstFamily

open SmallPresentationStatements (FP)
open BooleanTensors TileAlgorithm
open scoped BigOperators

variable {n m : ℕ} (P : FP n m)

/-- The signed degrees on the standard basis of the first family's alphabet. -/
noncomputable def lettering : Lettering (alphabetSize n) (FreeExtension P.Group) :=
  Lettering.standard (alphabetSize n) (degree P)

theorem signature_reading (w : Word n) (a : Fin ((testString w).length + 4) → Fin (alphabetSize n))
    (support : (lettering P).coefficient (signature Qbar w) a ≠ 0) :
    (lettering P).constraintReading a = ((testString w).map (degree P)).prod := by
  let tail : Fin 4 → Fin (alphabetSize n) := a ∘ Fin.natAdd (testString w).length
  have nonzero : (if List.ofFn (a ∘ Fin.castAdd 4) = testString w then
      (payload Qbar dual).table tail else 0) ≠ 0 := by
    intro zero
    exact support ((Lettering.standard_coefficient (degree P) (signature Qbar w) a).trans zero)
  have head : List.ofFn (a ∘ Fin.castAdd 4) = testString w := by
    by_contra hn
    exact nonzero (ite_eq_right hn)
  have payload_support : (lettering P).coefficient (payload Qbar dual) tail ≠ 0 := by
    intro zero
    exact nonzero ((ite_eq_left head).trans
      ((Lettering.standard_coefficient (degree P) (payload Qbar dual) tail).symm.trans zero))
  have neutral : (lettering P).constraintReading tail = 1 :=
    payload_readsTrivially (degree P) dual (degree_dual P) tail payload_support
  calc
    _ = ((List.ofFn (a ∘ Fin.castAdd 4)).map (degree P)).prod * (lettering P).constraintReading tail := by
      unfold Lettering.constraintReading
      rw [List.ofFn_add, List.prod_append, List.map_ofFn]
      rfl
    _ = _ := by rw [head, neutral, mul_one]

/-- All background readings are trivial, and all switch readings have count three. -/
theorem readings (w : Word n) (nontrivial : ¬P.wordProblem w) :
    (palette P Qbar w).SwitchReadings (lettering P) 0 (homogeneousSyllableCount P.Group) 3 := by
  let tiles := (backgroundWords P).map fun v => tensor Qbar (wordGate v)
  constructor
  · intro j hj
    change Fin (signature Qbar w :: tiles).length at j
    change (lettering P).ConstraintReadsAtLeast _ _ ((signature Qbar w :: tiles).get j)
    have zero : j = 0 := Fin.ext hj
    subst j
    change (lettering P).ConstraintReadsAtLeast _ _ (signature Qbar w)
    intro a ha
    exact ((congrArg (homogeneousSyllableCount P.Group) (signature_reading P w a ha)).trans
      (testString_count P w nontrivial)).ge
  · change ∀ j : Fin (signature Qbar w :: tiles).length, j.val ≠ 0 →
      (lettering P).ConstraintReadsTrivially ((signature Qbar w :: tiles).get j)
    intro j
    refine Fin.cases (fun h => (h rfl).elim) (fun i _ => ?_) j
    rw [List.get_cons_succ']
    obtain ⟨word, hword, same⟩ := List.mem_map.mp (List.get_mem tiles i)
    rw [← same]
    intro a supported
    exact (Lettering.standard_wordTile_reading (degree P) word a supported).trans
      (backgroundWords_reading P hword)
  · intro S hS
    change S ∈ [pairing Qbar dual] at hS
    obtain rfl := List.mem_singleton.mp hS
    exact pairing_readsTrivially (degree P) dual (degree_dual P)
  · intro h
    cases h

theorem inert (w : Word n) (nontrivial : ¬P.wordProblem w) : (palette P Qbar w).Inert firstLabel := by
  let f := homogeneousSyllableCount P.Group
  let hread := readings P w nontrivial
  have homogeneous := homogeneousSyllableCount_homogeneous P.Group
  have strict : f.defectBound < 3 := by rw [homogeneousSyllableCount_defectBound]; norm_num
  let bound := ∑ i : Fin (alphabetSize n), |f ((lettering P).deg i)|
  have nonneg : 0 ≤ bound := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have degree_le (i : Fin (alphabetSize n)) : |f ((lettering P).deg i)| ≤ bound :=
    Finset.single_le_sum (fun j _ => abs_nonneg (f ((lettering P).deg j))) (Finset.mem_univ i)
  constructor
  · intro i hi
    obtain rfl : i = 0 := of_decide_eq_true hi
    exact hread.vanishes homogeneous strict
  · refine ⟨(bound + f.defectBound) / (3 - f.defectBound),
      div_nonneg (add_nonneg nonneg f.defectBound_nonneg) (sub_nonneg.mpr strict.le), ?_⟩
    intro c wellFormed plane a supported
    simpa only [firstLabel, Code.switchCount, Function.comp_def, div_mul_eq_mul_div] using
      hread.copies_le homogeneous strict nonneg degree_le c wellFormed plane a supported

/-- A nontrivial input word gives a vanishing switch, polynomial-time evaluation, and finite type. -/
theorem easy (w : Word n) (nontrivial : ¬P.wordProblem w) :
    let S := (setting n).family (background P) (switch w)
    S.Vanishes 0 ∧ S.PolynomialTime ∧ S.FiniteType := by
  rw [family_eq]
  let working := workingPresentation P w
  have denotation : working.denotation = palette P Qbar w := workingPresentation_denotation P w
  rw [← denotation]
  have left : working.denotation.left = signature Qbar w ::
      (backgroundWords P).map (fun row => (lettering P).tile row.get) := by
    rw [denotation]
    change signature Qbar w :: (backgroundWords P).map (fun word => tensor Qbar (wordGate word)) = _
    congr 1
    exact List.map_congr_left fun word _ => Lettering.standard_wordTile (degree P) word
  have inactive : working.denotation.Inert firstLabel := denotation.symm ▸ inert P w nontrivial
  have finite : working.palette.equalities = false := rfl
  let data := unitBackground (P := working) (L := lettering P) (signature Qbar w) (backgroundWords P) left
    (FiniteStructural.weights working) (FiniteStructural.zero_mem working) (FiniteStructural.one_mem working)
    (FiniteStructural.program working) (FiniteStructural.correct working (degree P) finite)
  exact ⟨inactive.vanishes 0 rfl, working.polynomialTime_iff.mpr (data.hasPolynomialTimeAlgorithm inactive),
    working.denotation.finiteType_of_inert (lettering P) inactive
      (tiledOutside_firstLabel (signature Qbar w) (backgroundWords P) left)
      ((lettering P).tame_of_finite working.denotation (by rw [denotation]; rfl))⟩

end Undec.FirstFamily
