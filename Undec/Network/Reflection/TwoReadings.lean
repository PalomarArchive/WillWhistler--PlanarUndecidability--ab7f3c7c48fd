module

public import Undec.Network.Reflection.TwoPalettes
public import Undec.Network.Reflection.TwoReversal
public import Undec.Network.Reflection.TileAlgorithm

/-! The homogeneous pair count certifies both orientations of the binary switch. -/

@[expose] public section

namespace Undec.Reflection.TwoValues

open BooleanTensors StandardSwitch
open SmallPresentationStatements (FP Word)
open SmallPresentationStatements.Word (eval)
open ThreeInvolutions (PresentationData Extension stable middle flip)
open Medial.RestrictedCables (selector junction stateDegree selector_readsTrivially junction_readsTrivially)
open Undec.Core.Holant.Complexity.Structured (reverseOfFnRev)
open TileAlgorithm (prefixLabels)

variable {n m : ℕ} (P : FP n m)
  (hn : ∀ i, TwoLetters.displayed P i ≠ 1) (hi : Function.Injective (TwoLetters.displayed P))

local notation "d" => PresentationData P hn hi
local notation "count" => ReflectedHNN.pairCount d

noncomputable def degree : Fin 2 → Extension d := positiveDegrees (stable d) (middle d)

noncomputable def lettering : Lettering 2 (Extension d) := Lettering.standard 2 (degree P hn hi)

private theorem pair_mul_square :
    (degree P hn hi 0 * degree P hn hi 1) * (degree P hn hi 0 * degree P hn hi 1) = 1 := by
  change (stable d * ((stable d)⁻¹ * middle d)) * (stable d * ((stable d)⁻¹ * middle d)) = 1
  simp

private theorem stateSquare (i : Fin 2) : (stateDegree (degree P hn hi) i) ^ 2 = 1 := by
  fin_cases i
  · exact (pow_two _).trans (pair_mul_square P hn hi)
  · let a := degree P hn hi 0
    let b := degree P hn hi 1
    change (b * a) ^ 2 = 1
    calc
      _ = a⁻¹ * ((a * b) * (a * b)) * a := by rw [pow_two]; group
      _ = 1 := by rw [pair_mul_square P hn hi]; simp

private theorem positiveCode_degree (w : Word 2) :
    ((TwoLetters.positiveCode w).map (degree P hn hi)).prod = eval ![stable d, middle d] w := by
  have square : (stable d * ((stable d)⁻¹ * middle d)) *
      (stable d * ((stable d)⁻¹ * middle d)) = 1 := pair_mul_square P hn hi
  change ((TwoLetters.positiveCode w).map ![stable d, (stable d)⁻¹ * middle d]).prod = _
  rw [TwoLetters.positiveCode_value _ _ square]
  simp

include hn hi in
private theorem relator_neutral (i : Fin (m + m + 1 + 1)) :
    ((positiveRows (ReflectedHNN.presentation P) i).map (degree P hn hi)).prod = 1 := by
  have four : (TwoLetters.fourBits.map (degree P hn hi)).prod = 1 := by
    simpa [TwoLetters.fourBits, mul_assoc] using pair_mul_square P hn hi
  refine Fin.cases four (fun j => ?_) i
  change ((TwoLetters.positiveCode ((ReflectedHNN.presentation P).relator j) ++
    TwoLetters.fourBits).map (degree P hn hi)).prod = 1
  rw [List.map_append, List.prod_append, four, mul_one, positiveCode_degree]
  exact ReflectedHNN.eval_relator_extension P hn hi j

private theorem reversed_neutral (word : List (Fin 2)) :
    (word.reverse.map (degree P hn hi)).prod = 1 ↔ (word.map (degree P hn hi)).prod = 1 :=
  reverseProd_eq_one_iff (flip d) (stable d) (middle d) (ThreeInvolutions.flip_stable d)
    (ThreeInvolutions.flip_middle d) (ThreeInvolutions.middle_mul_self d) word

private theorem reversed_count (word : List (Fin 2)) :
    count (word.reverse.map (degree P hn hi)).prod = count (word.map (degree P hn hi)).prod :=
  reverseProd_count (flip d) (stable d) (middle d) (ThreeInvolutions.flip_stable d)
    (ThreeInvolutions.flip_middle d) (ThreeInvolutions.middle_mul_self d) count
    (ReflectedHNN.pairCount_homogeneous d) (ReflectedHNN.pairCount_inverse_flip d) word

include hn hi in
private theorem background_neutral (word : List (Fin 2)) (mem : word ∈ backgroundWords P) :
    (word.map (degree P hn hi)).prod = 1 := by
  rcases List.mem_append.mp mem with h | h
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp h
    exact relator_neutral P hn hi i
  · obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp h
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hrow
    exact (reversed_neutral P hn hi _).mpr (relator_neutral P hn hi i)

include hn hi in
private theorem constraintTile_neutral (word : List (Fin 2)) (mem : word ∈ backgroundWords P) :
    (lettering P hn hi).ConstraintReadsTrivially (Network.BipartiteCaps.bitTile Qbar word) := by
  rw [← Undec.TwoValues.tensor_wordGate]
  intro a support
  exact (Lettering.standard_wordTile_reading (degree P hn hi) word a support).trans
    (background_neutral P hn hi word mem)

private theorem reverse_inverse_prod {G : Type*} [Group G] (deg : Fin 2 → G) (word : List (Fin 2)) :
    (word.reverse.map fun x => (deg x)⁻¹).prod = ((word.map deg).prod)⁻¹ := by
  induction word with
  | nil => simp
  | cons i tail ih =>
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, List.prod_append,
      List.prod_cons, List.prod_nil, mul_one, ih, mul_inv_rev]

include hn hi in
private theorem structuralTile_neutral (word : List (Fin 2)) (mem : word ∈ backgroundWords P) :
    (lettering P hn hi).ReadsTrivially (Network.BipartiteCaps.bitTile Qbar word) := by
  intro a support
  have same : List.ofFn a = word := by
    by_contra no
    apply support
    exact (Lettering.standard_onLetters (degree P hn hi) _ a).trans (ite_eq_right no)
  change (List.ofFn ((fun g => (degree P hn hi g)⁻¹) ∘ a)).prod = 1
  rw [← List.map_ofFn, same]
  have inverse := reverse_inverse_prod (degree P hn hi) word.reverse
  rw [List.reverse_reverse, background_neutral P hn hi _ (reverse_mem_backgroundWords P word mem),
    inv_one] at inverse
  exact inverse

private theorem selectorGate_neutral (x : Fin 12 → Fin 2) (hx : selectorGateTwo x) :
    (lettering P hn hi).constraintReading x = 1 := by
  apply selector_readsTrivially (degree P hn hi) (stateSquare P hn hi) x
  have table : (tensor Qbar selectorGateTwo).table x = 1 := ite_eq_left hx
  have value : (selector Qbar).table x = 1 := by
    exact (congrFun (eq_of_heq (Signature.mk.inj (tensor_selectorGateTwo Qbar)).2) x).symm.trans table
  exact fun zero => one_ne_zero
    (((Lettering.standard_coefficient (degree P hn hi) (selector Qbar) x).trans value).symm.trans zero)

private theorem switch_positive (w : Word n) (hw : ¬ P.wordProblem w) :
    (lettering P hn hi).ConstraintReadsAtLeast count 3 (signature Qbar w) := by
  intro a supported
  have reading := Lettering.standard_switch_reading (degree P hn hi) (testString w) selectorGateTwo
    (selectorGate_neutral P hn hi) a supported
  have test := reading.trans (positiveCode_degree P hn hi (ReflectedHNN.testCode w))
  exact ((congrArg (fun g => count g) test).trans (ReflectedHNN.testCode_pairCount P hn hi w hw)).ge

private theorem mirror_positive (w : Word n) (hw : ¬ P.wordProblem w) :
    (lettering P hn hi).ConstraintReadsAtLeast count 3 (signature Qbar w).reflect := by
  intro a supported
  let deg := degree P hn hi
  have original : (lettering P hn hi).coefficient (signature Qbar w) (a ∘ Fin.rev) ≠ 0 := by
    intro zero
    apply supported
    exact (Lettering.standard_coefficient deg (signature Qbar w).reflect a).trans
      ((Lettering.standard_coefficient deg (signature Qbar w) (a ∘ Fin.rev)).symm.trans zero)
  have good := switch_positive P hn hi w hw (a ∘ Fin.rev) original
  have enum : (List.ofFn a).reverse = List.ofFn (a ∘ Fin.rev) := reverseOfFnRev a
  have read (x : Fin (signature Qbar w).arity → Fin 2) :
      (lettering P hn hi).constraintReading x = ((List.ofFn x).map deg).prod :=
    (congrArg List.prod (List.map_ofFn (f := x) (g := deg))).symm
  change 3 ≤ count ((lettering P hn hi).constraintReading a)
  calc
    3 ≤ count ((lettering P hn hi).constraintReading (a ∘ Fin.rev)) := good
    _ = count ((List.ofFn a).reverse.map deg).prod := congrArg (fun g => count g)
      ((read (a ∘ Fin.rev)).trans (congrArg (fun xs => (xs.map deg).prod) enum.symm))
    _ = count ((List.ofFn a).map deg).prod := reversed_count P hn hi (List.ofFn a)
    _ = count ((lettering P hn hi).constraintReading a) := congrArg (fun g => count g) (read a).symm

include hn hi in
/-- Both selected labels are inert for a nontrivial input word. -/
theorem inert (w : Word n) (hw : ¬ P.wordProblem w) : (palette P Qbar w).Inert (prefixLabels 2) := by
  apply Palette.inert_of_readings (L := lettering P hn hi) (f := count) (μ := 3)
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact switch_positive P hn hi w hw
    refine Fin.cases ?_ (fun k => ?_) j
    · exact mirror_positive P hn hi w hw
    have hk : ¬prefixLabels 2 k.succ.succ.val := by simp [prefixLabels]
    rw [ite_eq_right hk]
    change (lettering P hn hi).ConstraintReadsTrivially ((List.map (Network.BipartiteCaps.bitTile Qbar)
      (backgroundWords P)).get k)
    obtain ⟨word, mem, eq⟩ := List.mem_map.mp (List.get_mem _ k)
    rw [← eq]
    exact constraintTile_neutral P hn hi word mem
  · intro S mem
    rcases List.mem_cons.mp mem with rfl | ht
    · exact junction_readsTrivially (degree P hn hi) (stateSquare P hn hi)
    · obtain ⟨word, legal, rfl⟩ := List.mem_map.mp ht
      exact structuralTile_neutral P hn hi word legal
  · intro falseEq
    cases falseEq
  · exact ReflectedHNN.pairCount_homogeneous d
  · norm_num

end Undec.Reflection.TwoValues
