module

public import Undec.Network.LoopSwitch
public import Undec.Network.StandardReadings
public import Undec.Network.ThreeValueCaps
public import Undec.Network.FiniteIndexEasy
public import Undec.Network.SwitchArities
public import Undec.Network.FamilyAssembly

/-! The three-value switch with the original four-port equality loop. -/

@[expose] public section

namespace Undec.ThreeValues

open SmallPresentationStatements (FP)
open Network.Caps (tiledSwitch)
open Network.LoopSwitch
open Network.EqualitySelectorClosure (payload)
open ThreeInvolutions (PresentationData letters even windowCount windowCount_homogeneous windowCount_invariant testElement)
open BooleanTensors TileAlgorithm

variable {n m : ℕ} (P : FP n m)

/-- The original equality loop allows two coincident smoothings. -/
noncomputable abbrev loopSetting : Setting := ⟨.holant, 3, [0, 1, 2]⟩

/-- An entry of the equality loop indexes its number of supported smoothings. -/
def loopIndex (x : Fin 4 → Fin 3) : ℕ := (smoothingCount x).val

private theorem loopIndex_value (a : Fin 4 → Fin 3) :
    loopSetting.entries.getD (loopIndex a) 0 = (payload Qbar 3).table a := by
  rw [← smoothingCount_value]
  change loopSetting.entries.getD (smoothingCount a).val 0 = ((smoothingCount a).val : Qbar)
  generalize smoothingCount a = count
  fin_cases count <;> norm_num [loopSetting]

/-- The literal test tile followed by the original equality loop. -/
def loopSwitch (w : Word n) : TensorCode := indexedSwitchCode 3 3 loopIndex (ThreeInvolutions.testString w)

theorem loopSwitch_computable : Computable (loopSwitch : Word n → TensorCode) := by
  unfold loopSwitch
  exact (indexedSwitchCode_primrec 3 3 loopIndex).to_comp.comp ThreeInvolutions.testString_computable

noncomputable def loopSignature (w : Word n) : Signature Qbar 3 :=
  tiledSwitch (Lettering.standard 3 (fun _ => ())) id (ThreeInvolutions.testString w) (payload Qbar 3).table

noncomputable def loopPalette (w : Word n) : Palette Qbar 3 :=
  binaryEqualityPalette (loopSignature w :: (backgroundWords P).map (fun word => tensor Qbar (wordGate word)))

theorem loopSwitch_tensor (w : Word n) : loopSetting.tensor (loopSwitch w) = loopSignature w :=
  decode_standard_switch loopSetting (fun _ => ()) rfl 3 loopIndex (payload Qbar 3).table loopIndex_value _

theorem loop_family_eq (w : Word n) : loopSetting.family (background P) (loopSwitch w) = loopPalette P w := by
  have bg := decode_wordCodes_of_entries loopSetting rfl rfl (backgroundWords P) (backgroundWords_nonempty P)
  change binaryEqualityPalette (loopSetting.tensor (loopSwitch w) ::
    (wordCodes 3 (backgroundWords P) (backgroundWords_nonempty P)).map loopSetting.tensor) = _
  rw [loopSwitch_tensor, bg]
  rfl

variable (hn : ∀ i, TwoLetters.displayed P i ≠ 1) (hi : Function.Injective (TwoLetters.displayed P))

local notation "d" => PresentationData P hn hi
local notation "L₃" => lettering P hn hi

include hn hi in
theorem loop_easy (w : Word n) (nontrivial : ¬ P.wordProblem w) :
    (loopPalette P w).Vanishes 0 ∧ (loopPalette P w).PolynomialTime ∧ (loopPalette P w).FiniteType := by
  have head : (L₃).ConstraintReadsAtLeastOn (even d) (windowCount d) 6 (loopSignature w) := by
    change (L₃).ConstraintReadsAtLeastOn (even d) (windowCount d) 6
      (tiledSwitch (L₃) id (ThreeInvolutions.testString w) (payload Qbar 3).table)
    intro a support
    have neutral := Lettering.standard_equalityLoop_readsTrivially (letters d) (ThreeInvolutions.letters_square d)
    have read := tiledSwitch_reading (L₃) id (ThreeInvolutions.testString w) (payload Qbar 3) neutral a support
    change (L₃).constraintReading a = ((ThreeInvolutions.testString w).map (letters d)).prod at read
    rw [← TwoLetters.eval_unsigned, ThreeInvolutions.testString_value P hn hi w] at read
    have mem : (L₃).constraintReading a ∈ even d := read.symm ▸ (testElement P hn hi w).property
    have eq : (⟨(L₃).constraintReading a, mem⟩ : even d) = testElement P hn hi w := Subtype.ext read
    exact ⟨mem, by rw [eq, (ThreeInvolutions.testString_capping P hn hi w).2 nontrivial]⟩
  have newReadings : (loopPalette P w).SubgroupSwitchReadings (L₃) firstLabel (even d) (windowCount d) 6 :=
    subgroupReadings_replaceFirst (readings P hn hi w nontrivial) head
  have left : (loopPalette P w).left = loopSignature w :: (backgroundWords P).map (fun v => (L₃).tile v.get) := by
    exact congrArg (List.cons (loopSignature w))
      (List.map_congr_left fun v _ => Lettering.standard_wordTile (letters d) v)
  have tiles := tiledOutside_firstLabel_palette (loopSignature w) (backgroundWords P) left
  obtain ⟨vanishes, easy, finite⟩ := newReadings.easy (windowCount_invariant d) (windowCount_homogeneous d)
    (by norm_num) tiles ((L₃).tame_of_finite _ rfl)
  exact ⟨vanishes 0 rfl, easy, finite⟩

include hn hi in
theorem loop_hard (w : Word n) (trivial : P.wordProblem w) :
    ¬ (loopPalette P w).Vanishes 0 ∧ (loopPalette P w).SharpPHard ∧ ¬ (loopPalette P w).FiniteType := by
  obtain ⟨c, valid, plane, appears, width, side, scalar, nonzero, value⟩ :=
    palette_realizes_payload P hn hi w trivial (payload Qbar 3).table (loopSignature w) rfl
  have realizes : c.Realizes (loopPalette P w) (fun a => scalar * (payload Qbar 3).table a) :=
    ⟨width, valid, plane, fun dart mem => by obtain ⟨i, rfl⟩ := List.mem_iff_get.mp mem; exact side i, value⟩
  exact binaryEquality_hard (by decide) nonzero appears realizes

/-- Theorem 8.6 with the original loop payload, before introducing selector legs. -/
theorem original_loop_family :
    ∃ (n m : ℕ) (P : FP n m), Sigma01Complete P.wordProblem ∧
      IsSwitchFamily loopSetting (List.ofFn P.relator) (background P) (loopSwitch : Word n → TensorCode) ∧
      ∃ A B : ℕ, ∀ w : Word n, (loopSwitch w).1.val ≤ A * w.length + B := by
  obtain ⟨P, complete, _, hn, hi⟩ := exists_perfect_base_group
  refine ⟨_, _, P, complete, ?_, ?_⟩
  · refine ⟨Sigma01Complete.not_computable (publicWordProblem_complete P complete), loopSwitch_computable, ?_, ?_⟩
    · intro w h
      rw [loop_family_eq]
      exact loop_easy P hn hi w (fun t => h ((wordProblem_iff_isTrivialWord P w).mp t))
    · intro w h
      rw [loop_family_eq]
      exact loop_hard P hn hi w ((wordProblem_iff_isTrivialWord P w).mpr h)
  · obtain ⟨A, B, bound⟩ := ThreeInvolutions.testString_length_le _
    exact ⟨A, B + 4, fun w => (Nat.add_le_add_right (bound w) 4).trans_eq (Nat.add_assoc _ _ _)⟩

end Undec.ThreeValues
