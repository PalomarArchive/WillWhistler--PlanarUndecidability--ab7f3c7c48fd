module

public import Undec.Network.FiveValueLoopCodes
public import Undec.Network.FiveValueEasy
public import Undec.Network.FiveValueCaps
public import Undec.Network.EqualityLoopHard
public import Undec.Network.SwitchArities
public import Undec.Network.FamilyAssembly
public import Undec.Medial.FourierLoop

/-! The original planar CSP family on five values with a four-port loop payload. -/

@[expose] public section

namespace Undec.FiveValues.Loop

open scoped IntermediateField
open SmallPresentationStatements (FP)
open SmallPresentationStatements.Word (eval)
open Network.Caps
open Network.EqualitySelectorClosure

variable {n m : ℕ} (P : FP n m) [Group.IsPerfect P.Group]
  (hn : ∀ i, TwoLetters.displayed P i ≠ 1) (hi : Function.Injective (TwoLetters.displayed P))
  (ω : Qbar) (hω : IsPrimitiveRoot ω 3)

/-- The original switch consists of the Fourier test word followed by the loop tensor. -/
noncomputable def switch (w : Word n) : TensorCode := loopSwitchCode (testString P hn hi w)

theorem switch_computable : Computable (switch P hn hi) :=
  loopSwitchCode_primrec.to_comp.comp (testString_computable P hn hi)

@[simp] theorem switch_arity (w : Word n) : (switch P hn hi w).1.val = (testString P hn hi w).length + 4 :=
  loopSwitchCode_arity _

theorem switch_arity_le : ∃ A B : ℕ, ∀ w : Word n, (switch P hn hi w).1.val ≤ A * w.length + B := by
  obtain ⟨A, B, bound⟩ := FiveValues.switch_arity_le P hn hi
  refine ⟨A, B, fun w => ?_⟩
  rw [switch_arity]
  exact (show (testString P hn hi w).length + 4 ≤ (testString P hn hi w).length + 8 by omega).trans (bound w)

local notation "L₅" => cspLettering P hn hi ω hω
local notation "Family" => Setting.family (loopSetting ω) (background P hn hi)

noncomputable abbrev tileLoop (word : List (Fin 3)) : Signature Qbar 5 :=
  tiledSwitch L₅ activeLetter word (payload Qbar 5).table

theorem family_left (w : Word n) : (Family (switch P hn hi w)).left =
    tileLoop P hn hi ω hω (testString P hn hi w) ::
      (backgroundWords P hn hi).map (wordTile P hn hi ω hω) := by
  change (loopSetting ω).tensor (loopSwitchCode (testString P hn hi w)) ::
    ((backgroundWords P hn hi).map tileCode).map (loopSetting ω).tensor = _
  rw [(originalAlphabet P hn hi).tensor_loopSwitchCode ω hω, List.map_map]
  congr 1
  exact List.map_congr_left (fun word hword => (originalAlphabet P hn hi).tensor_tileCode_loopSetting ω hω word
    (backgroundWords_ne_nil P hn hi hword))

private theorem family_left_tiles (w : Word n) : (Family (switch P hn hi w)).left =
    tileLoop P hn hi ω hω (testString P hn hi w) ::
      (tileWords P hn hi).map (fun word => (L₅).tile word.get) := by
  rw [family_left P hn hi ω hω]
  exact congrArg (tileLoop P hn hi ω hω (testString P hn hi w) :: ·)
    (List.cons.inj ((FiveValues.family_left P hn hi ω hω w).symm.trans
      (FiveValues.family_left_tiles P hn hi ω hω w))).2

private noncomputable def loopEntries : List (ℚ⟮ω⟯) :=
  let a := IntermediateField.AdjoinSimple.gen ℚ ω
  cubeRootEntries ω ++ [2, -2, 2 * a, -2 * a, 2 * a ^ 2, -2 * a ^ 2]

/-- All entries of the original switch lie in the same quadratic field as its tiles. -/
@[no_expose]
noncomputable def presentation (w : Word n) : Presentation 5 :=
  Presentation.cubeRoot ω hω ((loopSetting ω).paletteWithEntries (loopEntries ω)
    (switch P hn hi w :: (background P hn hi).1, (background P hn hi).2))

@[simp] theorem presentation_denotation (w : Word n) :
    (presentation P hn hi ω hω w).denotation = Family (switch P hn hi w) := by
  let f := (IntermediateField.adjoin ℚ {ω}).val.toRingHom
  have two : (↑(2 : ℚ⟮ω⟯) : Qbar) = 2 := map_ofNat f 2
  have values : (loopEntries ω).map f = (loopSetting ω).entries := by
    simp [f, loopEntries, cubeRootEntries, cspSetting, IntermediateField.AdjoinSimple.gen, two]
  exact (loopSetting ω).map_paletteWithEntries (loopEntries ω) f values _

private theorem loop_neutral : (L₅).ConstraintReadsTrivially (payload Qbar 5) := by
  have tensorEq : (payload Qbar 5) =
      Medial.loopTensor (fun i j : Fin 5 => if i = j then 1 else 0) :=
    congrArg (Signature.mk 4) (funext fun a => (Medial.Paired.equalityPayload_eq a).symm)
  rw [tensorEq]
  exact Fourier.equalityLoop_readsTrivially (-1) ω (IsPrimitiveRoot.neg_one 0 (by decide)) hω
    (Fourier.cyclicDegree _ (degreeAlphabet_zero_square P hn hi))
    (Fourier.cyclicDegree _ (degreeAlphabet_one_cube P hn hi))

private theorem tileLoop_reading (word : List (Fin 3)) (a : Fin (word.length + 4) → Fin 5)
    (supported : (L₅).coefficient (tileLoop P hn hi ω hω word) a ≠ 0) :
    (L₅).constraintReading a = eval (degreeAlphabet P hn hi) (TwoLetters.unsigned word) := by
  have read := Network.LoopSwitch.tiledSwitch_reading L₅ activeLetter word
    (payload Qbar 5) (loop_neutral P hn hi ω hω) a supported
  rw [TwoLetters.eval_unsigned]
  exact read.trans (congrArg List.prod (List.map_congr_left fun i _ => cspLettering_active_degree P hn hi ω hω i))

include hω in
theorem inert (w : Word n) (nontrivial : ¬P.wordProblem w) :
    (Family (switch P hn hi w)).Inert TileAlgorithm.firstLabel := by
  let word := testString P hn hi w
  let tiles := (backgroundWords P hn hi).map (wordTile P hn hi ω hω)
  have old : (cspSetting ω).family (background P hn hi) (FiveValues.switch P hn hi w) =
      ⟨tileSelector P hn hi ω hω word :: tiles, [], true⟩ :=
    congrArg (fun left => (⟨left, [], true⟩ : Palette Qbar 5)) (FiveValues.family_left P hn hi ω hω w)
  have new : Family (switch P hn hi w) = ⟨tileLoop P hn hi ω hω word :: tiles, [], true⟩ :=
    congrArg (fun left => (⟨left, [], true⟩ : Palette Qbar 5)) (family_left P hn hi ω hω w)
  have atSwitch : (L₅).ConstraintReadsAtLeastOn (degreeSubgroup P hn hi) (degreeQuasimorphism P hn hi)
      14 (tileLoop P hn hi ω hω word) := by
    intro a support
    have read := tileLoop_reading P hn hi ω hω word a support
    have mem : (L₅).constraintReading a ∈ degreeSubgroup P hn hi :=
      read.symm ▸ testRead_in_degreeSubgroup P hn hi w
    have same : (⟨(L₅).constraintReading a, mem⟩ : degreeSubgroup P hn hi) = testElement P hn hi w :=
      Subtype.ext read
    exact ⟨mem, by rw [same, (testString_capping P hn hi w).2 nontrivial]⟩
  have oldReadings := FiveValues.family_switchReadings P hn hi ω hω w nontrivial
  rw [old] at oldReadings
  rw [new]
  exact (Network.LoopSwitch.subgroupReadings_replaceFirst oldReadings atSwitch).inert
    (degreeQuasimorphism_invariant P hn hi) (degreeQuasimorphism_homogeneous P hn hi) (by norm_num)

include hω in
theorem easy (w : Word n) (nontrivial : ¬P.wordProblem w) :
    let S := Family (switch P hn hi w)
    S.Vanishes 0 ∧ S.PolynomialTime ∧ S.FiniteType := by
  let S := Family (switch P hn hi w)
  let head := tileLoop P hn hi ω hω (testString P hn hi w)
  have safe := inert P hn hi ω hω w nontrivial
  have left := family_left_tiles P hn hi ω hω w
  have tiles : (L₅).TiledOutside S TileAlgorithm.firstLabel :=
    TileAlgorithm.tiledOutside_firstLabel_palette head (tileWords P hn hi) left
  have tame : (L₅).Tame S := Fourier.lettering_tame (-1) ω (IsPrimitiveRoot.neg_one 0 (by decide)) hω
    (Fourier.cyclicDegree _ (degreeAlphabet_zero_square P hn hi))
    (Fourier.cyclicDegree _ (degreeAlphabet_one_cube P hn hi)) S rfl rfl
  refine ⟨safe.vanishes 0 (by decide), ⟨⟨presentation P hn hi ω hω w, presentation_denotation P hn hi ω hω w⟩, ?_⟩,
    Palette.finiteType_of_inert L₅ safe tiles tame⟩
  intro E denotes
  have right : E.denotation.right = [] := (congrArg Palette.right denotes).trans rfl
  have structural := structuralProgram_correct E ω hω
    (Fourier.cyclicDegree _ (degreeAlphabet_zero_square P hn hi))
    (Fourier.cyclicDegree _ (degreeAlphabet_one_cube P hn hi)) right
  let data := TileAlgorithm.unitBackground (P := E) (L := L₅) head (tileWords P hn hi)
    ((congrArg Palette.left denotes).trans left) (structuralWeights E) (structuralWeights_zero E)
    (structuralWeights_one E) (structuralProgram E) structural
  exact data.hasPolynomialTimeAlgorithm (denotes.symm ▸ safe)

include hω in
/-- A trivial word caps the four-port loop directly using binary equalities. -/
theorem realizes_loop (w : Word n) (trivial : P.wordProblem w) :
    HasMarkedBinaryLoop (Family (switch P hn hi w)).left := by
  obtain ⟨picture⟩ := testString_picture P hn hi w trivial
  let S := Family (switch P hn hi w)
  let p := binaryEqualityPalette S.left
  have left := family_left P hn hi ω hω w
  let j : Fin p.left.length := ⟨0, by change 0 < S.left.length; simp [S, left]⟩
  have hub : p.left.get j = tiledSwitch L₅ activeLetter (testString P hn hi w) (payload Qbar 5).table := by
    have eq : S.left[0]? = some (tileLoop P hn hi ω hω (testString P hn hi w)) := by
      change (Family (switch P hn hi w)).left[0]? = _
      rw [left]
      rfl
    exact Option.some.inj ((List.getElem?_eq_getElem j.isLt).symm.trans eq)
  have tiles (row : List (Fin picture.map.dartCount)) (hr : row ∈ picture.internalDarts) :
      ∃ i : Fin p.left.length, p.left.get i = (L₅).tile (fun k : Fin row.length => activeLetter (picture.letter (row.get k))) := by
    have mem : wordTile P hn hi ω hω (row.map picture.letter) ∈ S.left := by
      change _ ∈ (Family (switch P hn hi w)).left
      rw [left]
      exact List.mem_cons_of_mem _ (List.mem_map_of_mem (picture_rows_in_background P hn hi picture row hr))
    obtain ⟨i, eq⟩ := List.mem_iff_get.mp mem
    exact ⟨i, eq.trans (NumberedPicture.tile_of_row_word L₅ activeLetter picture.letter row).symm⟩
  have pair (i : Fin 3) : (equality Qbar 5 2).onLetters
      ![(L₅).letter (activeLetter i), (L₅).letter (activeLetter (dualIndex i))] ≠ 0 := by
    rw [active_wire_value P hn hi ω hω i]
    exact Nat.cast_ne_zero.mpr (Fourier.blockSize_pos (activeCharacter i)).ne'
  obtain ⟨c, valid, plane, present, _, width, side, scalar, nonzero, value⟩ :=
    picture.attached_binaryWire_realizes_with_arity L₅ activeLetter p (payload Qbar 5).table j 0
      hub tiles (fun _ r => Network.LoopSwitch.binaryEquality_wire S.left r) pair
  refine ⟨c, present, scalar, nonzero, width, valid, plane, ?_, value⟩
  intro dart mem
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp mem
  exact side i

theorem presentation_truthTableHard (w : Word n) (trivial : P.wordProblem w) :
    TruthTableHard (presentation P hn hi ω hω w) := by
  let E := presentation P hn hi ω hω w
  have cap : HasMarkedBinaryLoop E.denotation.left := by
    rw [presentation_denotation]
    exact realizes_loop P hn hi ω hω w trivial
  exact allEqualities_truthTableHard_of_binary_loop E (by decide) cap

include hω in
theorem hard (w : Word n) (trivial : P.wordProblem w) :
    let S := Family (switch P hn hi w)
    ¬S.Vanishes 0 ∧ S.SharpPHard ∧ ¬S.FiniteType := by
  have cap := realizes_loop P hn hi ω hω w trivial
  refine ⟨not_vanishes_of_binary_loop (by change 0 < 5; decide) cap, ?_,
    not_finiteType_of_binary_loop (by change 2 ≤ 5; decide) cap⟩
  rw [← presentation_denotation P hn hi ω hω w]
  exact (presentation P hn hi ω hω w).sharpPHard_of_truthTableHard
    (presentation_truthTableHard P hn hi ω hω w trivial)

include hω in
theorem isSwitchFamily (complete : Sigma01Complete P.wordProblem) :
    IsSwitchFamily (loopSetting ω) (List.ofFn P.relator) (background P hn hi) (switch P hn hi) := by
  refine ⟨(publicWordProblem_complete P complete).not_computable, switch_computable P hn hi, ?_, ?_⟩
  · intro w nontrivial
    exact easy P hn hi ω hω w (fun trivial => nontrivial ((wordProblem_iff_isTrivialWord P w).mp trivial))
  · intro w trivial
    exact hard P hn hi ω hω w ((wordProblem_iff_isTrivialWord P w).mpr trivial)

/-- Theorem 8.8 with its original four-port Fourier switch. -/
theorem family_results (ω : Qbar) (hω : IsPrimitiveRoot ω 3) :
    ∃ (n m : ℕ) (P : FP n m) (perfect : Group.IsPerfect P.Group)
      (hn : ∀ i, TwoLetters.displayed P i ≠ 1) (hi : Function.Injective (TwoLetters.displayed P)),
      let _ := perfect
      Sigma01Complete P.wordProblem ∧
      IsSwitchFamily (loopSetting ω) (List.ofFn P.relator) (background P hn hi) (switch P hn hi) ∧
      ∃ A B : ℕ, ∀ w : Word n, (switch P hn hi w).1.val ≤ A * w.length + B := by
  obtain ⟨P, complete, perfect, hn, hi⟩ := exists_perfect_base_group
  let _ : Group.IsPerfect P.Group := Group.isPerfect_def.mpr perfect
  exact ⟨_, _, P, inferInstance, hn, hi, complete, isSwitchFamily P hn hi ω hω complete, switch_arity_le P hn hi⟩

end Undec.FiveValues.Loop
