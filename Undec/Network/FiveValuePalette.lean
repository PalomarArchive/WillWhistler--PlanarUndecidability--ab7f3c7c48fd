module

public import Undec.Group.HNN.FiveValueTestCode
public import Undec.Network.DenseTensors
public import Undec.Network.FourierSelector
public import Undec.Network.FourierTameness
public import Undec.Network.FreeEdges

/-! Exact dense codes for the five-value background and switch. -/

@[expose] public section

namespace Undec.FiveValues

open SmallPresentationStatements (FP)
open SmallPresentationStatements.Word (eval)

private theorem negOneRoot : IsPrimitiveRoot (-1 : Qbar) 2 := IsPrimitiveRoot.neg_one 0 (by decide)

/-- The characters of the active alphabet, in the order involution, cycle, inverse cycle. -/
def activeCharacter (i : Fin 3) : Fourier.Blocks 2 3 := ![.inl 1, .inr 1, .inr 2] i

/-- The corresponding indices in the full Fourier lettering. -/
def activeLetter (i : Fin 3) : Fin 5 := Fourier.blockNumber 2 3 (activeCharacter i)

/-- The dual operation on the three active letters. -/
def dualIndex (i : Fin 3) : Fin 3 := ![0, 2, 1] i

def inverseString (word : List (Fin 3)) : List (Fin 3) := word.reverse.map dualIndex

/-- The group degrees of the active letters in the two Fourier blocks. -/
structure Alphabet (Γ : Type) [Group Γ] where
  involution : Γ
  cycle : Γ
  square : involution ^ 2 = 1
  cube : cycle ^ 3 = 1

namespace Alphabet

variable {Γ : Type} [Group Γ] (A : Alphabet Γ)

def degree : Fin 3 → Γ := ![A.involution, A.cycle, A.cycle⁻¹]

def read (word : List (Fin 3)) : Γ := (word.map A.degree).prod

noncomputable def lettering (ω : Qbar) (hω : IsPrimitiveRoot ω 3) : Lettering 5 Γ :=
  Fourier.lettering (-1) ω (by exact negOneRoot) hω
    (Fourier.cyclicDegree _ A.square) (Fourier.cyclicDegree _ A.cube)

theorem lettering_grades (ω : Qbar) (hω : IsPrimitiveRoot ω 3) :
    (A.lettering ω hω).Grades .csp :=
  Fourier.lettering_grades (-1) ω negOneRoot hω _ _

@[simp] theorem lettering_active_degree (ω : Qbar) (hω : IsPrimitiveRoot ω 3) (i : Fin 3) :
    (A.lettering ω hω).deg (activeLetter i) = A.degree i := by
  have hpow : A.cycle ^ 2 = A.cycle⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ]
    exact A.cube
  fin_cases i <;> simp [lettering, Fourier.lettering, activeLetter, activeCharacter,
    Fourier.cyclicDegree, degree]
  · exact pow_one _
  · exact pow_one _
  · exact hpow

theorem reading_activeString (ω : Qbar) (hω : IsPrimitiveRoot ω 3) (word : List (Fin 3)) :
    (A.lettering ω hω).constraintReading (fun i => activeLetter (word.get i)) = A.read word := by
  simp only [Lettering.constraintReading, lettering_active_degree]
  change (List.ofFn (A.degree ∘ word.get)).prod = _
  rw [← List.map_ofFn, List.ofFn_get]
  rfl

theorem degree_dualIndex (i : Fin 3) : A.degree (dualIndex i) = (A.degree i)⁻¹ := by
  have hinv : A.involution⁻¹ = A.involution :=
    inv_eq_of_mul_eq_one_right (by simpa [pow_two] using A.square)
  fin_cases i <;> simp [degree, dualIndex, hinv]

theorem read_inverseString (word : List (Fin 3)) :
    A.read (inverseString word) = (A.read word)⁻¹ := by
  induction word with
  | nil => simp [inverseString, read]
  | cons a word ih =>
    rw [show inverseString (a :: word) = inverseString word ++ [dualIndex a] by simp [inverseString]]
    simp only [read, List.map_append, List.map_cons, List.map_nil, List.prod_append,
      List.prod_cons, List.prod_nil, mul_one, mul_inv_rev]
    rw [A.degree_dualIndex]
    exact congrArg (· * (A.degree a)⁻¹) ih

end Alphabet

section Group

variable {n m : ℕ} (P : FP n m) [Group.IsPerfect P.Group]
  (hn : ∀ i, TwoLetters.displayed P i ≠ 1) (hi : Function.Injective (TwoLetters.displayed P))
  (ω : Qbar) (hω : IsPrimitiveRoot ω 3)

def originalAlphabet : Alphabet (DegreeGroup P hn hi) :=
  ⟨degreeAlphabet P hn hi 0, degreeAlphabet P hn hi 1,
    degreeAlphabet_zero_square P hn hi, degreeAlphabet_one_cube P hn hi⟩

/-- The two-block Fourier lettering in the group of the capping presentation. -/
noncomputable def cspLettering : Lettering 5 (DegreeGroup P hn hi) :=
  (originalAlphabet P hn hi).lettering ω hω

theorem cspLettering_grades : (cspLettering P hn hi ω hω).Grades .csp :=
  (originalAlphabet P hn hi).lettering_grades ω hω

@[simp] theorem cspLettering_active_degree (i : Fin 3) :
    (cspLettering P hn hi ω hω).deg (activeLetter i) = degreeAlphabet P hn hi i :=
  (originalAlphabet P hn hi).lettering_active_degree ω hω i

theorem reading_activeString (word : List (Fin 3)) :
    (cspLettering P hn hi ω hω).constraintReading (fun i => activeLetter (word.get i)) =
      eval (degreeAlphabet P hn hi) (TwoLetters.unsigned word) := by
  rw [TwoLetters.eval_unsigned]
  exact (originalAlphabet P hn hi).reading_activeString ω hω word

private theorem read_inverseString (word : List (Fin 3)) :
    eval (degreeAlphabet P hn hi) (TwoLetters.unsigned (inverseString word)) =
      (eval (degreeAlphabet P hn hi) (TwoLetters.unsigned word))⁻¹ := by
  simp only [TwoLetters.eval_unsigned]
  exact (originalAlphabet P hn hi).read_inverseString word

end Group

/-- A nonzero coded entry is a sign and a power of the cubic root. -/
abbrev Entry := Option (ZMod 2 × ZMod 3)

local instance : Primcodable (ZMod 2) := (inferInstance : Primcodable (Fin 2))

local instance : Primcodable (ZMod 3) := (inferInstance : Primcodable (Fin 3))

def entryIndex : Entry → ℕ
  | none => 0
  | some (a, b) => 1 + a.val + 2 * b.val

/-- Interpret the sign and cubic phase of a coded entry. -/
noncomputable def entryValue (ω : Qbar) : Entry → Qbar
  | none => 0
  | some (a, b) => (-1 : Qbar) ^ a.val * ω ^ b.val

def entryOne : Entry := some (0, 0)

def entryMul : Entry → Entry → Entry
  | some (a, b), some (c, d) => some (a + c, b + d)
  | _, _ => none

private theorem entryValue_mul (ω : Qbar) (hω : IsPrimitiveRoot ω 3) (a b : Entry) :
    entryValue ω (entryMul a b) = entryValue ω a * entryValue ω b := by
  rcases a with _ | ⟨a, c⟩ <;> rcases b with _ | ⟨b, d⟩ <;> simp [entryMul, entryValue]
  norm_num [ZMod.val_add, Fourier.pow_mod_eq (-1 : Qbar) negOneRoot.pow_eq_one,
    Fourier.pow_mod_eq ω hω.pow_eq_one, pow_add, mul_assoc, mul_left_comm, mul_comm]

private theorem entryIndex_value (ω : Qbar) (a : Entry) :
    (cspSetting ω).entries.getD (entryIndex a) 0 = entryValue ω a := by
  rcases a with _ | ⟨a, b⟩
  · rfl
  · fin_cases a <;> fin_cases b <;> norm_num [cspSetting, entryIndex, entryValue, ZMod.val]

def letterEntry (i : Fin 3) (x : Fin 5) : Entry :=
  match activeCharacter i, (Fourier.blockNumber 2 3).symm x with
  | .inl a, .inl b => some (a * b, 0)
  | .inr a, .inr b => some (0, a * b)
  | _, _ => none

theorem letterEntry_value {Γ : Type} [Group Γ] (A : Alphabet Γ)
    (ω : Qbar) (hω : IsPrimitiveRoot ω 3) (i : Fin 3) (x : Fin 5) :
    entryValue ω (letterEntry i x) = (A.lettering ω hω).letter (activeLetter i) x := by
  unfold Alphabet.lettering Fourier.lettering
  simp only [activeLetter, Equiv.symm_apply_apply]
  cases ha : activeCharacter i <;> cases hx : (Fourier.blockNumber 2 3).symm x <;>
    simp [letterEntry, ha, hx, entryValue, Fourier.blockLetter, Fourier.cyclic]

def tileStep (acc : ℕ × Entry) (i : Fin 3) : ℕ × Entry :=
  (acc.1 / 5, entryMul acc.2 (letterEntry i (radixDigit 5 acc.1 0)))

def tileEntry (word : List (Fin 3)) (index : ℕ) : Entry :=
  (word.foldl tileStep (index, entryOne)).2

private theorem tileStep_primrec : Primrec₂ tileStep := by
  have hp : Primrec fun a : (ℕ × Entry) × Fin 3 => a.1.1 / 5 :=
    Primrec.nat_div.comp (Primrec.fst.comp Primrec.fst) (Primrec.const 5)
  have hd : Primrec fun a : (ℕ × Entry) × Fin 3 => radixDigit 5 a.1.1 0 :=
    (radixDigit_primrec 5).comp (Primrec.fst.comp Primrec.fst) (Primrec.const 0)
  have hm : Primrec fun a : Entry × Fin 3 × Fin 5 => entryMul a.1 (letterEntry a.2.1 a.2.2) :=
    Primrec.dom_finite _
  exact (hp.pair (hm.comp ((Primrec.snd.comp Primrec.fst).pair (Primrec.snd.pair hd)))).to₂

theorem tileEntry_primrec : Primrec₂ tileEntry :=
  (Primrec.snd.comp (Primrec.list_foldl Primrec.fst (Primrec.snd.pair (Primrec.const entryOne))
    (tileStep_primrec.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂)).to₂

/-- The dense code of a tile. Empty words use a positive dummy arity. -/
def tileCode (word : List (Fin 3)) : TensorCode :=
  denseTensorCode 5 (successorArity (word.length - 1)) fun i => entryIndex (tileEntry word i)

def selectorIndex (i : ℕ) : ℕ :=
  Fourier.selectorEntry (m := 2) (n := 3) (finFunctionFinEquiv.symm ⟨i % (5 ^ 8), by omega⟩)

private theorem selectorIndex_primrec : Primrec selectorIndex := by
  let digit (i : ℕ) : Fin (5 ^ 8) := ⟨i % (5 ^ 8), by omega⟩
  have hd : Primrec digit := Primrec.fin_val_iff.mp (Primrec.nat_mod.comp Primrec.id (Primrec.const _))
  have hs : Primrec fun i : Fin (5 ^ 8) =>
      Fourier.selectorEntry (m := 2) (n := 3) (finFunctionFinEquiv.symm i) := Primrec.dom_finite _
  exact hs.comp hd

def switchIndex (word : List (Fin 3)) (i : ℕ) : ℕ :=
  if selectorIndex (i / 5 ^ word.length) = 1 then entryIndex (tileEntry word (i % 5 ^ word.length)) else 0

private theorem switchIndex_primrec : Primrec₂ switchIndex := by
  have exponent : Primrec fun a : List (Fin 3) × ℕ => 5 ^ a.1.length :=
    Primrec.nat_pow.comp (Primrec.const 5) (Primrec.list_length.comp Primrec.fst)
  have hs := selectorIndex_primrec.comp (Primrec.nat_div.comp Primrec.snd exponent)
  have hb := (Primrec.dom_finite entryIndex).comp
    (tileEntry_primrec.comp Primrec.fst (Primrec.nat_mod.comp Primrec.snd exponent))
  have condition : PrimrecPred (fun a : List (Fin 3) × ℕ => selectorIndex (a.2 / 5 ^ a.1.length) = 1) :=
    Primrec.eq.comp hs (Primrec.const 1)
  exact (Primrec.ite condition hb (Primrec.const 0)).to₂

/-- The test-word tile followed by the eight selector ports. -/
def switchCode (word : List (Fin 3)) : TensorCode :=
  denseTensorCode 5 (successorArity (word.length + 7)) (switchIndex word)

theorem switchCode_primrec : Primrec switchCode :=
  denseTensorCode_primrec 5 (successorArity_primrec.comp
    (Primrec.nat_add.comp Primrec.list_length (Primrec.const 7))) switchIndex_primrec

section Group

variable {n m : ℕ} (P : FP n m) [Group.IsPerfect P.Group]
  (hn : ∀ i, TwoLetters.displayed P i ≠ 1) (hi : Function.Injective (TwoLetters.displayed P))

/-- The words of the background tiles, including the inverses used for capping. -/
noncomputable def backgroundWords : List (List (Fin 3)) :=
  (List.ofFn (cappingString P hn hi)).flatMap fun word => [word, inverseString word]

theorem backgroundWords_ne_nil {word : List (Fin 3)} (h : word ∈ backgroundWords P hn hi) : word ≠ [] := by
  obtain ⟨u, hu, hword⟩ := List.mem_flatMap.mp h
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hu
  simp at hword
  rcases hword with rfl | rfl
  · exact cappingString_ne_nil P hn hi i
  · simpa [inverseString] using cappingString_ne_nil P hn hi i

theorem backgroundWords_neutral {word : List (Fin 3)} (h : word ∈ backgroundWords P hn hi) :
    eval (degreeAlphabet P hn hi) (TwoLetters.unsigned word) = 1 := by
  obtain ⟨u, hu, hword⟩ := List.mem_flatMap.mp h
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hu
  simp at hword
  rcases hword with rfl | rfl
  · exact cappingString_value P hn hi i
  · rw [read_inverseString, cappingString_value, inv_one]

/-- The fixed background constraints in the setting's dense code. -/
noncomputable def background : SetCode := ((backgroundWords P hn hi).map tileCode, [])

/-- The varying switch in the setting's dense code. -/
noncomputable def switch (w : Word n) : TensorCode := switchCode (testString P hn hi w)

theorem switch_computable : Computable (switch P hn hi) :=
  switchCode_primrec.to_comp.comp (testString_computable P hn hi)

end Group

private theorem radix_tail {k : ℕ} (state : Fin (k + 1) → Fin 5) :
    (finFunctionFinEquiv state).val / 5 = (finFunctionFinEquiv (state ∘ Fin.succ)).val := by
  have split : (finFunctionFinEquiv state).val = (state 0).val +
      5 * (finFunctionFinEquiv (state ∘ Fin.succ)).val := by
    rw [finFunctionFinEquiv_apply, Fin.sum_univ_succ, finFunctionFinEquiv_apply]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ', Function.comp_apply,
      Finset.mul_sum, mul_left_comm]
  rw [split, Nat.add_mul_div_left _ _ (by decide : 0 < 5), Nat.div_eq_of_lt (state 0).isLt, zero_add]

namespace Alphabet

variable {Γ : Type} [Group Γ] (A : Alphabet Γ)
  (ω : Qbar) (hω : IsPrimitiveRoot ω 3)

/-- The unscaled Fourier tile written by a word of active letters. -/
noncomputable def wordTile (word : List (Fin 3)) : Signature Qbar 5 :=
  (A.lettering ω hω).tile (fun i => activeLetter (word.get i))

private theorem fold_tileEntry_value (word : List (Fin 3)) (state : Fin word.length → Fin 5) (u : Entry) :
    entryValue ω ((word.foldl tileStep ((finFunctionFinEquiv state).val, u)).2) =
      entryValue ω u * (A.wordTile ω hω word).table state := by
  induction word generalizing u with
  | nil => simp [wordTile, Lettering.tile]
  | cons a word ih =>
    rw [List.foldl_cons]
    change entryValue ω ((word.foldl tileStep ((finFunctionFinEquiv state).val / 5,
      entryMul u (letterEntry a (radixDigit 5 (finFunctionFinEquiv state).val (0 : Fin (word.length + 1)).val)))).2) = _
    rw [radix_tail state, radixDigit_finFunctionFinEquiv state, ih, entryValue_mul ω hω,
      letterEntry_value A ω hω]
    simp [wordTile, Lettering.tile, Fin.prod_univ_succ, mul_assoc]

theorem tileEntry_value (word : List (Fin 3)) (state : Fin word.length → Fin 5) :
    entryValue ω (tileEntry word (finFunctionFinEquiv state).val) = (A.wordTile ω hω word).table state := by
  simpa [tileEntry, entryOne, entryValue] using fold_tileEntry_value A ω hω word state entryOne

/-- A nonempty background entry decodes to exactly its Fourier tile. -/
theorem tensor_tileCode (word : List (Fin 3)) (hne : word ≠ []) :
    (cspSetting ω).tensor (tileCode word) = A.wordTile ω hω word := by
  cases word with
  | nil => exact (hne rfl).elim
  | cons a word =>
    apply congrArg (Signature.mk (word.length + 1))
    funext state
    change Fin (word.length + 1) → Fin 5 at state
    calc
      _ = (cspSetting ω).entries.getD (entryIndex (tileEntry (a :: word) (finFunctionFinEquiv state).val)) 0 :=
        (cspSetting ω).tensor_denseTensorCode_table (successorArity word.length) _ state
      _ = _ := (entryIndex_value ω _).trans (tileEntry_value A ω hω (a :: word) state)

private theorem selectorIndex_of_state (x : Fin 8 → Fin 5) :
    selectorIndex (finFunctionFinEquiv x).val = Fourier.selectorEntry (m := 2) (n := 3) x := by
  unfold selectorIndex
  have hr : (⟨(finFunctionFinEquiv x).val % (5 ^ 8), by omega⟩ : Fin (5 ^ 8)) = finFunctionFinEquiv x :=
    Fin.ext (Nat.mod_eq_of_lt (finFunctionFinEquiv x).isLt)
  rw [hr, Equiv.symm_apply_apply]

/-- The switch tensor is the Fourier test tile followed by the selector. -/
noncomputable def tileSelector (word : List (Fin 3)) : Signature Qbar 5 where
  arity := word.length + 8
  table := fun state => (A.wordTile ω hω word).table (state ∘ Fin.castAdd 8) *
    (Fourier.selector 2 3).table (state ∘ Fin.natAdd word.length)

/-- The switch code decodes to the exact product tensor. -/
theorem tensor_switchCode (word : List (Fin 3)) :
    (cspSetting ω).tensor (switchCode word) = A.tileSelector ω hω word := by
  apply congrArg (Signature.mk (word.length + 8))
  funext state
  change (Fin (word.length + 8) → Fin 5) at state
  refine ((cspSetting ω).tensor_denseTensorCode_table (successorArity (word.length + 7))
    (switchIndex word) state).trans ?_
  let frontState := state ∘ Fin.castAdd 8
  let rearState := state ∘ Fin.natAdd word.length
  change (cspSetting ω).entries.getD (switchIndex word (@finFunctionFinEquiv 5 (word.length + 8) state).val) 0 =
    (A.wordTile ω hω word).table frontState * (Fourier.selector 2 3).table rearState
  have radix := radixIndex_add state
  have pos : 0 < 5 ^ word.length := Nat.pow_pos (by decide)
  have mod : (finFunctionFinEquiv state).val % (5 ^ word.length) = (finFunctionFinEquiv frontState).val := by
    rw [radix, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (finFunctionFinEquiv frontState).isLt]
  have div : (finFunctionFinEquiv state).val / (5 ^ word.length) = (finFunctionFinEquiv rearState).val := by
    rw [radix, Nat.add_mul_div_left _ _ pos, Nat.div_eq_of_lt (finFunctionFinEquiv frontState).isLt, zero_add]
  rw [switchIndex, div, mod, selectorIndex_of_state]
  change _ = (A.wordTile ω hω word).table frontState *
    (Fourier.selectorEntry (m := 2) (n := 3) rearState : Qbar)
  unfold Fourier.selectorEntry
  split
  · rw [ite_eq_left rfl, entryIndex_value, tileEntry_value A ω hω word frontState]
    simp
  · simp [cspSetting]

end Alphabet

section Group

variable {n m : ℕ} (P : FP n m) [Group.IsPerfect P.Group]
  (hn : ∀ i, TwoLetters.displayed P i ≠ 1) (hi : Function.Injective (TwoLetters.displayed P))
  (ω : Qbar) (hω : IsPrimitiveRoot ω 3)

noncomputable def wordTile (word : List (Fin 3)) : Signature Qbar 5 :=
  (originalAlphabet P hn hi).wordTile ω hω word

theorem tensor_tileCode (word : List (Fin 3)) (hne : word ≠ []) :
    (cspSetting ω).tensor (tileCode word) = wordTile P hn hi ω hω word :=
  (originalAlphabet P hn hi).tensor_tileCode ω hω word hne

noncomputable def tileSelector (word : List (Fin 3)) : Signature Qbar 5 :=
  (originalAlphabet P hn hi).tileSelector ω hω word

theorem tensor_switchCode (word : List (Fin 3)) :
    (cspSetting ω).tensor (switchCode word) = tileSelector P hn hi ω hω word :=
  (originalAlphabet P hn hi).tensor_switchCode ω hω word

/-- All the background constraints are unscaled Fourier tiles. -/
theorem background_left : ((cspSetting ω).palette (background P hn hi)).left =
    (backgroundWords P hn hi).map (wordTile P hn hi ω hω) := by
  change ((backgroundWords P hn hi).map tileCode).map (cspSetting ω).tensor = _
  rw [List.map_map]
  exact List.map_congr_left fun word hw => tensor_tileCode P hn hi ω hω word (backgroundWords_ne_nil P hn hi hw)

theorem tensor_switch (w : Word n) : (cspSetting ω).tensor (switch P hn hi w) =
    tileSelector P hn hi ω hω (testString P hn hi w) :=
  tensor_switchCode P hn hi ω hω _

/-- The full constraint list starts with the switch and then lists the background tiles. -/
theorem family_left (w : Word n) : ((cspSetting ω).family (background P hn hi) (switch P hn hi w)).left =
    tileSelector P hn hi ω hω (testString P hn hi w) ::
      (backgroundWords P hn hi).map (wordTile P hn hi ω hω) := by
  change (cspSetting ω).tensor (switch P hn hi w) :: ((cspSetting ω).palette (background P hn hi)).left = _
  rw [tensor_switch P hn hi ω hω, background_left P hn hi ω hω]
  rfl

theorem family_tame (w : Word n) :
    (cspLettering P hn hi ω hω).Tame ((cspSetting ω).family (background P hn hi) (switch P hn hi w)) :=
  Fourier.lettering_tame (-1) ω negOneRoot hω _ _ _ rfl rfl

/-- Capping and inverse capping tiles always read the identity. -/
theorem background_reads_trivially {S : Signature Qbar 5}
    (hS : S ∈ ((cspSetting ω).palette (background P hn hi)).left) :
    (cspLettering P hn hi ω hω).ConstraintReadsTrivially S := by
  rw [background_left P hn hi ω hω] at hS
  obtain ⟨word, hw, rfl⟩ := List.mem_map.mp hS
  intro letters supported
  change (Fin word.length → Fin 5) at letters
  have hcoef := (cspLettering P hn hi ω hω).coefficient_tile (fun i => activeLetter (word.get i)) letters
  have same : (fun i => activeLetter (word.get i)) = letters := by
    by_contra h
    exact supported (hcoef.trans (ite_eq_right h))
  change (cspLettering P hn hi ω hω).constraintReading (n := word.length) letters = 1
  rw [← same, reading_activeString]
  exact backgroundWords_neutral P hn hi hw

end Group

end Undec.FiveValues
