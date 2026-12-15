module

public import Undec.Group.HNN.ThreeInvolutionGroup
public import Undec.Group.HNN.TwoLetterTestCode

/-! Literal words for the presentation on the three involutions. -/

@[expose] public section

namespace Undec.ThreeInvolutions

open SmallPresentationStatements (FP Word)
open SmallPresentationStatements.Word (gen inverse power conjugate subst eval map_eval)
open SmallPresentationStatements.Conversion (presentationHom)
open TwoLetters (unsigned eval_unsigned eval_unsigned_map_fst Involutions u₀ u₁ u₂ turn)
open HNNExtension (of t)

variable {n m : ℕ} {K : Type*} [Group K]

def stableCode : Word 3 := gen 0 ++ gen 1

def middleCode : Word 3 := gen 1 ++ gen 2

def firstCode : Word 3 := conjugate middleCode (inverse stableCode)

def lastCode : Word 3 := conjugate middleCode stableCode

def stemCode (j : Fin n) : Word 3 :=
  lastCode ++ power (firstCode ++ middleCode) (j.val + 1) ++ lastCode ++
    power (firstCode ++ middleCode) (j.val + 2) ++ lastCode

def padCode (j : Fin n) : Word 3 := power (lastCode ++ firstCode) (j.val + 6)

/-- The displayed word for the `j`th generator of the original base group. -/
def generatorCode (j : Fin n) : Word 3 := conjugate (stemCode j) stableCode ++ inverse (padCode j)

/-- The three squares, the square of `t₁t₂`, and the substituted base relators.
The neutral square appended to the last rows keeps every capping word nonempty. -/
def presentation (P : FP n m) : FP 3 (m + 4) where
  relator := Fin.cases (power (gen 0) 2)
    (Fin.cases (power (gen 1) 2)
      (Fin.cases (power (gen 2) 2)
        (Fin.cases (power middleCode 2)
          (fun j => unsigned ((subst generatorCode (P.relator j)).map Prod.fst) ++ power (gen 1) 2))))

/-- The nonempty words in the self-dual alphabet for capping. -/
def cappingString (P : FP n m) (i : Fin (m + 4)) : List (Fin 3) :=
  ((presentation P).relator i).map Prod.fst

theorem cappingString_ne_nil (P : FP n m) (i : Fin (m + 4)) : cappingString P i ≠ [] := by
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => Fin.cases ?_ ?_ i) i) i) i
  · change [0, 0] ≠ ([] : List (Fin 3))
    simp
  · change [1, 1] ≠ ([] : List (Fin 3))
    simp
  · change [2, 2] ≠ ([] : List (Fin 3))
    simp
  · change [1, 2, 1, 2] ≠ ([] : List (Fin 3))
    simp
  · intro j
    change List.map Prod.fst (unsigned ((subst generatorCode (P.relator j)).map Prod.fst) ++
      power (gen 1) 2) ≠ []
    simp [power, gen]

theorem cappingString_unsigned (P : FP n m) (i : Fin (m + 4)) :
    unsigned (cappingString P i) = (presentation P).relator i := by
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => Fin.cases ?_ ?_ i) i) i) i
  · rfl
  · rfl
  · rfl
  · rfl
  · intro j
    change unsigned (List.map Prod.fst (unsigned ((subst generatorCode (P.relator j)).map Prod.fst) ++
      power (gen 1) 2)) = unsigned ((subst generatorCode (P.relator j)).map Prod.fst) ++
        power (gen 1) 2
    simp [unsigned, power, gen, List.map_map, Function.comp_def]

private theorem eval_stemCode (l : Fin 3 → K) (f : Involutions →* K)
    (h₀ : eval l firstCode = f u₀) (h₁ : eval l middleCode = f u₁) (h₂ : eval l lastCode = f u₂)
    (j : Fin n) : eval l (stemCode j) = f (Stems.stem turn j) := by
  rw [TwoLetters.stem_eq_nat]
  simp [stemCode, h₀, h₁, h₂, mul_assoc]

private theorem eval_padCode (l : Fin 3 → K) (f : Involutions →* K)
    (h₀ : eval l firstCode = f u₀) (h₂ : eval l lastCode = f u₂)
    (j : Fin n) : eval l (padCode j) = f (symmetricPad j) := by
  simp [padCode, symmetricPad, h₀, h₂]

abbrev PresentationData (P : FP n m) (hn : ∀ i, TwoLetters.displayed P i ≠ 1)
    (hi : Function.Injective (TwoLetters.displayed P)) : Data P.Group n :=
  ⟨TwoLetters.displayed P, hn, hi⟩

noncomputable section

variable (P : FP n m) (hn : ∀ i, TwoLetters.displayed P i ≠ 1)
  (hi : Function.Injective (TwoLetters.displayed P))

local notation "d" => PresentationData P hn hi

@[simp] theorem stableCode_letters : eval (letters d) stableCode = inclusion d (stable d) := by
  simp [stableCode, mul_assoc]

@[simp] theorem middleCode_letters : eval (letters d) middleCode = inclusion d (middle d) := by
  simp [middleCode, ← mul_assoc]

theorem eval_generatorCode_ambient (j : Fin n) :
    eval (letters d) (generatorCode j) = inclusion d (firstEmbedding d (TwoLetters.displayed P j)) := by
  let f : Involutions →* Ambient d := (inclusion d).comp (of.comp involutionsBase)
  have h₀ : eval (letters d) firstCode = f u₀ := by
    simp only [firstCode, SmallPresentationStatements.Word.eval_conjugate,
      SmallPresentationStatements.Word.eval_inverse, stableCode_letters, middleCode_letters,
      inv_inv, ← map_inv, ← map_mul]
    exact congrArg (inclusion d) (u₀_eq d).symm
  have h₁ : eval (letters d) middleCode = f u₁ := middleCode_letters P hn hi
  have h₂ : eval (letters d) lastCode = f u₂ := by
    simp only [lastCode, SmallPresentationStatements.Word.eval_conjugate, stableCode_letters,
      middleCode_letters, ← map_inv, ← map_mul]
    exact congrArg (inclusion d) (conjugate_u₁ d)
  simp only [generatorCode, SmallPresentationStatements.Word.eval_append,
    SmallPresentationStatements.Word.eval_conjugate, SmallPresentationStatements.Word.eval_inverse,
    stableCode_letters, eval_stemCode _ _ h₀ h₁ h₂, eval_padCode _ _ h₀ h₂]
  change (inclusion d (stable d))⁻¹ * inclusion d (of (involutionsBase (Stems.stem turn j))) *
    inclusion d (stable d) * (inclusion d (of (involutionsBase (symmetricPad j))))⁻¹ = _
  simp only [← map_inv, ← map_mul]
  exact congrArg (inclusion d) (generator_first_eq d j).symm

private theorem rows_hold (i : Fin (m + 4)) : eval (letters d) ((presentation P).relator i) = 1 := by
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => Fin.cases ?_ ?_ i) i) i) i
  · change eval (letters d) (power (gen 0) 2) = 1
    rw [SmallPresentationStatements.Word.eval_power, SmallPresentationStatements.Word.eval_gen, letters_square]
  · change eval (letters d) (power (gen 1) 2) = 1
    rw [SmallPresentationStatements.Word.eval_power, SmallPresentationStatements.Word.eval_gen, letters_square]
  · change eval (letters d) (power (gen 2) 2) = 1
    rw [SmallPresentationStatements.Word.eval_power, SmallPresentationStatements.Word.eval_gen, letters_square]
  · change eval (letters d) (power middleCode 2) = 1
    simpa [middleCode] using letters_one_mul_two_square d
  · intro j
    change eval (letters d) (unsigned ((subst generatorCode (P.relator j)).map Prod.fst) ++ power (gen 1) 2) = 1
    rw [SmallPresentationStatements.Word.eval_append, eval_unsigned_map_fst _ (letters_square d),
      SmallPresentationStatements.Word.eval_power, SmallPresentationStatements.Word.eval_gen,
      letters_square, mul_one, SmallPresentationStatements.Word.eval_subst]
    simp only [eval_generatorCode_ambient]
    rw [← map_eval, ← map_eval]
    change inclusion d (firstEmbedding d (eval (PresentedGroup.of (rels := P.relSet)) (P.relator j))) = 1
    rw [P.eval_relator, map_one, map_one]

/-- The generators of the presentation evaluate to the three involutions of the semidirect product. -/
def intoAmbient : (presentation P).Group →* Ambient d :=
  presentationHom (presentation P) (letters d) (by exact rows_hold P hn hi)

@[simp] theorem intoAmbient_of (i : Fin 3) : intoAmbient P hn hi (PresentedGroup.of i) = letters d i := by
  simp [intoAmbient]

private abbrev Presented := (presentation P).Group

private def pLetter : Fin 3 → Presented P := PresentedGroup.of

private theorem pLetter_square (i : Fin 3) : pLetter P i ^ 2 = 1 := by
  fin_cases i
  · have h := (presentation P).eval_relator 0
    change eval (pLetter P) (power (gen 0) 2) = 1 at h
    simpa using h
  · have h := (presentation P).eval_relator 1
    change eval (pLetter P) (power (gen 1) 2) = 1 at h
    simpa using h
  · have h := (presentation P).eval_relator 2
    change eval (pLetter P) (power (gen 2) 2) = 1 at h
    simpa using h

@[simp] private theorem pLetter_mul_self (i : Fin 3) : pLetter P i * pLetter P i = 1 := by
  simpa [pow_two] using pLetter_square P i

@[simp] private theorem pLetter_inv (i : Fin 3) : (pLetter P i)⁻¹ = pLetter P i :=
  inv_eq_of_mul_eq_one_right (pLetter_mul_self P i)

private def pA : Presented P := pLetter P 0 * pLetter P 1

private def pU : Presented P := pLetter P 1 * pLetter P 2

private def pI : Presented P := pLetter P 1

private def pFirst : Presented P := pA P * pU P * (pA P)⁻¹

private def pLast : Presented P := (pA P)⁻¹ * pU P * pA P

private theorem pU_mul_self : pU P * pU P = 1 := by
  have h := (presentation P).eval_relator 3
  change eval (pLetter P) (power middleCode 2) = 1 at h
  simpa [middleCode, pU, pow_two] using h

private theorem pFirst_mul_self : pFirst P * pFirst P = 1 := by
  calc
    _ = pA P * (pU P * pU P) * (pA P)⁻¹ := by unfold pFirst; group
    _ = _ := by simp [pU_mul_self]

private theorem pLast_mul_self : pLast P * pLast P = 1 := by
  calc
    _ = (pA P)⁻¹ * (pU P * pU P) * pA P := by unfold pLast; group
    _ = _ := by simp [pU_mul_self]

@[simp] private theorem eval_stableCode_pLetter : eval (pLetter P) stableCode = pA P := by simp [stableCode, pA]

@[simp] private theorem eval_middleCode_pLetter : eval (pLetter P) middleCode = pU P := by simp [middleCode, pU]

@[simp] private theorem eval_firstCode_pLetter : eval (pLetter P) firstCode = pFirst P := by
  simp [firstCode, pFirst]

@[simp] private theorem eval_lastCode_pLetter : eval (pLetter P) lastCode = pLast P := by simp [lastCode, pLast]

private def pConj : MulAut (Presented P) := MulAut.conj (pI P)

@[simp] private theorem conjugate_pA : pConj P (pA P) = (pA P)⁻¹ := by
  simp only [pConj, pI, pA, MulAut.conj_apply, pLetter_inv, mul_inv_rev]
  calc
    _ = pLetter P 1 * pLetter P 0 * (pLetter P 1 * pLetter P 1) := by group
    _ = _ := by simp

@[simp] private theorem conjugate_pU : pConj P (pU P) = pU P := by
  calc
    _ = pLetter P 2 * pLetter P 1 := by
      simp [pConj, pI, pU, ← mul_assoc]
    _ = (pU P)⁻¹ := by simp [pU, mul_inv_rev]
    _ = _ := inv_eq_of_mul_eq_one_right (pU_mul_self P)

@[simp] private theorem conjugate_pFirst : pConj P (pFirst P) = pLast P := by
  simp [pFirst, pLast]

@[simp] private theorem conjugate_pLast : pConj P (pLast P) = pFirst P := by
  simp [pFirst, pLast]

@[simp] private theorem pConj_pConj (x : Presented P) : pConj P (pConj P x) = x := by
  have h (x : Presented P) : pLetter P 1 * (pLetter P 1 * x) = x := by simp [← mul_assoc]
  simp only [pConj, pI, MulAut.conj_apply, pLetter_inv, mul_assoc, h,
    pLetter_mul_self, mul_one]

private def backInvolutions : Involutions →* Presented P :=
  TwoLetters.involutionsHom (pFirst P) (pU P) (pLast P)
    (pFirst_mul_self P) (pU_mul_self P) (pLast_mul_self P)

@[simp] private theorem backInvolutions_u₀ : backInvolutions P u₀ = pFirst P := by simp [backInvolutions]

@[simp] private theorem backInvolutions_u₁ : backInvolutions P u₁ = pU P := by simp [backInvolutions]

@[simp] private theorem backInvolutions_u₂ : backInvolutions P u₂ = pLast P := by simp [backInvolutions]

private theorem backInvolutions_flip (x : Involutions) :
    backInvolutions P (TwoLetters.swapOuter x) = pConj P (backInvolutions P x) := by
  have h : (backInvolutions P).comp TwoLetters.swapOuter = (pConj P).toMonoidHom.comp (backInvolutions P) := by
    apply BinaryCoproduct.hom_ext
    · apply BinaryCoproduct.hom_ext
      · apply TwoLetters.hom_ext_marker
        change backInvolutions P (TwoLetters.swapOuter u₀) = pConj P (backInvolutions P u₀)
        simp
      · apply TwoLetters.hom_ext_marker
        change backInvolutions P (TwoLetters.swapOuter u₁) = pConj P (backInvolutions P u₁)
        simp
    · apply TwoLetters.hom_ext_marker
      change backInvolutions P (TwoLetters.swapOuter u₂) = pConj P (backInvolutions P u₂)
      simp
  exact DFunLike.congr_fun h x

private def backOriginal : P.Group →* Presented P :=
  presentationHom P (fun j => eval (pLetter P) (generatorCode j)) (by
    intro j
    rw [← SmallPresentationStatements.Word.eval_subst]
    have h := (presentation P).eval_relator j.succ.succ.succ.succ
    change eval (pLetter P) (unsigned ((subst generatorCode (P.relator j)).map Prod.fst) ++ power (gen 1) 2) = 1 at h
    rw [SmallPresentationStatements.Word.eval_append, eval_unsigned_map_fst _ (pLetter_square P),
      SmallPresentationStatements.Word.eval_power, SmallPresentationStatements.Word.eval_gen,
      pLetter_square, mul_one] at h
    exact h)

private def backBase : Base P.Group →* Presented P :=
  BinaryCoproduct.lift (backOriginal P)
    (BinaryCoproduct.lift ((pConj P).toMonoidHom.comp (backOriginal P)) (backInvolutions P))

@[simp] private theorem backBase_first (g : P.Group) : backBase P (firstCopy g) = backOriginal P g := by
  simp [backBase, firstCopy]

@[simp] private theorem backBase_second (g : P.Group) :
    backBase P (secondCopy g) = pConj P (backOriginal P g) := by simp [backBase, secondCopy]

@[simp] private theorem backBase_involutions (g : Involutions) :
    backBase P (involutionsBase g) = backInvolutions P g := by simp [backBase, involutionsBase]

private theorem backBase_flip (g : Base P.Group) : backBase P (baseFlip g) = pConj P (backBase P g) := by
  have he : (backBase P).comp baseFlip = (pConj P).toMonoidHom.comp (backBase P) := by
    apply BinaryCoproduct.hom_ext
    · apply MonoidHom.ext
      intro g
      change backBase P (baseFlip (firstCopy g)) = pConj P (backBase P (firstCopy g))
      simp
    · apply BinaryCoproduct.hom_ext
      · apply MonoidHom.ext
        intro g
        change backBase P (baseFlip (secondCopy g)) = pConj P (backBase P (secondCopy g))
        simp
      · apply MonoidHom.ext
        intro g
        change backBase P (baseFlip (involutionsBase g)) = pConj P (backBase P (involutionsBase g))
        simp [backInvolutions_flip]
  exact DFunLike.congr_fun he g

private theorem back_stem_relation (j : Fin n) :
    (pA P)⁻¹ * backBase P (involutionsBase (Stems.stem turn j)) * pA P =
      backBase P (firstCopy (TwoLetters.displayed P j) * involutionsBase (symmetricPad j)) := by
  have h₀ : eval (pLetter P) firstCode = backInvolutions P u₀ := by simp
  have h₁ : eval (pLetter P) middleCode = backInvolutions P u₁ := by simp
  have h₂ : eval (pLetter P) lastCode = backInvolutions P u₂ := by simp
  simp only [map_mul, backBase_first, backBase_involutions, ← eval_stemCode _ _ h₀ h₁ h₂,
    ← eval_padCode _ _ h₀ h₂]
  rw [show backOriginal P (TwoLetters.displayed P j) = eval (pLetter P) (generatorCode j) from
    SmallPresentationStatements.Conversion.presentationHom_of ..]
  simp [generatorCode]

private theorem back_pad_relation (j : Fin n) :
    (pA P)⁻¹ * backBase P (secondCopy (TwoLetters.displayed P j) * involutionsBase ((symmetricPad j)⁻¹)) * pA P =
      backBase P (involutionsBase (TwoLetters.swapOuter (Stems.stem turn j))) := by
  have h := congrArg (pConj P) (back_stem_relation P j)
  simp only [map_mul, map_inv, conjugate_pA, inv_inv, ← backBase_flip,
    baseFlip_involutionsBase, baseFlip_firstCopy, swapOuter_symmetricPad] at h
  simp only [map_mul, map_inv]
  rw [← h]
  group

private def backExtension : Extension d →* Presented P :=
  HNNExtension.lift (backBase P) (pA P)⁻¹ (by
    apply lift_compatible d (backBase P) (pA P)
    · simp only [backBase_involutions, backInvolutions_u₀, backInvolutions_u₁, pFirst]
      group
    · simp [pLast]
    · exact back_stem_relation P
    · exact back_pad_relation P)

private def backReflection : Stems.C₂ →* Presented P := TwoLetters.involutionHom (pI P) (pLetter_mul_self P 1)

private theorem back_conjugation (c : Stems.C₂) :
    (backExtension P hn hi).comp (action d c).toMonoidHom =
      (MulAut.conj (backReflection P c)).toMonoidHom.comp (backExtension P hn hi) := by
  obtain rfl | rfl := TwoLetters.c₂_eq_one_or_marker c
  · apply MonoidHom.ext
    intro x
    simp
  · rw [action_marker]
    have hr : backReflection P Stems.marker = pI P := TwoLetters.involutionHom_marker ..
    rw [hr]
    apply HNNExtension.hom_ext
    · apply MonoidHom.ext
      intro x
      change backExtension P hn hi (flip d (of x)) = pConj P (backExtension P hn hi (of x))
      simp only [flip, HNN.ReversingData.extension_apply, HNN.ReversingData.extensionHom_of,
        backExtension, HNNExtension.lift_of]
      exact backBase_flip P x
    · change backExtension P hn hi (flip d t) = pConj P (backExtension P hn hi t)
      simp [flip, backExtension]

/-- Reconstruct the symmetric extension and its reflection in the presented group. -/
@[no_expose] def fromAmbient : Ambient d →* (presentation P).Group :=
  SemidirectProduct.lift (backExtension P hn hi) (backReflection P) (back_conjugation P hn hi)

@[simp] private theorem fromAmbient_stable : fromAmbient P hn hi (inclusion d (stable d)) = pA P := by
  simp [fromAmbient, inclusion, backExtension, stable]

@[simp] private theorem fromAmbient_middle : fromAmbient P hn hi (inclusion d (middle d)) = pU P := by
  simp [fromAmbient, inclusion, backExtension, middle]

@[simp] private theorem fromAmbient_reflection : fromAmbient P hn hi (reflection d) = pI P := by
  rw [fromAmbient, reflection, SemidirectProduct.lift_inr]
  exact TwoLetters.involutionHom_marker _ _

@[simp] theorem fromAmbient_letters (i : Fin 3) :
    fromAmbient P hn hi (letters d i) = PresentedGroup.of i := by
  fin_cases i
  · change fromAmbient P hn hi (inclusion d (stable d) * reflection d) = pLetter P 0
    simp [pA, pI, mul_assoc]
  · exact fromAmbient_reflection P hn hi
  · change fromAmbient P hn hi (reflection d * inclusion d (middle d)) = pLetter P 2
    simp [pU, pI, ← mul_assoc]

private theorem comp_forward : (fromAmbient P hn hi).comp (intoAmbient P hn hi) = MonoidHom.id _ := by
  apply PresentedGroup.ext
  intro i
  simp only [MonoidHom.comp_apply, intoAmbient_of, fromAmbient_letters, MonoidHom.id_apply]

private theorem comp_backward : (intoAmbient P hn hi).comp (fromAmbient P hn hi) = MonoidHom.id _ := by
  apply MonoidHom.eq_of_eqOn_dense (letters_generate d (PresentedGroup.closure_range_of P.relSet))
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  have h (i : Fin 3) : intoAmbient P hn hi (fromAmbient P hn hi (letters d i)) = letters d i := by
    rw [fromAmbient_letters]
    exact intoAmbient_of P hn hi i
  rcases hx with rfl | rfl | rfl
  · exact h 0
  · exact h 1
  · exact h 2

/-- The presentation on three involutions gives the semidirect product of Section 7.3. -/
def presentationEquiv : (presentation P).Group ≃* Ambient d :=
  { intoAmbient P hn hi with
    toFun := intoAmbient P hn hi
    invFun := fromAmbient P hn hi
    left_inv := by exact DFunLike.congr_fun (comp_forward P hn hi)
    right_inv := by exact DFunLike.congr_fun (comp_backward P hn hi) }

end

end Undec.ThreeInvolutions
