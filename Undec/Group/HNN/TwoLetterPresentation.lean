module

public import Undec.Group.HNN.TwoLetterGroup
public import SmallPresentation.ConversionCentral

/-! Eliminating the auxiliary involutions and base generators in the two-letter extension. -/

@[expose] public section

namespace Undec.TwoLetters

open SmallPresentationStatements (FP Word)
open SmallPresentationStatements.Word (gen inverse power conjugate subst eval map_eval)
open SmallPresentationStatements.Conversion (presentationHom)
open HNNExtension (of)
open BinaryCoproduct (left right)

variable {n m : ℕ} {K : Type*} [Group K]

/-- The first auxiliary involution as a word in `a,u₀`. -/
def middleCode : Word 2 := conjugate (gen 1) (gen 0)

/-- The next auxiliary involution as a word in `a,u₀`. -/
def lastCode : Word 2 := conjugate middleCode (gen 0)

def stemCode (j : Fin n) : Word 2 :=
  lastCode ++ power (gen 1 ++ middleCode) (j.val + 1) ++ lastCode ++
    power (gen 1 ++ middleCode) (j.val + 2) ++ lastCode

def padCode (j : Fin n) : Word 2 := gen 1 ++ power (middleCode ++ lastCode) (j.val + 3) ++ gen 1

/-- Replace the `j`th base generator by `a⁻¹ eⱼ a pⱼ⁻¹`. -/
def generatorCode (j : Fin n) : Word 2 := conjugate (stemCode j) (gen 0) ++ inverse (padCode j)

/-- The relator `u₀²`, followed by the substituted relators of the base group. -/
def presentation (P : FP n m) : FP 2 (m + 1) where
  relator := Fin.cases (power (gen 1) 2) (fun i => subst generatorCode (P.relator i))

private theorem eval_stemCode (f : Involutions →* K) (a u : K)
    (h₀ : f u₀ = u) (h₁ : f u₁ = a⁻¹ * u * a) (h₂ : f u₂ = a⁻¹ * (a⁻¹ * u * a) * a)
    (j : Fin n) : eval ![a, u] (stemCode j) = f (Stems.stem turn j) := by
  rw [stem_eq_nat]
  simp [stemCode, middleCode, lastCode, h₀, h₁, h₂, mul_assoc]

private theorem eval_padCode (f : Involutions →* K) (a u : K)
    (h₀ : f u₀ = u) (h₁ : f u₁ = a⁻¹ * u * a) (h₂ : f u₂ = a⁻¹ * (a⁻¹ * u * a) * a)
    (j : Fin n) : eval ![a, u] (padCode j) = f (pad j) := by
  rw [pad_eq_nat]
  simp [padCode, middleCode, lastCode, h₀, h₁, h₂, mul_assoc]

def displayed (P : FP n m) : Fin n → P.Group := PresentedGroup.of

abbrev PresentationData (P : FP n m) (hn : ∀ i, displayed P i ≠ 1)
    (hi : Function.Injective (displayed P)) := padData (displayed P) hn hi

noncomputable section

variable (P : FP n m) (hn : ∀ i, displayed P i ≠ 1) (hi : Function.Injective (displayed P))

local notation "d" => PresentationData P hn hi

theorem eval_generatorCode_extension (j : Fin n) :
    eval ![stable d, involution d] (generatorCode j) = baseEmbedding d (displayed P j) := by
  let f : Involutions →* Extension d := of.comp right
  have h₀ : f u₀ = involution d := rfl
  have h₁ : f u₁ = (stable d)⁻¹ * involution d * stable d := u₁_eq_conjugate d
  have h₂ : f u₂ = (stable d)⁻¹ * ((stable d)⁻¹ * involution d * stable d) * stable d := by
    exact (u₂_eq_conjugate d).trans (by rw [← h₁]; rfl)
  simp only [generatorCode, SmallPresentationStatements.Word.eval_append,
    SmallPresentationStatements.Word.eval_conjugate, SmallPresentationStatements.Word.eval_gen,
    SmallPresentationStatements.Word.eval_inverse, Matrix.cons_val_zero]
  rw [eval_stemCode f _ _ h₀ h₁ h₂, eval_padCode f _ _ h₀ h₁ h₂]
  exact (generator_eq d j).symm

private theorem rows_hold (i : Fin (m + 1)) :
    eval ![stable d, involution d] ((presentation P).relator i) = 1 := by
  refine Fin.cases ?_ (fun j => ?_) i
  · change eval ![stable d, involution d] (power (gen 1) 2) = 1
    simp [pow_two]
  · change eval ![stable d, involution d] (subst generatorCode (P.relator j)) = 1
    rw [SmallPresentationStatements.Word.eval_subst]
    simp only [eval_generatorCode_extension]
    rw [← map_eval]
    change baseEmbedding d (eval (PresentedGroup.of (rels := P.relSet)) (P.relator j)) = 1
    rw [P.eval_relator, map_one]

/-- Send the two presented generators to the stable letter and the initial involution. -/
def intoExtension : (presentation P).Group →* Extension d :=
  presentationHom (presentation P) ![stable d, involution d] (by exact rows_hold P hn hi)

@[simp] theorem intoExtension_a : intoExtension P hn hi (PresentedGroup.of 0) = stable d := by
  simp [intoExtension]

@[simp] theorem intoExtension_u : intoExtension P hn hi (PresentedGroup.of 1) = involution d := by
  simp [intoExtension]

private def letters (P : FP n m) : Fin 2 → (presentation P).Group := PresentedGroup.of

private def a' (P : FP n m) : (presentation P).Group := letters P 0

private def u' (P : FP n m) : (presentation P).Group := letters P 1

private def mid' (P : FP n m) : (presentation P).Group := (a' P)⁻¹ * u' P * a' P

private def last' (P : FP n m) : (presentation P).Group := (a' P)⁻¹ * mid' P * a' P

private theorem letters_eq (P : FP n m) : letters P = ![a' P, u' P] := by
  funext i
  fin_cases i <;> rfl

private theorem u'_mul_self (P : FP n m) : u' P * u' P = 1 := by
  have h := (presentation P).eval_relator 0
  change eval (letters P) (power (gen 1) 2) = 1 at h
  simpa [u', pow_two] using h

private theorem mid'_mul_self (P : FP n m) : mid' P * mid' P = 1 := by
  calc
    _ = (a' P)⁻¹ * (u' P * u' P) * a' P := by unfold mid'; group
    _ = _ := by simp [u'_mul_self]

private theorem last'_mul_self (P : FP n m) : last' P * last' P = 1 := by
  calc
    _ = (a' P)⁻¹ * (mid' P * mid' P) * a' P := by unfold last'; group
    _ = _ := by simp [mid'_mul_self]

private def backInvolutions (P : FP n m) : Involutions →* (presentation P).Group :=
  involutionsHom (u' P) (mid' P) (last' P) (u'_mul_self P) (mid'_mul_self P) (last'_mul_self P)

private def backOriginal (P : FP n m) : P.Group →* (presentation P).Group :=
  presentationHom P (fun j => eval (letters P) (generatorCode j)) (by
    intro j
    rw [← SmallPresentationStatements.Word.eval_subst]
    exact (presentation P).eval_relator j.succ)

private def backBase (P : FP n m) : Base P.Group →* (presentation P).Group :=
  BinaryCoproduct.lift (backOriginal P) (backInvolutions P)

private theorem back_compatible : ∀ x : positive P.Group n,
    (a' P)⁻¹ * backBase P x = backBase P (associatedIso d x) * (a' P)⁻¹ := by
  apply lift_compatible d (backBase P) (a' P)
  · simp [backBase, backInvolutions, mid']
  · simp [backBase, backInvolutions, last']
  · intro j
    have h₀ : backInvolutions P u₀ = u' P := by simp [backInvolutions]
    have h₁ : backInvolutions P u₁ = (a' P)⁻¹ * u' P * a' P := by simp [backInvolutions, mid']
    have h₂ : backInvolutions P u₂ = (a' P)⁻¹ * ((a' P)⁻¹ * u' P * a' P) * a' P := by
      simp [backInvolutions, last', mid']
    simp only [map_mul, backBase, BinaryCoproduct.lift_right, BinaryCoproduct.lift_left]
    change (a' P)⁻¹ * backInvolutions P (Stems.stem turn j) * a' P =
      backOriginal P (displayed P j) * backInvolutions P (pad j)
    rw [← eval_stemCode _ _ _ h₀ h₁ h₂, ← eval_padCode _ _ _ h₀ h₁ h₂]
    rw [show backOriginal P (displayed P j) = eval (letters P) (generatorCode j) from
      SmallPresentationStatements.Conversion.presentationHom_of .., letters_eq]
    simp [generatorCode]

/-- Reconstruct the HNN extension from the two-generator presentation. -/
@[no_expose] def fromExtension : Extension d →* (presentation P).Group :=
  HNNExtension.lift (backBase P) (a' P)⁻¹ (back_compatible P hn hi)

@[simp] theorem fromExtension_stable : fromExtension P hn hi (stable d) = PresentedGroup.of 0 := by
  simp [fromExtension, stable, a', letters]

@[simp] theorem fromExtension_involution : fromExtension P hn hi (involution d) = PresentedGroup.of 1 := by
  simp [fromExtension, involution, backBase, backInvolutions, u', letters]

private theorem comp_forward : (fromExtension P hn hi).comp (intoExtension P hn hi) = MonoidHom.id _ := by
  apply PresentedGroup.ext
  intro i
  fin_cases i <;> simp

private theorem comp_backward : (intoExtension P hn hi).comp (fromExtension P hn hi) = MonoidHom.id _ := by
  let f := (intoExtension P hn hi).comp (fromExtension P hn hi)
  let S := f.eqLocus (MonoidHom.id _)
  have hs : stable d ∈ S := by change intoExtension P hn hi (fromExtension P hn hi (stable d)) = _; simp
  have hu : involution d ∈ S := by
    change intoExtension P hn hi (fromExtension P hn hi (involution d)) = _
    simp
  have htop := generated_by_stable_involution d (PresentedGroup.closure_range_of P.relSet) S hs hu
  apply MonoidHom.ext
  intro x
  exact show x ∈ S from htop.symm ▸ Subgroup.mem_top x

/-- The presentation on `a,u₀` gives the literal HNN group of Section 7.2. -/
def presentationEquiv : (presentation P).Group ≃* Extension d :=
  { intoExtension P hn hi with
    toFun := intoExtension P hn hi
    invFun := fromExtension P hn hi
    left_inv := by exact DFunLike.congr_fun (comp_forward P hn hi)
    right_inv := by exact DFunLike.congr_fun (comp_backward P hn hi) }

end

end Undec.TwoLetters
