module

public import Undec.Group.HNN.ThreeInvolutionPresentation

/-! The two-generator presentation of the symmetric HNN extension used in reflection. -/

@[expose] public section

namespace Undec.ReflectedHNN

open SmallPresentationStatements (FP Word)
open SmallPresentationStatements.Word (gen inverse power conjugate subst eval map_eval)
open SmallPresentationStatements.Conversion (presentationHom)
open ThreeInvolutions (Data Extension PresentationData stable middle flip firstEmbedding secondEmbedding
  Base firstCopy secondCopy involutionsBase symmetricPad associatedIso)
open TwoLetters (displayed Involutions u₀ u₁ u₂ turn swapOuter)
open HNNExtension (of)

variable {n m : ℕ}

private def firstCode : Word 2 := conjugate (gen 1) (inverse (gen 0))
private def lastCode : Word 2 := conjugate (gen 1) (gen 0)

private def stemCode (j : Fin n) : Word 2 :=
  lastCode ++ power (firstCode ++ gen 1) (j.val + 1) ++ lastCode ++
    power (firstCode ++ gen 1) (j.val + 2) ++ lastCode

private def padCode (j : Fin n) : Word 2 := power (lastCode ++ firstCode) (j.val + 6)

/-- The displayed word for a generator of the first copy of the input group. -/
@[no_expose]
def generatorCode (j : Fin n) : Word 2 :=
  conjugate (stemCode j) (gen 0) ++ inverse (padCode j)

/-- The syntactic symmetry inverts the stable letter and fixes the middle involution. -/
def flipCode (w : Word 2) : Word 2 :=
  w.map fun a => (a.1, if a.1 = 0 then !a.2 else a.2)

theorem eval_flipCode {K : Type*} [Group K] (a u : K) (w : Word 2) :
    eval ![a, u] (flipCode w) = eval ![a⁻¹, u] w := by
  induction w with
  | nil => simp [flipCode]
  | cons x w ih =>
    obtain ⟨i, s⟩ := x
    change eval ![a, u] ((i, if i = 0 then !s else s) :: flipCode w) = _
    rw [SmallPresentationStatements.Word.eval_cons, SmallPresentationStatements.Word.eval_cons, ih]
    fin_cases i <;> cases s <;> simp

/-- The middle involution relation, the base relators, and their images under `flipCode`. -/
def presentation (P : FP n m) : FP 2 (m + m + 1) where
  relator := Fin.cases (power (gen 1) 2)
    (Fin.addCases (fun j => subst generatorCode (P.relator j))
      (fun j => flipCode (subst generatorCode (P.relator j))))

private theorem eval_generator_expr {K : Type*} [Group K]
    (a u : K) (f : Involutions →* K)
    (h₀ : f u₀ = a * u * a⁻¹) (h₁ : f u₁ = u) (h₂ : f u₂ = a⁻¹ * u * a)
    (j : Fin n) :
    eval ![a, u] (generatorCode j) =
      a⁻¹ * f (Stems.stem turn j) * a * (f (symmetricPad j))⁻¹ := by
  have hfirst : eval ![a, u] firstCode = f u₀ := by simp [firstCode, h₀]
  have hlast : eval ![a, u] lastCode = f u₂ := by simp [lastCode, h₂]
  have hstem : eval ![a, u] (stemCode j) = f (Stems.stem turn j) := by
    rw [TwoLetters.stem_eq_nat]
    simp [stemCode, hfirst, hlast, h₁, mul_assoc]
  have hpad : eval ![a, u] (padCode j) = f (symmetricPad j) := by
    simp [padCode, symmetricPad, hfirst, hlast]
  simp [generatorCode, hstem, hpad]

noncomputable section

variable (P : FP n m) (hn : ∀ i, displayed P i ≠ 1) (hi : Function.Injective (displayed P))

local notation "d" => PresentationData P hn hi

theorem eval_generatorCode (j : Fin n) :
    eval ![stable d, middle d] (generatorCode j) = firstEmbedding d (displayed P j) := by
  let f : Involutions →* Extension d := of.comp involutionsBase
  rw [eval_generator_expr _ _ f (ThreeInvolutions.u₀_eq d) rfl
    (ThreeInvolutions.conjugate_u₁ d).symm]
  exact (ThreeInvolutions.generator_first_eq d j).symm

theorem eval_flipCode_extension (w : Word 2) :
    eval ![stable d, middle d] (flipCode w) = flip d (eval ![stable d, middle d] w) := by
  rw [eval_flipCode]
  change _ = (flip d).toMonoidHom (eval ![stable d, middle d] w)
  rw [map_eval]
  congr 1
  funext i
  fin_cases i <;> simp

theorem eval_substitution (w : Word n) :
    eval ![stable d, middle d] (subst generatorCode w) =
      firstEmbedding d (eval (displayed P) w) := by
  rw [SmallPresentationStatements.Word.eval_subst, map_eval]
  simp only [eval_generatorCode]

theorem eval_relator_extension (i : Fin (m + m + 1)) :
    eval ![stable d, middle d] ((presentation P).relator i) = 1 := by
  have hbase (j : Fin m) : eval ![stable d, middle d] (subst generatorCode (P.relator j)) = 1 := by
    rw [eval_substitution]
    exact ((congrArg (firstEmbedding d) (P.eval_relator j))).trans (map_one _)
  refine Fin.cases ?_ (fun i => ?_) i
  · change eval ![stable d, middle d] (power (gen 1) 2) = 1
    simp [pow_two]
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [presentation, Fin.cases_succ, Fin.addCases_left] using hbase j
    · simp only [presentation, Fin.cases_succ, Fin.addCases_right,
        eval_flipCode_extension, hbase, map_one]

/-- Evaluation of the two presented generators in the symmetric extension. -/
def intoExtension : (presentation P).Group →* Extension d :=
  presentationHom (presentation P) ![stable d, middle d] (eval_relator_extension P hn hi)

@[simp] theorem intoExtension_of (i : Fin 2) :
    intoExtension P hn hi (PresentedGroup.of i) = (![stable d, middle d] : Fin 2 → _) i := by
  simp [intoExtension]

private abbrev Presented := (presentation P).Group
private def a : Presented P := PresentedGroup.of 0
private def u : Presented P := PresentedGroup.of 1

private theorem presented_letters : (PresentedGroup.of : Fin 2 → Presented P) = ![a P, u P] := by
  funext i
  fin_cases i <;> rfl

private theorem u_mul_self : u P * u P = 1 := by
  have h := (presentation P).eval_relator 0
  change eval PresentedGroup.of (power (gen 1) 2) = 1 at h
  simpa only [SmallPresentationStatements.Word.eval_power, SmallPresentationStatements.Word.eval_gen,
    pow_two, u] using h

private theorem first_row (j : Fin m) :
    eval ![a P, u P] (subst generatorCode (P.relator j)) = 1 := by
  have h := (presentation P).eval_relator (Fin.castAdd m j).succ
  have hr : (presentation P).relator (Fin.castAdd m j).succ =
      subst generatorCode (P.relator j) := by simp only [presentation, Fin.cases_succ, Fin.addCases_left]
  rw [← presented_letters P]
  exact hr ▸ h

private theorem second_row (j : Fin m) :
    eval ![(a P)⁻¹, u P] (subst generatorCode (P.relator j)) = 1 := by
  have h := (presentation P).eval_relator (Fin.natAdd m j).succ
  have hr : (presentation P).relator (Fin.natAdd m j).succ =
      flipCode (subst generatorCode (P.relator j)) := by
    simp only [presentation, Fin.cases_succ, Fin.addCases_right]
  rw [← eval_flipCode, ← presented_letters P]
  exact hr ▸ h

private def backInvolutions : Involutions →* Presented P :=
  TwoLetters.involutionsHom (a P * u P * (a P)⁻¹) (u P) ((a P)⁻¹ * u P * a P)
    (by
      calc
        _ = a P * (u P * u P) * (a P)⁻¹ := by group
        _ = 1 := by simp [u_mul_self])
    (u_mul_self P)
    (by
      calc
        _ = (a P)⁻¹ * (u P * u P) * a P := by group
        _ = 1 := by simp [u_mul_self])

@[simp] private theorem backInvolutions_u₀ : backInvolutions P u₀ = a P * u P * (a P)⁻¹ := by
  simp [backInvolutions]

@[simp] private theorem backInvolutions_u₁ : backInvolutions P u₁ = u P := by
  simp [backInvolutions]

@[simp] private theorem backInvolutions_u₂ : backInvolutions P u₂ = (a P)⁻¹ * u P * a P := by
  simp [backInvolutions]

private def backFirst : P.Group →* Presented P :=
  presentationHom P (fun j => eval ![a P, u P] (generatorCode j)) (by
    intro j
    rw [← SmallPresentationStatements.Word.eval_subst]
    exact first_row P j)

private def backSecond : P.Group →* Presented P :=
  presentationHom P (fun j => eval ![(a P)⁻¹, u P] (generatorCode j)) (by
    intro j
    rw [← SmallPresentationStatements.Word.eval_subst]
    exact second_row P j)

private def backBase : Base P.Group →* Presented P :=
  BinaryCoproduct.lift (backFirst P) (BinaryCoproduct.lift (backSecond P) (backInvolutions P))

@[simp] private theorem backBase_first (g : P.Group) :
    backBase P (firstCopy g) = backFirst P g := by simp [backBase, firstCopy]

@[simp] private theorem backBase_second (g : P.Group) :
    backBase P (secondCopy g) = backSecond P g := by simp [backBase, secondCopy]

@[simp] private theorem backBase_involutions (g : Involutions) :
    backBase P (involutionsBase g) = backInvolutions P g := by simp [backBase, involutionsBase]

private theorem back_stem_relation (j : Fin n) :
    (a P)⁻¹ * backBase P (involutionsBase (Stems.stem turn j)) * a P =
      backBase P (firstCopy (displayed P j) * involutionsBase (symmetricPad j)) := by
  have he := eval_generator_expr (a P) (u P) (backInvolutions P)
    (backInvolutions_u₀ P) (backInvolutions_u₁ P) (backInvolutions_u₂ P) j
  simp only [map_mul, backBase_involutions, backBase_first]
  rw [show backFirst P (displayed P j) = eval ![a P, u P] (generatorCode j) from
    SmallPresentationStatements.Conversion.presentationHom_of .., he, inv_mul_cancel_right]

private theorem back_pad_relation (j : Fin n) :
    (a P)⁻¹ * backBase P (secondCopy (displayed P j) * involutionsBase ((symmetricPad j)⁻¹)) *
      a P = backBase P (involutionsBase (swapOuter (Stems.stem turn j))) := by
  have he := eval_generator_expr (a P)⁻¹ (u P) ((backInvolutions P).comp swapOuter)
    (by simp) (by simp) (by simp) j
  simp only [MonoidHom.comp_apply, inv_inv, ThreeInvolutions.swapOuter_symmetricPad, map_inv] at he
  simp only [map_mul, backBase_involutions, backBase_second, map_inv]
  rw [show backSecond P (displayed P j) = eval ![(a P)⁻¹, u P] (generatorCode j) from
    SmallPresentationStatements.Conversion.presentationHom_of .., he]
  group

/-- Reconstruct the symmetric extension in the presented group. -/
@[no_expose]
def fromExtension : Extension d →* (presentation P).Group :=
  HNNExtension.lift (backBase P) (a P)⁻¹ (by
    apply ThreeInvolutions.lift_compatible d (backBase P) (a P)
    · simp only [backBase_involutions, backInvolutions_u₀, backInvolutions_u₁]
      group
    · simp
    · exact back_stem_relation P
    · exact back_pad_relation P)

@[simp] theorem fromExtension_stable : fromExtension P hn hi (stable d) = PresentedGroup.of 0 := by
  simp [fromExtension, stable, a]

@[simp] theorem fromExtension_middle : fromExtension P hn hi (middle d) = PresentedGroup.of 1 := by
  simp [fromExtension, middle, u]

private theorem comp_forward : (fromExtension P hn hi).comp (intoExtension P hn hi) = MonoidHom.id _ := by
  apply PresentedGroup.ext
  intro i
  fin_cases i <;> simp

private theorem comp_backward : (intoExtension P hn hi).comp (fromExtension P hn hi) = MonoidHom.id _ := by
  let f := (intoExtension P hn hi).comp (fromExtension P hn hi)
  let S := f.eqLocus (MonoidHom.id _)
  have hs : stable d ∈ S := by
    change intoExtension P hn hi (fromExtension P hn hi (stable d)) = _
    simp
  have hu : middle d ∈ S := by
    change intoExtension P hn hi (fromExtension P hn hi (middle d)) = _
    simp
  have htop := ThreeInvolutions.generated_by_stable_middle d
    (PresentedGroup.closure_range_of P.relSet) S hs hu
  apply MonoidHom.ext
  intro x
  exact show x ∈ S from htop.symm ▸ Subgroup.mem_top x

/-- The simplified presentation of the symmetric extension from the reversal lemma. -/
@[no_expose]
def presentationEquiv : (presentation P).Group ≃* Extension d :=
  { intoExtension P hn hi with
    toFun := intoExtension P hn hi
    invFun := fromExtension P hn hi
    left_inv := by exact DFunLike.congr_fun (comp_forward P hn hi)
    right_inv := by exact DFunLike.congr_fun (comp_backward P hn hi) }

@[simp] theorem presentationEquiv_of (i : Fin 2) :
    presentationEquiv P hn hi (PresentedGroup.of i) = (![stable d, middle d] : Fin 2 → _) i :=
  intoExtension_of P hn hi i

end

end Undec.ReflectedHNN
