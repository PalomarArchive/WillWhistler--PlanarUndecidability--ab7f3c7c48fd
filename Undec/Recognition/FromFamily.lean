module

public import Undec.Group.NovikovBoone
public import Undec.Network.DenseTensors
public import Undec.Network.SettingPresentations
public import Undec.Recognition.AdaptiveComposition

/-! Recognition reductions from the switch families. -/

@[expose] public section

namespace Undec

namespace Setting

/-- The dense code for one member of a switch family. -/
def familyCode (background : SetCode) (switch : TensorCode) : SetCode :=
  (switch :: background.1, background.2)

@[simp] theorem palette_familyCode (s : Setting) (background : SetCode) (switch : TensorCode) :
    s.palette (familyCode background switch) = s.family background switch :=
  rfl

/-- The zero tensor has the same arity and the empty table uses the setting's first entry. -/
def zeroSwitch (switch : TensorCode) : TensorCode := (switch.1, [])

private theorem zeroSwitch_table (s : Setting) (hzero : s.entries.getD 0 0 = 0)
    (switch : TensorCode) (x : Fin (s.tensor (zeroSwitch switch)).arity → Fin s.domain) :
    (s.tensor (zeroSwitch switch)).table x = 0 := by
  simpa [Setting.tensor, zeroSwitch] using hzero

/-- A dense zero tensor of the same arity, using the first index beyond the entries. -/
def zeroSwitchCode (s : Setting) (switch : TensorCode) : TensorCode :=
  denseTensorCode s.domain switch.1 (fun _ => s.entries.length)

private theorem zeroSwitchCode_primrec (s : Setting) : Primrec s.zeroSwitchCode := by
  have entry : Primrec₂ (fun (_ : TensorCode) (_ : ℕ) => s.entries.length) :=
    (Primrec.const s.entries.length).to₂
  exact denseTensorCode_primrec s.domain Primrec.fst entry

theorem zeroSwitchCode_computable (s : Setting) : Computable s.zeroSwitchCode :=
  (zeroSwitchCode_primrec s).to_comp

@[simp] theorem tensor_zeroSwitchCode_table (s : Setting) (switch : TensorCode)
    (x : Fin switch.1.val → Fin s.domain) :
    (s.tensor (s.zeroSwitchCode switch)).table x = 0 :=
  (s.tensor_denseTensorCode_table switch.1 (fun _ => s.entries.length) x).trans
    (List.getD_eq_default _ _ le_rfl)

/-- Replace the designated tensor by a zero tensor of the same arity. -/
def zeroConstraint (s : Setting) (target : SetCode × ℕ) : SetCode :=
  (target.1.1.modify target.2 s.zeroSwitchCode, target.1.2)

theorem zeroConstraint_computable (s : Setting) : Computable s.zeroConstraint :=
  (((Primrec.list_modify (zeroSwitchCode_primrec s)).comp
    (Primrec.fst.comp Primrec.fst) Primrec.snd).to_comp).pair (Computable.snd.comp Computable.fst)

theorem palette_left (s : Setting) (code : SetCode) : (s.palette code).left = code.1.map s.tensor := by
  cases s with
  | mk framework _ _ => cases framework <;> rfl

private theorem rowValue_eq_option {d e : ℕ} (side : List (Signature Qbar d))
    (state : Fin e → Fin d) (row : Row e) :
    rowValue side state row = side[row.label]?.elim 0 (fun F =>
      if h : row.ports.length = F.arity then
        F.table (fun i => state (row.ports.get (i.cast h.symm))) else 0) := by
  by_cases h : row.label < side.length
  · rw [rowValue, dite_eq_left h, List.getElem?_eq_getElem h]
    rfl
  · rw [rowValue, dite_eq_right h, List.getElem?_eq_none (Nat.le_of_not_gt h)]
    rfl

private theorem vanishes_iff_indistinguishable_modify (s : Setting) (code : SetCode) (label : ℕ)
    (replace : TensorCode → TensorCode) (arity : ∀ t, (replace t).1 = t.1)
    (zero : ∀ t x, (s.tensor (replace t)).table x = 0) :
    (s.palette code).Vanishes label ↔
      (s.palette code).Indistinguishable (s.palette (code.1.modify label replace, code.2)) := by
  let original := s.palette code
  let updated := s.palette (code.1.modify label replace, code.2)
  have sameRight : original.right = updated.right := by
    cases s with
    | mk framework _ _ => cases framework <;> rfl
  have sameEqualities : original.equalities = updated.equalities := by
    cases s with
    | mk framework _ _ => cases framework <;> rfl
  have sameArities : original.left.map Signature.arity = updated.left.map Signature.arity := by
    apply List.ext_getElem?
    intro i
    by_cases selected : label = i
    · subst i
      simp [original, updated, palette_left, Option.map_map, Function.comp_def, tensor, arity]
    · simp [original, updated, palette_left, List.getElem?_modify_ne _ _ selected]
  have zeroValue {c : Code} (contains : c.Contains label) : holant updated c = 0 := by
    obtain ⟨row, hasRow, selected⟩ := contains
    apply Finset.sum_eq_zero
    intro state _
    have value : rowValue updated.left state row = 0 := by
      rw [rowValue_eq_option]
      simp only [updated, palette_left, selected, List.getElem?_map, List.getElem?_modify_eq]
      cases code.1[label]? with
      | none => rfl
      | some tensorCode =>
        change (if h : row.ports.length = (s.tensor (replace tensorCode)).arity then
          (s.tensor (replace tensorCode)).table (fun i => state (row.ports.get (i.cast h.symm))) else 0) = 0
        split
        · exact zero tensorCode _
        · rfl
    rw [Code.weight, List.prod_eq_zero (List.mem_map.mpr ⟨row, hasRow, value⟩), zero_mul]
  have sameValue {c : Code} (absent : ¬ c.Contains label) : holant original c = holant updated c := by
    apply Finset.sum_congr rfl
    intro state _
    have left : c.left.map (rowValue original.left state) = c.left.map (rowValue updated.left state) := by
      apply List.map_congr_left
      intro row hasRow
      have different : label ≠ row.label := fun h => absent ⟨row, hasRow, h.symm⟩
      rw [rowValue_eq_option, rowValue_eq_option]
      simp [original, updated, palette_left, List.getElem?_modify_ne _ _ different]
    have right (row : Row c.edgeCount) : structuralValue original state row = structuralValue updated state row := by
      simp only [structuralValue, sameEqualities, sameRight]
    rw [Code.weight, Code.weight, left, List.map_congr_left (fun row _ => right row)]
  change original.Vanishes label ↔ original.Indistinguishable updated
  constructor
  · intro vanishes
    refine ⟨sameArities, congrArg (List.map Signature.arity) sameRight, sameEqualities, fun c network => ?_⟩
    by_cases contains : c.Contains label
    · exact (vanishes c network contains).trans (zeroValue contains).symm
    · exact sameValue contains
  · intro h c network hc
    exact (h.2.2.2 c network).trans (zeroValue hc)

/-- Replacing the table at the designated label by zero preserves the network
values precisely when that tensor vanishes. -/
theorem vanishes_iff_indistinguishable_zeroConstraint (s : Setting) (target : SetCode × ℕ) :
    (s.palette target.1).Vanishes target.2 ↔
      (s.palette target.1).Indistinguishable (s.palette (s.zeroConstraint target)) :=
  vanishes_iff_indistinguishable_modify s target.1 target.2 s.zeroSwitchCode
    (fun _ => rfl) (tensor_zeroSwitchCode_table s)

/-- Replacing the switch by zero at its existing label and arity preserves all planar
network values exactly when the switch vanishes. -/
theorem vanishes_iff_indistinguishable_zero (s : Setting) (hzero : s.entries.getD 0 0 = 0)
    (background : SetCode) (switch : TensorCode) :
    (s.family background switch).Vanishes 0 ↔
      (s.family background switch).Indistinguishable (s.family background (zeroSwitch switch)) :=
  vanishes_iff_indistinguishable_modify s (familyCode background switch) 0 zeroSwitch
    (fun _ => rfl) (zeroSwitch_table s hzero)

/-- The dense zero replacement characterizes vanishing in every setting. -/
theorem vanishes_iff_indistinguishable_zeroSwitchCode (s : Setting)
    (background : SetCode) (switch : TensorCode) :
    (s.family background switch).Vanishes 0 ↔
      (s.family background switch).Indistinguishable (s.family background (s.zeroSwitchCode switch)) :=
  vanishes_iff_indistinguishable_zeroConstraint s (familyCode background switch, 0)

end Setting

namespace IsDesignatedSwitchFamily

variable {s : Setting} {n : ℕ} {relators : List (Word n)} {member : Word n → SetCode × ℕ}
variable (family : IsDesignatedSwitchFamily s relators member)

include family

theorem finiteType_iff (w : Word n) :
    (s.palette (member w).1).FiniteType ↔ ¬ IsTrivialWord relators w :=
  ⟨fun h ht => (family.hard w ht).2.2 h, fun ht => (family.easy w ht).2.2⟩

theorem vanishes_switch_iff (w : Word n) :
    (s.palette (member w).1).Vanishes (member w).2 ↔ ¬ IsTrivialWord relators w :=
  ⟨fun h ht => (family.hard w ht).1 h, fun ht => (family.easy w ht).1⟩

private theorem tractabilityUndecidable_of_collapse
    (collapse : ∀ w, IsTrivialWord relators w → (s.palette (member w).1).PolynomialTime → FPEqualsSharpP) :
    TractabilityUndecidableStatement s := by
  intro hsep decides
  have reduction : ManyOneReducible (fun w => ¬ IsTrivialWord relators w)
      (fun c : SetCode => (s.palette c).PolynomialTime) := by
    refine ⟨fun w => (member w).1, Computable.fst.comp family.computable, fun w => ?_⟩
    exact ⟨fun hw => (family.easy w hw).2.1, fun hpoly hw => hsep (collapse w hw hpoly)⟩
  have decidesComplement := ComputablePred.computable_of_manyOneReducible reduction decides
  exact family.undecidable (decidesComplement.not.of_eq fun _ => not_not)

/-- Theorem B(1) follows from the two complexity branches of a designated family. -/
theorem tractabilityUndecidable : TractabilityUndecidableStatement s := by
  apply family.tractabilityUndecidable_of_collapse
  intro w hw hpoly
  have hard := (family.hard w hw).2.1
  obtain ⟨P, denotes⟩ := hard.1
  exact Recognition.fpEqualsSharpP_of_turingHard (hard.2 P denotes) (hpoly.2 P denotes)

/-- Theorem B(2) follows from the two finite-type branches. -/
theorem finiteTypeUndecidable : FiniteTypeUndecidableStatement s := by
  intro decides
  have reduction : ManyOneReducible (fun w => ¬ IsTrivialWord relators w)
      (fun c : SetCode => (s.palette c).FiniteType) :=
    ⟨fun w => (member w).1, Computable.fst.comp family.computable, fun w => (family.finiteType_iff w).symm⟩
  have h := ComputablePred.computable_of_manyOneReducible reduction decides
  exact family.undecidable (h.not.of_eq fun _ => not_not)

/-- The family itself reduces the complement of the word problem to vanishing. -/
theorem vanishing_reduction : ManyOneReducible (fun w => ¬ IsTrivialWord relators w)
    (fun x : SetCode × ℕ => x.2 < x.1.1.length ∧ (s.palette x.1).Vanishes x.2) :=
  ⟨member, family.computable, fun w => (family.vanishes_switch_iff w).symm.trans
    ⟨fun vanishes => ⟨family.designated w, vanishes⟩, And.right⟩⟩

/-- Zero the designated label in the signature set computed for each word. -/
theorem indistinguishability_reduction : ManyOneReducible (fun w => ¬ IsTrivialWord relators w)
    (fun cc : SetCode × SetCode => (s.palette cc.1).Indistinguishable (s.palette cc.2)) :=
  ⟨fun w => ((member w).1, s.zeroConstraint (member w)),
    (Computable.fst.comp family.computable).pair ((s.zeroConstraint_computable).comp family.computable),
    fun w => (family.vanishes_switch_iff w).symm.trans (s.vanishes_iff_indistinguishable_zeroConstraint (member w))⟩

/-- Theorem B(3), using completeness of the base word problem. -/
theorem vanishingComplete (complete : Sigma01Complete (IsTrivialWord relators))
    (vanishingRE : REPred (fun x : SetCode × ℕ =>
      ¬(x.2 < x.1.1.length ∧ (s.palette x.1).Vanishes x.2)))
    (indistinguishableRE : REPred (fun x : SetCode × SetCode =>
      ¬(s.palette x.1).Indistinguishable (s.palette x.2))) :
    VanishingCompleteStatement s :=
  ⟨⟨vanishingRE, fun p hp => (complete.complement.2 p hp).trans family.vanishing_reduction⟩,
    ⟨indistinguishableRE, fun p hp =>
      (complete.complement.2 p hp).trans family.indistinguishability_reduction⟩⟩

end IsDesignatedSwitchFamily

namespace IsSwitchFamily

variable {s : Setting} {n : ℕ} {relators : List (Word n)}
    {background : SetCode} {switch : Word n → TensorCode}
variable (family : IsSwitchFamily s relators background switch)

include family

theorem code_computable : Computable (fun w => Setting.familyCode background (switch w)) :=
  (Computable.list_cons.comp family.computable (Computable.const background.1)).pair
    (Computable.const background.2)

/-- Theorem A's construction designates the first tensor of each computed set. -/
theorem toDesignatedSwitchFamily :
    IsDesignatedSwitchFamily s relators (fun w => (Setting.familyCode background (switch w), 0)) :=
  ⟨family.undecidable, family.code_computable.pair (Computable.const 0),
    fun _ => Nat.zero_lt_succ _, family.easy, family.hard⟩

theorem finiteType_iff (w : Word n) :
    (s.family background (switch w)).FiniteType ↔ ¬ IsTrivialWord relators w :=
  family.toDesignatedSwitchFamily.finiteType_iff w

theorem vanishes_switch_iff (w : Word n) :
    (s.family background (switch w)).Vanishes 0 ↔ ¬ IsTrivialWord relators w :=
  family.toDesignatedSwitchFamily.vanishes_switch_iff w

/-- Recognition of tractability reduces the word problem of a family with
the costed truth-table witnesses of the concrete constructions. -/
theorem tractabilityUndecidable
    (hard : ∀ w, IsTrivialWord relators w → ∃ P : Presentation s.domain,
      P.denotation = s.family background (switch w) ∧ TruthTableHard P) :
    TractabilityUndecidableStatement s := by
  apply family.toDesignatedSwitchFamily.tractabilityUndecidable_of_collapse
  intro w hw hpoly
  obtain ⟨P, hP, hhard⟩ := hard w hw
  exact Recognition.fpEqualsSharpP_of_workingEvaluator hhard (hpoly.2 P hP)

/-- Theorem B(1) for a switch family with general polynomial-time Turing hardness. -/
theorem tractabilityUndecidable_of_hardness : TractabilityUndecidableStatement s :=
  family.toDesignatedSwitchFamily.tractabilityUndecidable

/-- Theorem B(2) follows from the easy and hard finite-type branches. -/
theorem finiteTypeUndecidable : FiniteTypeUndecidableStatement s :=
  family.toDesignatedSwitchFamily.finiteTypeUndecidable

/-- The complement of the word problem reduces to vanishing at the switch label. -/
theorem vanishing_reduction : ManyOneReducible (fun w => ¬ IsTrivialWord relators w)
    (fun x : SetCode × ℕ => x.2 < x.1.1.length ∧ (s.palette x.1).Vanishes x.2) :=
  family.toDesignatedSwitchFamily.vanishing_reduction

private theorem indistinguishability_reduction_of_replacement (replacement : TensorCode → TensorCode)
    (computable : Computable replacement)
    (correct : ∀ w, (s.family background (switch w)).Vanishes 0 ↔
      (s.family background (switch w)).Indistinguishable (s.family background (replacement (switch w)))) :
    ManyOneReducible (fun w => ¬ IsTrivialWord relators w)
      (fun cc : SetCode × SetCode => (s.palette cc.1).Indistinguishable (s.palette cc.2)) := by
  have zeroCode : Computable (fun w => Setting.familyCode background
      (replacement (switch w))) :=
    (Computable.list_cons.comp (computable.comp family.computable)
      (Computable.const background.1)).pair (Computable.const background.2)
  refine ⟨fun w => (Setting.familyCode background (switch w),
    Setting.familyCode background (replacement (switch w))),
    family.code_computable.pair zeroCode, fun w => ?_⟩
  exact (family.vanishes_switch_iff w).symm.trans (correct w)

/-- The complement of the word problem reduces to indistinguishability from the
same palette with a zero switch. -/
theorem indistinguishability_reduction (hzero : s.entries.getD 0 0 = 0) :
    ManyOneReducible (fun w => ¬ IsTrivialWord relators w)
      (fun cc : SetCode × SetCode => (s.palette cc.1).Indistinguishable (s.palette cc.2)) :=
  family.indistinguishability_reduction_of_replacement Setting.zeroSwitch
    (Computable.fst.pair (Computable.const []))
    (fun w => s.vanishes_iff_indistinguishable_zero hzero background (switch w))

/-- The indistinguishability reduction in an arbitrary setting. -/
theorem indistinguishability_reduction_of_setting :
    ManyOneReducible (fun w => ¬ IsTrivialWord relators w)
      (fun cc : SetCode × SetCode => (s.palette cc.1).Indistinguishable (s.palette cc.2)) :=
  family.toDesignatedSwitchFamily.indistinguishability_reduction

/-- Theorem B(3) combines the reductions with recognition of counterexamples in the setting. -/
theorem vanishingComplete (complete : Sigma01Complete (IsTrivialWord relators))
    (hzero : s.entries.getD 0 0 = 0)
    (vanishingRE : REPred (fun x : SetCode × ℕ =>
      ¬(x.2 < x.1.1.length ∧ (s.palette x.1).Vanishes x.2)))
    (indistinguishableRE : REPred (fun x : SetCode × SetCode =>
      ¬(s.palette x.1).Indistinguishable (s.palette x.2))) :
    VanishingCompleteStatement s :=
  ⟨⟨vanishingRE, fun p hp => (complete.complement.2 p hp).trans family.vanishing_reduction⟩,
    ⟨indistinguishableRE, fun p hp =>
      (complete.complement.2 p hp).trans (family.indistinguishability_reduction hzero)⟩⟩

/-- Vanishing and indistinguishability are complete in any setting carrying a switch family. -/
theorem vanishingComplete_of_setting (complete : Sigma01Complete (IsTrivialWord relators))
    (vanishingRE : REPred (fun x : SetCode × ℕ =>
      ¬(x.2 < x.1.1.length ∧ (s.palette x.1).Vanishes x.2)))
    (indistinguishableRE : REPred (fun x : SetCode × SetCode =>
      ¬(s.palette x.1).Indistinguishable (s.palette x.2))) :
    VanishingCompleteStatement s :=
  family.toDesignatedSwitchFamily.vanishingComplete complete vanishingRE indistinguishableRE

end IsSwitchFamily

end Undec
