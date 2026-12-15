module

public import Undec.Network.Reflection.Code
public import Undec.Network.FamilyAssembly

/-! Recognition on the class of reflection-closed signature sets. -/

@[expose] public section

namespace Undec

namespace Setting

private theorem zero_rowValue (s : Setting) (hzero : s.entries.getD 0 0 = 0)
    (background : SetCode) (switch mirror : TensorCode) {e : ℕ} (state : Fin e → Fin s.domain)
    (row : Row e) (selected : row.label < 2) :
    rowValue (s.reflectionFamily background (zeroSwitch switch) (zeroSwitch mirror)).left state row = 0 := by
  rw [reflectionFamily_left]
  unfold rowValue
  split
  · dsimp only
    split
    · rcases row with ⟨label, ports⟩
      rcases label with _ | (_ | label)
      · exact hzero
      · exact hzero
      · simp at selected
    · rfl
  · rfl

private theorem zero_pair_holant (s : Setting) (hzero : s.entries.getD 0 0 = 0)
    (background : SetCode) (switch mirror : TensorCode) {c : Code}
    (contains : c.Contains 0 ∨ c.Contains 1) :
    holant (s.reflectionFamily background (zeroSwitch switch) (zeroSwitch mirror)) c = 0 := by
  have selected : ∃ r ∈ c.left, r.label < 2 := by
    rcases contains with ⟨r, hr, heq⟩ | ⟨r, hr, heq⟩
    · exact ⟨r, hr, by omega⟩
    · exact ⟨r, hr, by omega⟩
  obtain ⟨r, hr, hlabel⟩ := selected
  apply Finset.sum_eq_zero
  intro state _
  unfold Code.weight
  rw [List.prod_eq_zero (List.mem_map.mpr ⟨r, hr,
    zero_rowValue s hzero background switch mirror state r hlabel⟩), zero_mul]

/-- Zeroing both switch labels preserves all network values exactly when both vanish. -/
theorem vanishes_pair_iff_indistinguishable_zero (s : Setting) (hzero : s.entries.getD 0 0 = 0)
    (background : SetCode) (switch mirror : TensorCode) :
    let S := s.reflectionFamily background switch mirror
    (S.Vanishes 0 ∧ S.Vanishes 1) ↔
      S.Indistinguishable (s.reflectionFamily background (zeroSwitch switch) (zeroSwitch mirror)) := by
  dsimp only
  constructor
  · rintro ⟨vanishes, mirrorVanishes⟩
    refine ⟨by simp [zeroSwitch, tensor], by simp, by simp, fun c network => ?_⟩
    by_cases h0 : c.Contains 0
    · exact (vanishes c network h0).trans (zero_pair_holant s hzero background switch mirror (.inl h0)).symm
    by_cases h1 : c.Contains 1
    · exact (mirrorVanishes c network h1).trans (zero_pair_holant s hzero background switch mirror (.inr h1)).symm
    apply Finset.sum_congr rfl
    intro state _
    unfold Code.weight structuralValue
    simp only [reflectionFamily_left, reflectionFamily_right, reflectionFamily_equalities]
    congr 2
    apply List.map_congr_left
    intro row hr
    have hl0 : row.label ≠ 0 := fun h => h0 ⟨row, hr, h⟩
    have hl1 : row.label ≠ 1 := fun h => h1 ⟨row, hr, h⟩
    rcases row with ⟨label, ports⟩
    rcases label with _ | (_ | label)
    · exact (hl0 rfl).elim
    · exact (hl1 rfl).elim
    · simp only [rowValue, List.length_cons, Nat.succ_lt_succ_iff,
        List.get_eq_getElem, List.getElem_cons_succ]
  · intro same
    exact ⟨fun c network h => (same.2.2.2 c network).trans
      (zero_pair_holant s hzero background switch mirror (.inl h)),
      fun c network h => (same.2.2.2 c network).trans
      (zero_pair_holant s hzero background switch mirror (.inr h))⟩

theorem zero_pair_closed (s : Setting)
    (background : SetCode) (switch mirror : TensorCode)
    (hbackground : (s.palette background).ReflectionClosed)
    (hmirror : s.tensor mirror = (s.tensor switch).reflect) :
    (s.reflectionFamily background (zeroSwitch switch) (zeroSwitch mirror)).ReflectionClosed := by
  apply reflectionFamily_closed _ _ _ _ hbackground
  have arity : mirror.1 = switch.1 := Subtype.ext (congrArg Signature.arity hmirror)
  change s.tensor (mirror.1, []) = (s.tensor (switch.1, [])).reflect
  rw [arity]
  rfl

end Setting

namespace IsReflectionSwitchFamily

variable {s : Setting} {n : ℕ} {relators : List (Word n)} {background : SetCode}
    {switch mirror : Word n → TensorCode} (family : IsReflectionSwitchFamily s relators background switch mirror)

include family

theorem code_computable : Computable (fun w => reflectionFamilyCode background (switch w) (mirror w)) :=
  (Computable.list_cons.comp (Computable.fst.comp family.computable)
    (Computable.list_cons.comp (Computable.snd.comp family.computable) (Computable.const background.1))).pair
      (Computable.const background.2)

/-- The reflected construction computes both tensors and designates its switch. -/
theorem toDesignatedSwitchFamily : IsDesignatedSwitchFamily s relators
    (fun w => (reflectionFamilyCode background (switch w) (mirror w), 0)) := by
  refine ⟨family.undecidable, family.code_computable.pair (Computable.const 0),
    fun _ => Nat.zero_lt_succ _, ?_, family.hard⟩
  intro w notTrivial
  obtain ⟨vanishes, _, easy, finite⟩ := family.easy w notTrivial
  exact ⟨vanishes, easy, finite⟩

theorem vanishes_iff (w : Word n) :
    (s.reflectionFamily background (switch w) (mirror w)).Vanishes 0 ↔ ¬ IsTrivialWord relators w :=
  family.toDesignatedSwitchFamily.vanishes_switch_iff w

theorem vanishes_pair_iff (w : Word n) :
    let S := s.reflectionFamily background (switch w) (mirror w)
    (S.Vanishes 0 ∧ S.Vanishes 1) ↔ ¬ IsTrivialWord relators w :=
  ⟨fun h => (family.vanishes_iff w).mp h.1, fun ht => ⟨(family.easy w ht).1, (family.easy w ht).2.1⟩⟩

theorem finiteType_iff (w : Word n) :
    (s.reflectionFamily background (switch w) (mirror w)).FiniteType ↔ ¬ IsTrivialWord relators w :=
  family.toDesignatedSwitchFamily.finiteType_iff w

theorem undecidable_on {p : Palette Qbar s.domain → Prop}
    (classifies : ∀ w, p (s.reflectionFamily background (switch w) (mirror w)) ↔ ¬ IsTrivialWord relators w) :
    ¬ ComputablePredOn (fun c => (s.palette c).ReflectionClosed) (fun c => p (s.palette c)) := by
  rintro ⟨decides, computable, correct⟩
  have reduction : ManyOneReducible (fun w => ¬ IsTrivialWord relators w) decides :=
    ⟨fun w => reflectionFamilyCode background (switch w) (mirror w), family.code_computable,
      fun w => ((correct _ (family.closed w)).trans (classifies w)).symm⟩
  exact family.undecidable
    ((ComputablePred.computable_of_manyOneReducible reduction computable).not.of_eq fun _ => not_not)

theorem noBound (tests : Recognition.CounterexampleTests s) :
    ¬ ∃ bound : Word n → ℕ, Computable bound ∧
      ∀ w, let S := s.reflectionFamily background (switch w) (mirror w)
        ¬ S.Vanishes 0 →
        ∃ c : Code, c.IsNetwork S ∧ c.Contains 0 ∧ holant S c ≠ 0 ∧
          c.left.length + c.right.length ≤ bound w :=
  tests.noBound n relators _ family.toDesignatedSwitchFamily

omit family in
private theorem complete_on_of_family {α : Type} [Primcodable α] {domain p : α → Prop}
    (complete : Sigma01Complete (IsTrivialWord relators)) (test : REPred fun a => ¬ p a)
    {encode : Word n → α} (computable : Computable encode)
    (reach : ∀ w, domain (encode w) ∧ (¬ IsTrivialWord relators w ↔ p (encode w))) :
    Pi01CompleteOn domain p := by
  refine ⟨test, fun r hre => ?_⟩
  obtain ⟨reduce, hreduce, sound⟩ := complete.complement.2 r hre
  exact ⟨encode ∘ reduce, computable.comp hreduce, fun k =>
    ⟨(reach (reduce k)).1, (sound k).trans (reach (reduce k)).2⟩⟩

theorem vanishing_complete (complete : Sigma01Complete (IsTrivialWord relators))
    (tests : Recognition.CounterexampleTests s) :
    Pi01CompleteOn (fun x : SetCode × ℕ => (s.palette x.1).ReflectionClosed)
      (fun x => x.2 < x.1.1.length ∧ (s.palette x.1).Vanishes x.2) := by
  refine complete_on_of_family complete tests.vanishing
    (family.code_computable.pair (Computable.const 0)) (fun w => ⟨family.closed w, ?_⟩)
  exact (family.vanishes_iff w).symm.trans (by simp [reflectionFamilyCode, Setting.reflectionFamily])

theorem indistinguishability_complete (complete : Sigma01Complete (IsTrivialWord relators))
    (tests : Recognition.CounterexampleTests s) (zero : s.entries.getD 0 0 = 0)
    (hbackground : (s.palette background).ReflectionClosed) :
    Pi01CompleteOn (fun cc : SetCode × SetCode =>
        (s.palette cc.1).ReflectionClosed ∧ (s.palette cc.2).ReflectionClosed)
      (fun cc => (s.palette cc.1).Indistinguishable (s.palette cc.2)) := by
  let zeroCode (w : Word n) := reflectionFamilyCode background
    (Setting.zeroSwitch (switch w)) (Setting.zeroSwitch (mirror w))
  have hz : Computable Setting.zeroSwitch := Computable.fst.pair (Computable.const [])
  have zeroComputable : Computable zeroCode :=
    (Computable.list_cons.comp (hz.comp (Computable.fst.comp family.computable))
      (Computable.list_cons.comp (hz.comp (Computable.snd.comp family.computable))
        (Computable.const background.1))).pair (Computable.const background.2)
  refine complete_on_of_family complete tests.indistinguishability
    (family.code_computable.pair zeroComputable) (fun w => ⟨⟨family.closed w,
      s.zero_pair_closed background (switch w) (mirror w) hbackground (family.mirror_eq w)⟩, ?_⟩)
  exact (family.vanishes_pair_iff w).symm.trans
    (s.vanishes_pair_iff_indistinguishable_zero zero background (switch w) (mirror w))

end IsReflectionSwitchFamily

open SmallPresentationStatements (FP)

/-- Assemble a reflected switch family and its recognition consequences from the
concrete easy and hard branches. -/
theorem assemble_reflectionSwitchFamily {s : Setting} {n m : ℕ} (P : FP n m)
    (complete : Sigma01Complete P.wordProblem) (background : SetCode) (switch : Word n → TensorCode)
    (computable : Computable switch) (tests : Recognition.CounterexampleTests s)
    (zero : s.entries.getD 0 0 = 0) (closed : (s.palette background).ReflectionClosed)
    (arity : ∃ a b : ℕ, ∀ w, (switch w).1.val ≤ a * w.length + b)
    (easy : ∀ w, ¬ P.wordProblem w →
      let S := s.reflectionFamily background (switch w) (TensorCode.reflect s.domain (switch w))
      S.Vanishes 0 ∧ S.Vanishes 1 ∧ S.PolynomialTime ∧ S.FiniteType)
    (hard : ∀ w, P.wordProblem w →
      let S := s.reflectionFamily background (switch w) (TensorCode.reflect s.domain (switch w))
      ¬ S.Vanishes 0 ∧ ¬ S.FiniteType ∧ ∃ Q : Presentation s.domain, Q.denotation = S ∧ TruthTableHard Q) :
    ReflectionSwitchFamilyStatement s ∧ ReflectionUndecidabilityStatement s := by
  let relators := List.ofFn P.relator
  let mirror (w : Word n) := TensorCode.reflect s.domain (switch w)
  have completePublic : Sigma01Complete (IsTrivialWord relators) := publicWordProblem_complete P complete
  have family : IsReflectionSwitchFamily s relators background switch mirror := by
    refine ⟨completePublic.not_computable, computable.pair ((TensorCode.reflect_computable s.domain).comp computable),
      fun w => s.tensor_reflect (switch w),
      fun w => s.reflectionFamily_closed background _ _ closed (s.tensor_reflect (switch w)), arity, ?_, ?_⟩
    · intro w hw
      exact easy w (fun h => hw ((wordProblem_iff_isTrivialWord P w).mp h))
    · intro w hw
      obtain ⟨present, infinite, Q, denotation, costed⟩ := hard w ((wordProblem_iff_isTrivialWord P w).mpr hw)
      exact ⟨present, denotation ▸ Q.sharpPHard_of_truthTableHard costed, infinite⟩
  refine ⟨⟨n, relators, background, switch, mirror, family⟩, ?_, family.undecidable_on family.finiteType_iff,
    ⟨family.vanishing_complete completePublic tests, family.indistinguishability_complete completePublic tests zero closed⟩,
    fun _ _ _ _ _ data => data.noBound tests⟩
  intro separates
  apply family.undecidable_on
  intro w
  constructor
  · intro poly trivial
    obtain ⟨_, _, Q, denotation, costed⟩ := hard w ((wordProblem_iff_isTrivialWord P w).mpr trivial)
    exact separates (Recognition.fpEqualsSharpP_of_polynomialTime costed (denotation.symm ▸ poly))
  · exact fun hw => (family.easy w hw).2.2.1

end Undec
