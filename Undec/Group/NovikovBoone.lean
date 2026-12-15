module

public import Undec.Group.WordProblem
public import SmallPresentation.UndecidableSeed
import TauCeti.Computability.Enumeration.Domain

/-! The many-one form of the Novikov–Boone theorem for the Borisov presentation. -/

@[expose] public section

namespace Undec

/-- A recursively enumerable predicate to which every recursively enumerable predicate
on natural numbers many-one reduces. -/
def Sigma01Complete {α : Type*} [Primcodable α] (p : α → Prop) : Prop :=
  REPred p ∧ ∀ q : ℕ → Prop, REPred q → ManyOneReducible q p

namespace Sigma01Complete

theorem of_reduction {α β : Type*} [Primcodable α] [Primcodable β]
    {p : α → Prop} {q : β → Prop} (hp : Sigma01Complete p)
    (r : ManyOneReducible p q) (hq : REPred q) : Sigma01Complete q :=
  ⟨hq, fun s hs => (hp.2 s hs).trans r⟩

theorem complement {α : Type} [Primcodable α] {p : α → Prop} (hp : Sigma01Complete p) :
    Pi01Complete (fun x => ¬ p x) := by
  classical
  refine ⟨hp.1.of_eq fun x => not_not.symm, fun q hq => ?_⟩
  obtain ⟨f, hf, eqv⟩ := hp.2 (fun n => ¬ q n) hq
  exact ⟨f, hf, fun n => (not_not.symm).trans (not_congr (eqv n))⟩

end Sigma01Complete

open UniversalGroup Turing
open Nat.Partrec (Code)

/-- Specializing a program at its input reduces any recursively enumerable set
to halting at zero for the fixed universal evaluator. -/
theorem fixedUniversalEval_sigma01Complete :
    Sigma01Complete (fun n : ℕ => (fixedUniversalEval n).Dom) := by
  refine ⟨fixedUniversalEval_partrec.dom_re, fun p hp => ?_⟩
  obtain ⟨c, hc⟩ := TauCeti.Enumeration.rePred_iff_exists_code.mp hp
  let specialize (n : ℕ) := Code.comp c (Code.const n)
  have hspecialize : Computable specialize :=
    (Code.primrec₂_comp.comp (Primrec.const c) Code.primrec_const).to_comp
  refine ⟨fun n => Encodable.encode (specialize n), Computable.encode.comp hspecialize, ?_⟩
  intro n
  rw [hc n]
  simp only [fixedUniversalEval, Denumerable.ofNat_encode, specialize, Code.eval, Code.eval_const]
  exact Iff.of_eq (congrArg (fun value : Part ℕ => value.Dom)
    (Part.bind_some n (fun m => c.eval m))).symm

theorem fixedUniversalEval_not_computable :
    ¬ ComputablePred fun n : ℕ => (fixedUniversalEval n).Dom := by
  intro h
  apply ComputablePred.halting_problem 0
  have reduction : ManyOneReducible (fun c : Nat.Partrec.Code => (c.eval 0).Dom)
      (fun n : ℕ => (fixedUniversalEval n).Dom) :=
    ⟨Encodable.encode, Computable.encode, fun c => by
      simp [fixedUniversalEval, Denumerable.ofNat_encode]⟩
  exact ComputablePred.computable_of_manyOneReducible reduction h

theorem Sigma01Complete.not_computable {α : Type*} [Primcodable α]
    {p : α → Prop} (hp : Sigma01Complete p) : ¬ ComputablePred p := by
  intro h
  exact fixedUniversalEval_not_computable (ComputablePred.computable_of_manyOneReducible
    (hp.2 _ fixedUniversalEval_partrec.dom_re) h)

open UniversalGroup.FixedMachine
open UniversalGroup.Thue
open UniversalGroup.Thue.Matiyasevich1993

private theorem halting_reduces_to_thue (c : ToPartrec.Code)
    (hc : ∀ n, (c.eval [n]).Dom ↔ (fixedUniversalEval n).Dom) :
    ManyOneReducible (fun n : ℕ => (fixedUniversalEval n).Dom)
      (fun w : List (ThueAlphabet c) => ThueEq (thueSystem c) w PostMachine.target) := by
  refine ⟨fun n => thueStart c (postInput n),
    (thueStart_computable c).comp postInput_computable, fun n => ?_⟩
  let : Inhabited State := stateInhabited c
  let : Inhabited OneTapeState := oneTapeStateInhabited c
  have hdom := (TM2to1.tr_eval_dom PartrecToTM2.tr
    PartrecToTM2.K'.main (PartrecToTM2.trList [n])).trans (tm2_eval_dom_iff c n)
  change (TM1.eval oneTapeProgram (postInput n)).Dom ↔ (c.eval [n]).Dom at hdom
  exact (hc n).symm.trans (hdom.symm.trans (thue_iff_oneTape_eval_dom c (postInput n)).symm)

private theorem exists_standingDatum_halting_reduction :
    ∃ datum : StandingDatum, ManyOneReducible (fun n : ℕ => (fixedUniversalEval n).Dom)
      (fun w => ThueEq (systemOf datum.F datum.E) w datum.P) := by
  obtain ⟨c, hc⟩ := exists_fixed_universal_code
  let system := thueSystem c
  let finite := thueSystem_finite c
  let target : List (ThueAlphabet c) := PostMachine.target
  let left := FiniteReindex.enumeratedF system finite
  let right := FiniteReindex.enumeratedE system finite
  let alphabet := Fintype.equivFin (ThueAlphabet c)
  let left' := FiniteReindex.mappedF alphabet left
  let right' := FiniteReindex.mappedE alphabet right
  let reindex := FiniteReindex.alphabetEmbedding alphabet left right
  have reindexed : ManyOneReducible (fun w => ThueEq system w target)
      (fun w => ThueEq (finiteSystem left' right') w (reindex.encode target)) := by
    refine ⟨reindex.encode, reindex.encode_computable, fun w => ?_⟩
    exact (FiniteReindex.enumerated_iff system finite w target).symm.trans
      (reindex.thueEq_iff w target)
  obtain ⟨u, v, hu, hv, compression, hnonempty⟩ := Compression.compressionTheorem
    (Fintype.card (ThueAlphabet c)) (FiniteReindex.ruleCount system finite + 1)
    Fintype.card_pos (Nat.zero_lt_succ _) left' right'
  let compressedTarget := compression.encode (reindex.encode target)
  have compressed : ManyOneReducible (fun n : ℕ => (fixedUniversalEval n).Dom)
      (fun w => ThueEq (baseSystem u v) w compressedTarget) :=
    ((halting_reduces_to_thue c hc).trans reindexed).trans
      ⟨compression.encode, compression.encode_computable,
        fun w => compression.thueEq_iff w (reindex.encode target)⟩
  have hundecidable : ¬ ComputablePred (fun w => ThueEq (baseSystem u v) w compressedTarget) :=
    fun h => fixedUniversalEval_not_computable
      (ComputablePred.computable_of_manyOneReducible compressed h)
  refine ⟨encodedDatum u v compressedTarget hu hv (hnonempty _) hundecidable,
    compressed.trans ⟨eta, eta_computable, ?_⟩⟩
  exact fun w => synchronization u v w compressedTarget hu hv

open UniversalGroup.Borisov

/-- The seven-generator, fourteen-relator seed has a recursively enumerable, many-one
complete word problem. The reduction retains the maps through the machine and Thue encodings. -/
theorem exists_sigma01Complete_wordProblem :
    ∃ P : SmallPresentationStatements.FP 7 14, Sigma01Complete P.wordProblem := by
  obtain ⟨datum, reduction⟩ := exists_standingDatum_halting_reduction
  let P : SmallPresentationStatements.FP 7 14 := ⟨(presentation datum).relator⟩
  refine ⟨P, fixedUniversalEval_sigma01Complete.of_reduction (reduction.trans ?_) ?_⟩
  · exact ⟨testWord, SmallPresentationStatements.UndecidableSeed.testWord_computable,
      criterion datum⟩
  · exact wordProblem_rePred P

end Undec
