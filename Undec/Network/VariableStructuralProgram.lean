module

public import Undec.Network.VariableTileAlgorithm
public import Undec.Core.Holant.Complexity.Structured.Conditional
public import Undec.Core.Holant.Complexity.Structured.Natural

/-! Exact field evaluation of listed structural signatures and implicit equalities. -/

@[expose] public section

namespace Undec.TileAlgorithm.VariableStructural

open Undec.Core.Holant
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Bridge.ClosedPortTableUniform
open TileRouting (constantLookup wordsEncoding)
open scoped BigOperators

set_option allowUnsafeReducibility true in
attribute [local reducible] Presentation.toHolant

noncomputable section

variable {q : ℕ} (P : Presentation q) (letters : Fin q → Fin q → P.K)

private abbrev Entry := Σ j : Fin P.palette.right.length, Fin (P.palette.right.get j).arity → Fin q

private def key (entry : Entry P) : FlatRow :=
  (entry.1.val, List.ofFn fun i => (entry.2 i).val)

private theorem key_injective : Function.Injective (key P) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ eq
  have same : i = j := Fin.ext (congrArg Prod.fst eq)
  subst j
  have words : List.ofFn (fun k => (a k).val) = List.ofFn (fun k => (b k).val) := congrArg Prod.snd eq
  have eq : a = b := funext fun k => Fin.ext (congrFun (List.ofFn_inj.mp words) k)
  subst b
  rfl

private def listedValue (entry : Entry P) : P.K :=
  let S := P.palette.right.get entry.1
  ∑ x : Fin S.arity → Fin q, S.table x * ∏ i, letters (entry.2 i) (x i)

private def entries : List (Entry P) := Finset.univ.toList

private def listed : Program FlatRow P.K flatRowEncoding P.toHolant.bitEncoding :=
  let E := P.toHolant.bitEncoding
  let tableEncoding := prodBitEncoding (listBitEncoding flatRowEncoding) (listBitEncoding E)
  (firstValueForKey flatRowEncoding E 0).comp
    ((Program.identity flatRowEncoding).fanout
      (constant flatRowEncoding tableEncoding ((entries P).map (key P), (entries P).map (listedValue P letters))))

private theorem listed_run_key (entry : Entry P) : (listed P letters).run (key P entry) = listedValue P letters entry := by
  let all := entries P
  let query := key P entry
  let i := (all.map (key P)).idxOf query
  have hm : entry ∈ all := by simp [all, entries]
  have isKey : query ∈ all.map (key P) := List.mem_map_of_mem hm
  have bound : i < (all.map (key P)).length := List.idxOf_lt_length_iff.mpr isKey
  have smaller : i < all.length := by simpa using bound
  have found : all[i] = entry := (key_injective P) (by
    calc
      key P all[i] = (all.map (key P))[i]'bound := by rw [List.getElem_map]
      _ = query := List.getElem_idxOf bound)
  change ((all.map (listedValue P letters))[i]?.getD 0) = _
  rw [List.getElem?_eq_getElem (by simpa using smaller), Option.getD_some, List.getElem_map, found]

private def valueAt (x : Fin q) : Program ℕ P.K natBitEncoding P.toHolant.bitEncoding :=
  constantLookup P.toHolant.bitEncoding 0 (List.ofFn fun i => letters i x)

private theorem valueAt_run (x i : Fin q) : (valueAt P letters x).run i.val = letters i x := by
  simp [valueAt, i.isLt]

private def productAt (x : Fin q) : Program (List ℕ) P.K wordsEncoding P.toHolant.bitEncoding :=
  P.toHolant.fieldListProduct.comp (mapFramedList (valueAt P letters x))

private def sumPrograms (programs : List (Program (List ℕ) P.K wordsEncoding P.toHolant.bitEncoding)) :
    Program (List ℕ) P.K wordsEncoding P.toHolant.bitEncoding :=
  programs.foldr (fun head rest => P.toHolant.additionProgram.comp (head.fanout rest))
    (constant wordsEncoding P.toHolant.bitEncoding 0)

private theorem sumPrograms_run (programs : List (Program (List ℕ) P.K wordsEncoding P.toHolant.bitEncoding))
    (word : List ℕ) : (sumPrograms P programs).run word = (programs.map fun f => f.run word).sum := by
  induction programs with
  | nil => rfl
  | cons a rest ih =>
    change a.run word + (sumPrograms P rest).run word = _
    rw [ih]
    rfl

private def equalityProgram : Program (List ℕ) P.K wordsEncoding P.toHolant.bitEncoding :=
  sumPrograms P (List.ofFn (productAt P letters))

private theorem equalityProgram_run (word : List ℕ) :
    (equalityProgram P letters).run word = ∑ x : Fin q, (word.map (valueAt P letters x).run).prod := by
  rw [equalityProgram, sumPrograms_run, List.map_ofFn, List.sum_ofFn]
  rfl

/-- Listed rows are evaluated by fixed table lookup. Implicit equalities use one product per state. -/
@[no_expose] def program : Program FlatRow P.K flatRowEncoding P.toHolant.bitEncoding :=
  let label := projectFirst natBitEncoding wordsEncoding
  let ports := projectSecond natBitEncoding wordsEncoding
  let condition := equal.comp (label.fanout (constant flatRowEncoding natBitEncoding P.palette.right.length))
  let values := (equalityProgram P letters).comp ports
  (selectByBool P.toHolant.bitEncoding).comp (condition.fanout (values.fanout (listed P letters)))

private theorem program_run (label : ℕ) (word : List ℕ) :
    (program P letters).run (label, word) =
      if label = P.palette.right.length then (equalityProgram P letters).run word else
        (listed P letters).run (label, word) := by
  change (if equal.run (label, P.palette.right.length) then
    (equalityProgram P letters).run word else (listed P letters).run (label, word)) = _
  simp only [equal_run, decide_eq_true_eq]

private theorem onLetters_replace {S T : Signature Qbar q} (eq : S = T)
    (arguments : Fin S.arity → Fin q → Qbar) :
    S.onLetters arguments = T.onLetters (arguments ∘ Fin.cast (congrArg Signature.arity eq).symm) := by
  subst T
  rfl

private theorem onLetters_map (S : Signature P.K q) (arguments : Fin S.arity → Fin q → P.K) :
    (S.map P.intoQbar).onLetters (fun i x => P.intoQbar (arguments i x)) =
      P.intoQbar (∑ x : Fin S.arity → Fin q, S.table x * ∏ i, arguments i (x i)) := by
  change (∑ x : Fin S.arity → Fin q, P.intoQbar (S.table x) * ∏ i, P.intoQbar (arguments i (x i))) = _
  simp only [map_sum, map_mul, map_prod]

/-- The program handles both listed structural tensors and arbitrary implicit equality arities. -/
theorem correct {Γ : Type} (L : Lettering q Γ)
    (lift : ∀ i x, P.intoQbar (letters i x) = L.letter i x)
    (e : ℕ) (r : Row e) (valid : r.ValidStructural P.denotation) (a : Fin e → Fin q) :
    P.intoQbar ((program P letters).run (r.label, r.ports.map fun j => (a j).val)) =
      (r.structuralTensor P.denotation).onLetters (fun j => L.letter (r.onPorts a j)) := by
  rcases valid with ⟨hlabel, harity⟩ | ⟨mode, expected, nonempty⟩
  · have inRange : r.label < P.palette.right.length := by
      simpa only [Presentation.denotation, Palette.map, List.length_map] using hlabel
    let i : Fin P.palette.right.length := ⟨r.label, inRange⟩
    let S := P.palette.right.get i
    have mapSig : P.denotation.right.get ⟨r.label, hlabel⟩ = S.map P.intoQbar := by
      change (P.palette.right.map (Signature.map P.intoQbar))[r.label] = _
      exact List.getElem_map _
    have arity : r.ports.length = S.arity := harity.trans (congrArg Signature.arity mapSig)
    let tuple (j : Fin S.arity) := r.onPorts a (j.cast arity.symm)
    let entry : Entry P := ⟨i, tuple⟩
    have query : key P entry = (r.label, r.ports.map fun j => (a j).val) := by
      change (r.label, List.ofFn (fun j => (tuple j).val)) = (r.label, r.ports.map fun j => (a j).val)
      apply congrArg (Prod.mk r.label)
      apply List.ext_getElem
      · simpa using arity.symm
      · intro j hj hj'
        simp [tuple, Row.onPorts]
    have structural : r.structuralTensor P.denotation = S.map P.intoQbar :=
      (r.structuralTensor_eq_listed P.denotation hlabel).trans
        ((r.listedTensor_eq _ hlabel harity).trans mapSig)
    rw [program_run, ite_eq_right (Nat.ne_of_lt inRange), ← query, listed_run_key]
    calc
      _ = (S.map P.intoQbar).onLetters (fun j x => P.intoQbar (letters (tuple j) x)) :=
        (onLetters_map P S (fun j => letters (tuple j))).symm
      _ = _ := by
        refine Eq.trans ?_ (onLetters_replace structural _).symm
        apply congrArg (S.map P.intoQbar).onLetters
        funext j x
        exact lift (tuple j) x
  · have label : r.label = P.palette.right.length := by
      simpa only [Presentation.denotation, Palette.map, List.length_map] using expected
    have positive : 0 < r.ports.length := List.length_pos_iff.mpr nonempty
    have actual : (r.structuralTensor P.denotation).onLetters (fun j => L.letter (r.onPorts a j)) =
        (equality Qbar q r.ports.length).onLetters (fun j => L.letter (r.onPorts a j)) := by
      simp only [Row.structuralTensor, Signature.onLetters, ite_eq_left (show
        P.denotation.equalities = true ∧ r.label = P.denotation.right.length from ⟨mode, expected⟩)]
      rfl
    rw [program_run, ite_eq_left label, equalityProgram_run, map_sum, actual]
    refine Eq.trans ?_ (Lettering.equality_onLetters positive (fun j => L.letter (r.onPorts a j))).symm
    refine Finset.sum_congr rfl fun x _ => ?_
    have word : ((r.ports.map fun j => (a j).val).map (valueAt P letters x).run) =
        List.ofFn (fun i => letters (r.onPorts a i) x) := by
      simp only [List.map_map, Function.comp_def, valueAt_run]
      change r.ports.map (fun j => letters (a j) x) =
        List.ofFn ((fun j => letters (a j) x) ∘ r.ports.get)
      rw [← List.map_ofFn, List.ofFn_get]
    rw [word, Fin.prod_ofFn, map_prod]
    exact Finset.prod_congr rfl fun j _ => lift (r.onPorts a j) x

end

end Undec.TileAlgorithm.VariableStructural
