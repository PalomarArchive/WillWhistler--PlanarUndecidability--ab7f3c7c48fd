module

public import Undec.Recognition.RawPlanarity
public import Undec.Recognition.Radix
public import Undec.Recognition.ValueArithmetic
public import TauCeti.Computability.Primrec.Bitwise

/-! Exact primitive-recursive evaluation of validated raw networks. -/

@[expose] public section

namespace Undec.Recognition.RawClosed

open MapTables (entry entry_primrec)

private theorem getD_primrec {A : Type*} [Primcodable A] (fallback : A) :
    Primrec₂ (fun (xs : List A) i => xs.getD i fallback) :=
  (Primrec.option_getD.comp Primrec.list_getElem? (Primrec.const fallback)).to₂.of_eq
    fun _ _ => List.getD_eq_getElem?_getD.symm

private def colour (q number port : ℕ) : ℕ := number / q ^ port % q

private theorem colour_primrec (q : ℕ) : Primrec₂ (colour q) :=
  (Primrec.nat_mod.comp (Primrec.nat_div.comp Primrec.fst
    (Primrec.nat_pow.comp (Primrec.const q) Primrec.snd)) (Primrec.const q)).to₂

private def rowIndex (q number : ℕ) (ps : List ℕ) : ℕ :=
  radixIndex q (ps.map (colour q number))

private theorem rowIndex_primrec (q : ℕ) : Primrec₂ (rowIndex q) :=
  ((radixIndex_primrec q).comp (Primrec.list_map Primrec.snd
    ((colour_primrec q).comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂)).to₂

private def listedValue {K : Type} [Zero K] (q : ℕ) (entries : List K)
    (rows : List TensorCode) (number : ℕ) (r : RawRow) : K :=
  let tensor := rows.getD r.1 (1, [])
  entries.getD (entry tensor.2 (rowIndex q number r.2)) 0

private theorem listedValue_primrec {K : Type} [Zero K] [Primcodable K] (q : ℕ) (entries : List K) :
    Primrec fun a : List TensorCode × ℕ × RawRow => listedValue q entries a.1 a.2.1 a.2.2 := by
  open Primrec in
  let Input := List TensorCode × ℕ × RawRow
  have table : Primrec fun a : Input => (a.1.getD a.2.2.1 (1, [])).2 :=
    snd.comp ((getD_primrec (1, [])).comp fst (fst.comp (snd.comp snd)))
  have index : Primrec fun a : Input => rowIndex q a.2.1 a.2.2.2 :=
    (rowIndex_primrec q).comp (fst.comp snd) (snd.comp (snd.comp snd))
  exact (getD_primrec 0).comp (const entries) (entry_primrec.comp table index)

private def EqualPorts (q number : ℕ) (ps : List ℕ) : Prop :=
  ∀ a ∈ ps, ∀ b ∈ ps, colour q number a = colour q number b

private instance (q number : ℕ) (ps : List ℕ) : Decidable (EqualPorts q number ps) := by
  unfold EqualPorts
  infer_instance

private theorem equalPorts_primrec (q : ℕ) : PrimrecRel (EqualPorts q) := by
  open Primrec in
  let Input := ℕ × List ℕ
  have coloured : PrimrecRel fun (b : ℕ) (p : ℕ × Input) => colour q p.2.1 p.1 = colour q p.2.1 b :=
    Primrec.eq.comp
      ((colour_primrec q).comp (fst.comp (snd.comp snd)) (fst.comp snd))
      ((colour_primrec q).comp (fst.comp (snd.comp snd)) fst)
  have all : PrimrecRel fun (a : ℕ) (p : Input) =>
      ∀ b ∈ p.2, colour q p.1 a = colour q p.1 b :=
    coloured.forall_mem_list.comp (snd.comp snd) Primrec.id
  exact all.forall_mem_list.comp snd Primrec.id

private def structuralValue {K : Type} [Zero K] [One K] (s : Setting) (entries : List K)
    (rows : List TensorCode) (number : ℕ) (r : RawRow) : K :=
  match s.framework with
  | .bipartite => listedValue s.domain entries rows number r
  | .holant | .csp => if EqualPorts s.domain number r.2 then 1 else 0

private theorem structuralValue_primrec {K : Type} [Zero K] [One K] [Primcodable K]
    (s : Setting) (entries : List K) :
    Primrec fun a : List TensorCode × ℕ × RawRow => structuralValue s entries a.1 a.2.1 a.2.2 := by
  have equal : Primrec fun a : List TensorCode × ℕ × RawRow =>
      if EqualPorts s.domain a.2.1 a.2.2.2 then (1 : K) else 0 :=
    Primrec.ite ((equalPorts_primrec s.domain).comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))) (Primrec.const 1) (Primrec.const 0)
  cases hs : s.framework <;> simp only [structuralValue, hs]
  · exact listedValue_primrec s.domain entries
  · exact equal
  · exact equal

private def weight {K : Type} [CommSemiring K] (s : Setting) (entries : List K)
    (code : SetCode) (raw : RawClosed) (number : ℕ) : K :=
  (raw.2.1.map (listedValue s.domain entries code.1 number)).prod *
    (raw.2.2.map (structuralValue s entries code.2 number)).prod

/-- Sum over the base-`q` encodings of the edge-state tuples. -/
@[no_expose]
def value {K : Type} [CommSemiring K] (s : Setting) (entries : List K)
    (code : SetCode) (raw : RawClosed) : K :=
  ((List.range (s.domain ^ raw.1)).map (weight s entries code raw)).sum

theorem value_primrec {K : Type} [CommSemiring K] [Primcodable K] (s : Setting) (entries : List K)
    (add : Primrec₂ ((· + ·) : K → K → K)) (mul : Primrec₂ ((· * ·) : K → K → K)) :
    Primrec₂ (value s entries) := by
  open Primrec in
  let Input := SetCode × RawClosed × ℕ
  have prod : Primrec (List.prod : List K → K) :=
    list_foldr Primrec.id (const 1) (mul.comp (fst.comp snd) (snd.comp snd)).to₂
  have leftRows : Primrec fun a : Input => a.2.1.2.1 := fst.comp (snd.comp (fst.comp snd))
  have rightRows : Primrec fun a : Input => a.2.1.2.2 := snd.comp (snd.comp (fst.comp snd))
  have assn : Primrec fun a : Input × RawRow => a.1.2.2 := snd.comp (snd.comp fst)
  have evalLeft : Primrec₂ fun (a : Input) row =>
      listedValue s.domain entries a.1.1 a.2.2 row :=
    ((listedValue_primrec s.domain entries).comp
      ((fst.comp (fst.comp fst)).pair (assn.pair snd))).to₂
  have evalRight : Primrec₂ fun (a : Input) row =>
      structuralValue s entries a.1.2 a.2.2 row :=
    ((structuralValue_primrec s entries).comp
      ((snd.comp (fst.comp fst)).pair (assn.pair snd))).to₂
  have hweight : Primrec fun a : Input => weight s entries a.1 a.2.1 a.2.2 :=
    mul.comp (prod.comp (list_map leftRows evalLeft)) (prod.comp (list_map rightRows evalRight))
  have localWeight : Primrec₂ fun (a : SetCode × RawClosed) n => weight s entries a.1 a.2 n :=
    (hweight.comp ((fst.comp fst).pair ((snd.comp fst).pair snd))).to₂
  exact ((list_sum_of_add add).comp
    (list_map (list_range.comp (nat_pow.comp (const s.domain) (fst.comp snd))) localWeight)).to₂

private theorem colour_of_state {q e : ℕ} (state : Fin e → Fin q) (edge : Fin e) :
    colour q (finFunctionFinEquiv state).val edge.val = (state edge).val := by
  exact congrArg Fin.val (congrFun (finFunctionFinEquiv.symm_apply_apply state) edge)

private theorem rowIndex_eq {q e : ℕ} (r : Row e) (state : Fin e → Fin q) :
    rowIndex q (finFunctionFinEquiv state).val (rawRow r).2 =
      (finFunctionFinEquiv (fun i => state (r.ports.get i))).val := by
  unfold rowIndex
  simp only [rawRow, List.map_map, Function.comp_def, colour_of_state]
  rw [← radixIndex_ofFn]
  congr 1
  calc
    _ = (List.ofFn r.ports.get).map (fun x => (state x).val) := by rw [List.ofFn_get]
    _ = _ := List.map_ofFn

private theorem listedValue_eq {K : Type} [CommSemiring K] (s : Setting) (entries : List K)
    (rows : List TensorCode) {e : ℕ} (r : Row e) (state : Fin e → Fin s.domain)
    (h : r.Valid (rows.map (s.tensorWithEntries entries))) :
    listedValue s.domain entries rows (finFunctionFinEquiv state).val (rawRow r) =
      rowValue (rows.map (s.tensorWithEntries entries)) state r := by
  obtain ⟨hlabel, harity⟩ := h
  have label : r.label < rows.length := by simpa using hlabel
  have arity : r.ports.length = rows[r.label].1.val := by
    simpa only [List.get_eq_getElem, List.getElem_map, Setting.tensorWithEntries] using harity
  have index (n : ℕ) (heq : r.ports.length = n) :
      (finFunctionFinEquiv (fun i : Fin n => state (r.ports.get (i.cast heq.symm)))).val =
        (finFunctionFinEquiv (fun i => state (r.ports.get i))).val := by subst n; rfl
  have evaluate (sig : Signature K s.domain)
      (hesig : sig = s.tensorWithEntries entries rows[r.label])
      (hearity : r.ports.length = sig.arity) :
      entries.getD (entry rows[r.label].2 (finFunctionFinEquiv
        (fun i => state (r.ports.get i))).val) 0 =
        sig.table (fun i => state (r.ports.get (i.cast hearity.symm))) := by
    subst sig
    exact congrArg (fun n => entries.getD (entry rows[r.label].2 n) 0) (index _ arity).symm
  unfold listedValue
  rw [rowIndex_eq]
  change entries.getD (entry (rows.getD r.label (1, [])).2
    (finFunctionFinEquiv (fun i => state (r.ports.get i))).val) 0 = _
  rw [List.getD_eq_getElem _ _ label]
  simp only [rowValue, dite_eq_left hlabel, dite_eq_left harity]
  exact evaluate _ (by simp) harity

private theorem equalPorts_of_state {q e : ℕ} (r : Row e) (state : Fin e → Fin q) :
    EqualPorts q (finFunctionFinEquiv state).val (rawRow r).2 ↔
      ∀ a ∈ r.ports, ∀ b ∈ r.ports, state a = state b := by
  simp only [EqualPorts, rawRow, List.forall_mem_map, colour_of_state, Fin.val_inj]

private theorem equalityRowValue {K : Type} [CommSemiring K] {q e n : ℕ}
    (state : Fin e → Fin q) (r : Row e) (label : r.label = 0) (arity : r.ports.length = n) :
    rowValue [equality K q n] state r =
      if ∀ a ∈ r.ports, ∀ b ∈ r.ports, state a = state b then 1 else 0 := by
  subst n
  obtain ⟨tag, ports⟩ := r
  change tag = 0 at label
  subst tag
  have hlabel : 0 < [equality K q ports.length].length := Nat.zero_lt_one
  have harity : ports.length = ([equality K q ports.length].get ⟨0, hlabel⟩).arity := rfl
  simp only [rowValue, dite_eq_left hlabel, dite_eq_left harity]
  change (if ∀ i j : Fin ports.length, state (ports.get i) = state (ports.get j) then 1 else 0) =
    if ∀ a ∈ ports, ∀ b ∈ ports, state a = state b then (1 : K) else 0
  congr 1
  apply propext
  constructor
  · intro h a ha b hb
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp ha
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hb
    exact h i j
  · intro h i j
    exact h _ (List.get_mem _ i) _ (List.get_mem _ j)

private theorem structuralValue_eq {K : Type} [CommSemiring K] (s : Setting) (entries : List K)
    (code : SetCode) {e : ℕ} (r : Row e) (state : Fin e → Fin s.domain)
    (h : r.ValidStructural (s.paletteWithEntries entries code)) :
    structuralValue s entries code.2 (finFunctionFinEquiv state).val (rawRow r) =
      Undec.structuralValue (s.paletteWithEntries entries code) state r := by
  cases hs : s.framework
  · have valid : r.Valid (code.2.map (s.tensorWithEntries entries)) := by
      simpa [Row.ValidStructural, Setting.paletteWithEntries, hs] using h
    simp only [structuralValue, Undec.structuralValue, Setting.paletteWithEntries, hs,
      Bool.false_eq_true, false_and, ite_false]
    exact listedValue_eq s entries code.2 r state valid
  · have valid : r.Valid [equality K s.domain 2] := by
      simpa [Row.ValidStructural, Setting.paletteWithEntries, binaryEqualityPalette, hs] using h
    obtain ⟨hlabel, harity⟩ := valid
    have label : r.label = 0 := by simpa using hlabel
    have arity : r.ports.length = 2 := by simpa [equality] using harity
    simp only [structuralValue, Undec.structuralValue, Setting.paletteWithEntries, hs,
      binaryEqualityPalette, Bool.false_eq_true, false_and, ite_false, equalPorts_of_state]
    exact (equalityRowValue state r label arity).symm
  · have implicit : r.label = 0 ∧ r.ports ≠ [] := by
      simpa [Row.ValidStructural, Row.Valid, Setting.paletteWithEntries, allEqualitiesPalette, hs] using h
    simp only [structuralValue, Undec.structuralValue, Setting.paletteWithEntries, hs,
      allEqualitiesPalette, implicit.1, List.length_nil, and_self, ite_true, equalPorts_of_state]

theorem value_rawClosed {K : Type} [CommSemiring K] (s : Setting) (entries : List K) (code : SetCode)
    (c : Code) (h : c.WellFormed (s.paletteWithEntries entries code)) :
    value s entries code (rawClosed c) = holant (s.paletteWithEntries entries code) c := by
  have left : (s.paletteWithEntries entries code).left = code.1.map (s.tensorWithEntries entries) := by
    cases hs : s.framework <;>
      simp [Setting.paletteWithEntries, hs, binaryEqualityPalette, allEqualitiesPalette]
  let reach : Fin (s.domain ^ c.edgeCount) → K := fun i => weight s entries code (rawClosed c) i.val
  have linearize : (List.finRange (s.domain ^ c.edgeCount)).map Fin.val = List.range (s.domain ^ c.edgeCount) := by
    apply List.ext_getElem
    · simp
    · intro j hj hk
      simp
  calc
    value s entries code (rawClosed c) = ∑ i : Fin (s.domain ^ c.edgeCount), reach i := by
      unfold value
      change ((List.range (s.domain ^ c.edgeCount)).map (weight s entries code (rawClosed c))).sum = _
      rw [← linearize, List.map_map, ← List.ofFn_eq_map, Fin.sum_ofFn]
      rfl
    _ = ∑ state : Fin c.edgeCount → Fin s.domain, reach (finFunctionFinEquiv state) :=
      (Equiv.sum_comp finFunctionFinEquiv reach).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro state _
      simp only [reach, weight, rawClosed, List.map_map, Function.comp_def, Code.weight]
      congr 1
      · rw [left]
        congr 1
        apply List.map_congr_left
        intro r hr
        exact listedValue_eq s entries code.1 r state (by simpa only [← left] using h.1 r hr)
      · congr 1
        exact List.map_congr_left fun r hr => structuralValue_eq s entries code r state (h.2.1 r hr)

end Undec.Recognition.RawClosed
