module

public import Undec.Recognition.FromFamily
public import TauCeti.Computability.Primrec.List

/-! A computable finite search space for closed networks of bounded size. -/

@[expose] public section

namespace Undec.Recognition

/-- Labels and ordered port numbers before validating a row. -/
abbrev RawRow := ℕ × List ℕ

/-- A closed network as an edge count and two lists of numbered rows. -/
abbrev RawClosed := ℕ × List RawRow × List RawRow

def rawRow {e : ℕ} (r : Row e) : RawRow :=
  (r.label, r.ports.map Fin.val)

def rawClosed (c : Code) : RawClosed :=
  (c.edgeCount, c.left.map rawRow, c.right.map rawRow)

/-- The maximum arity among the listed tensors, or zero for an empty list. -/
def maxArity (rows : List TensorCode) : ℕ :=
  rows.foldr (fun row bound => max row.1.val bound) 0

private theorem maxArity_ge (rows : List TensorCode) (t : TensorCode) (h : t ∈ rows) :
    t.1.val ≤ maxArity rows := by
  induction rows with
  | nil => simp at h
  | cons a rows ih =>
    rcases List.mem_cons.mp h with rfl | hm
    · exact le_max_left _ _
    · exact (ih hm).trans (le_max_right _ _)

private theorem maxArity_primrec : Primrec maxArity := by
  have pnatVal : Primrec (PNat.val : ℕ+ → ℕ) :=
    (Primrec.succ.comp Primrec.encode).of_eq fun x => Nat.succ_pred_eq_of_pos x.pos
  exact Primrec.list_foldr Primrec.id (Primrec.const 0)
    (Primrec.nat_max.comp (pnatVal.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))
      (Primrec.snd.comp Primrec.snd)).to₂

private theorem port_length_le_maxArity (s : Setting) (code : SetCode) {e : ℕ} (r : Row e)
    (h : r.Valid (s.palette code).left) : r.ports.length ≤ maxArity code.1 := by
  rw [s.palette_left] at h
  obtain ⟨j, harity⟩ := h
  obtain ⟨t, ht, heq⟩ := List.mem_map.mp (List.get_mem _ ⟨r.label, j⟩)
  rw [harity, ← heq]
  exact maxArity_ge _ _ ht

private theorem sidePorts_length {e : ℕ} (rows : List (Row e))
    (count : ∀ edge : Fin e, (sidePorts rows).count edge = 1) :
    (sidePorts rows).length = e := by
  have perm : (sidePorts rows).Perm (List.finRange e) :=
    List.perm_iff_count.mpr fun i => (count i).trans (List.count_finRange i).symm
  simpa using perm.length_eq

private theorem closed_left_length {s : Setting} {code : SetCode} {c : Code}
    (h : c.IsNetwork (s.palette code)) : (sidePorts c.left).length = c.edgeCount :=
  sidePorts_length _ fun edge => by simpa [h.1] using (h.2.1.2.2 edge).1

private theorem closed_right_length {s : Setting} {code : SetCode} {c : Code}
    (h : c.IsNetwork (s.palette code)) : (sidePorts c.right).length = c.edgeCount :=
  sidePorts_length _ fun edge => by simpa [h.1] using (h.2.1.2.2 edge).2.1

/-- The edge bound uses only the finite constraint arities, even with implicit
equalities of arbitrary positive arity. -/
theorem edgeCount_le {s : Setting} {code : SetCode} {c : Code}
    (h : c.IsNetwork (s.palette code)) (b : ℕ) (hb : c.left.length + c.right.length ≤ b) :
    c.edgeCount ≤ b * maxArity code.1 := by
  rw [← closed_left_length h, sidePorts, List.length_flatMap]
  have sumBound := List.sum_le_length_nsmul (c.left.map (fun r => r.ports.length)) (maxArity code.1)
    (by
      intro k hk
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hk
      exact port_length_le_maxArity s code r (h.2.1.1 r hr))
  simp only [List.length_map, nsmul_eq_mul] at sumBound
  have hleft : c.left.length ≤ b := by omega
  exact sumBound.trans (Nat.mul_le_mul_right _ hleft)

private theorem row_length_le_side {e : ℕ} {rows : List (Row e)} {r : Row e} (h : r ∈ rows) :
    r.ports.length ≤ (sidePorts rows).length := by
  obtain ⟨before, after, rfl⟩ := List.append_of_mem h
  simp only [sidePorts, List.flatMap_append, List.flatMap_cons, List.length_append]
  omega

private theorem right_label_le (s : Setting) (code : SetCode) {e : ℕ} (r : Row e)
    (h : r.ValidStructural (s.palette code)) : r.label ≤ code.2.length := by
  have legal : r.label < (s.palette code).right.length + (if (s.palette code).equalities then 1 else 0) := by
    rcases h with ⟨lt, _⟩ | ⟨heq, hlabel, _⟩
    · exact lt.trans_le (Nat.le_add_right _ _)
    · simp [heq, hlabel]
  have bound : (s.palette code).right.length + (if (s.palette code).equalities then 1 else 0) ≤
      code.2.length + 1 := by
    cases hs : s.framework <;> simp [Setting.palette, hs]
  exact Nat.lt_succ_iff.mp (legal.trans_le bound)

/-- Enumerate all words of length at most the limit over a finite list of choices. -/
def boundedLists {A : Type*} (choices : List A) (limit : ℕ) : List (List A) :=
  (List.range (limit + 1)).flatMap fun n => (List.replicate n choices).sections

theorem mem_boundedLists {A : Type*} {choices word : List A} {limit : ℕ} :
    word ∈ boundedLists choices limit ↔ word.length ≤ limit ∧ ∀ x ∈ word, x ∈ choices := by
  have sections (n : ℕ) :
      word ∈ (List.replicate n choices).sections ↔ word.length = n ∧ ∀ x ∈ word, x ∈ choices := by
    rw [List.mem_sections]
    induction word generalizing n with
    | nil => cases n <;> simp
    | cons x xs ih =>
      cases n <;> simp [List.replicate_succ, ih, and_left_comm, and_comm]
  simp only [boundedLists, List.mem_flatMap, List.mem_range, sections]
  constructor
  · rintro ⟨n, hn, rfl, h⟩
    exact ⟨by omega, h⟩
  · rintro ⟨h, hall⟩
    exact ⟨word.length, by omega, rfl, hall⟩

theorem boundedLists_primrec {A : Type*} [Primcodable A] :
    Primrec₂ (boundedLists : List A → ℕ → List (List A)) :=
  (Primrec.list_flatMap (Primrec.list_range.comp (Primrec.succ.comp Primrec.snd))
    (Primrec.list_sections.comp
      (Primrec.list_replicate.comp Primrec.snd (Primrec.fst.comp Primrec.fst))).to₂).to₂

/-- All raw candidates with the edge and vertex bounds, over the available labels. -/
def boundedCandidates (input : SetCode × ℕ) : List RawClosed :=
  let (code, b) := input
  (List.range (b * maxArity code.1 + 1)).flatMap fun e =>
    let ports := boundedLists (List.range e) e
    let left := boundedLists (List.range code.1.length ×ˢ ports) b
    let right := boundedLists (List.range (code.2.length + 1) ×ˢ ports) b
    left.flatMap fun l => right.map fun r => (e, l, r)

theorem boundedCandidates_primrec : Primrec boundedCandidates := by
  open Primrec in
  have edges : Primrec fun input : SetCode × ℕ => input.2 * maxArity input.1.1 :=
    nat_mul.comp snd (maxArity_primrec.comp (fst.comp fst))
  let Params := (SetCode × ℕ) × ℕ
  have ports : Primrec fun a : Params => boundedLists (List.range a.2) a.2 :=
    boundedLists_primrec.comp (list_range.comp snd) snd
  have limit : Primrec fun a : Params => a.1.2 := snd.comp fst
  have leftLabels : Primrec fun a : Params => List.range a.1.1.1.length :=
    list_range.comp (list_length.comp (fst.comp (fst.comp fst)))
  have rightLabels : Primrec fun a : Params => List.range (a.1.1.2.length + 1) :=
    list_range.comp (succ.comp (list_length.comp (snd.comp (fst.comp fst))))
  have leftRows := boundedLists_primrec.comp (list_product.comp leftLabels ports) limit
  have rightRows := boundedLists_primrec.comp (list_product.comp rightLabels ports) limit
  have pairs : Primrec fun a : Params =>
      (boundedLists (List.range a.1.1.1.length ×ˢ boundedLists (List.range a.2) a.2) a.1.2).flatMap
        (fun l => (boundedLists (List.range (a.1.1.2.length + 1) ×ˢ
          boundedLists (List.range a.2) a.2) a.1.2).map fun r => (a.2, l, r)) :=
    list_flatMap leftRows (list_map (rightRows.comp fst)
      ((snd.comp (fst.comp fst)).pair ((snd.comp fst).pair snd)).to₂).to₂
  exact list_flatMap (list_range.comp (succ.comp edges)) pairs.to₂

theorem rawClosed_mem_boundedCandidates {s : Setting} {code : SetCode} {c : Code}
    (h : c.IsNetwork (s.palette code)) (b : ℕ) (hb : c.left.length + c.right.length ≤ b) :
    rawClosed c ∈ boundedCandidates (code, b) := by
  unfold boundedCandidates rawClosed
  apply List.mem_flatMap.mpr
  refine ⟨c.edgeCount, List.mem_range.mpr (Nat.lt_succ_of_le (edgeCount_le h b hb)), ?_⟩
  have legalPorts (rows : List (Row c.edgeCount)) (hlength : (sidePorts rows).length = c.edgeCount)
      (r : Row c.edgeCount) (hr : r ∈ rows) :
      r.ports.map Fin.val ∈ boundedLists (List.range c.edgeCount) c.edgeCount := by
    refine mem_boundedLists.mpr ⟨?_, ?_⟩
    · simpa [hlength] using row_length_le_side hr
    · intro p hp
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
      exact List.mem_range.mpr i.isLt
  apply List.mem_flatMap.mpr
  refine ⟨c.left.map rawRow, mem_boundedLists.mpr ⟨by simp; omega, ?_⟩, ?_⟩
  · intro r hr
    obtain ⟨source, hsource, rfl⟩ := List.mem_map.mp hr
    obtain ⟨hlabel, _⟩ := h.2.1.1 source hsource
    rw [s.palette_left, List.length_map] at hlabel
    exact List.mem_product.mpr ⟨List.mem_range.mpr hlabel,
      legalPorts c.left (closed_left_length h) source hsource⟩
  · apply List.mem_map.mpr
    refine ⟨c.right.map rawRow, mem_boundedLists.mpr ⟨by simp; omega, ?_⟩, rfl⟩
    intro r hr
    obtain ⟨source, hsource, rfl⟩ := List.mem_map.mp hr
    exact List.mem_product.mpr ⟨List.mem_range.mpr (Nat.lt_succ_of_le
      (right_label_le s code source (h.2.1.2.1 source hsource))),
      legalPorts c.right (closed_right_length h) source hsource⟩

/-- A raw closed network witnesses failure of vanishing at a given label. -/
def VanishingWitness (s : Setting) (target : SetCode × ℕ) (raw : RawClosed) : Prop :=
  ∃ c : Code, rawClosed c = raw ∧ c.IsNetwork (s.palette target.1) ∧
    c.Contains target.2 ∧ holant (s.palette target.1) c ≠ 0

private theorem computable_exists_in_list {A B : Type*} [Primcodable A] [Primcodable B]
    {ls : A → List B} (hls : Computable ls) {test : A × B → Prop} (htest : ComputablePred test) :
    ComputablePred fun a => ∃ x ∈ ls a, test (a, x) := by
  classical
  have htest' : ComputablePred fun x : (A × ℕ) × B => test (x.1.1, x.2) :=
    ((htest.decide.comp ((Computable.fst.comp Computable.fst).pair Computable.snd)).computablePred).of_eq
      fun _ => by simp
  have hget : ComputablePred fun ai : A × ℕ =>
      ∃ x, (ls ai.1)[ai.2]? = some x ∧ test (ai.1, x) :=
    ComputablePred.exists_eq_some_and
      (Primrec.list_getElem?.to_comp.comp (hls.comp Computable.fst) Computable.snd) htest'
  have hbounded := ComputablePred.exists_lt
    (p := fun a i => ∃ x, (ls a)[i]? = some x ∧ test (a, x)) hget
  refine ((hbounded.decide.comp (Computable.id.pair
    (Primrec.list_length.to_comp.comp hls))).computablePred).of_eq fun a => ?_
  constructor
  · rintro ⟨i, _, x, hix, h⟩
    exact ⟨x, List.mem_of_getElem? hix, h⟩
  · rintro ⟨x, hx, h⟩
    obtain ⟨i, hi, hix⟩ := List.mem_iff_getElem.mp hx
    exact ⟨i, hi, x, List.getElem?_eq_some_iff.mpr ⟨hi, hix⟩, h⟩

/-- A computable witness-size bound would decide vanishing for a computable
collection of signature sets with designated labels. -/
theorem noComputableWitnessBound_at (s : Setting)
    (test : ComputablePred fun x : (SetCode × ℕ) × RawClosed => VanishingWitness s x.1 x.2)
    {α : Type} [Primcodable α] {target : α → SetCode × ℕ} (htarget : Computable target)
    (undecidable : ¬ ComputablePred fun a => (s.palette (target a).1).Vanishes (target a).2) :
    ¬ ∃ bound : α → ℕ, Computable bound ∧
      ∀ a, let S := s.palette (target a).1
        ¬ S.Vanishes (target a).2 →
        ∃ c : Code, c.IsNetwork S ∧ c.Contains (target a).2 ∧ holant S c ≠ 0 ∧
          c.left.length + c.right.length ≤ bound a := by
  classical
  rintro ⟨bound, hbound, complete⟩
  let candidates (a : α) := boundedCandidates ((target a).1, bound a)
  have hcandidates : Computable candidates :=
    boundedCandidates_primrec.to_comp.comp ((Computable.fst.comp htarget).pair hbound)
  have htest : ComputablePred fun x : α × RawClosed => VanishingWitness s (target x.1) x.2 :=
    ((test.decide.comp ((htarget.comp Computable.fst).pair Computable.snd)).computablePred).of_eq
      fun _ => by simp
  have hsearch := computable_exists_in_list hcandidates htest
  apply undecidable
  refine hsearch.not.of_eq fun a => ?_
  rw [← not_iff_not]
  simp only [not_not]
  constructor
  · rintro ⟨raw, _, c, _, hnetwork, contains, hnonzero⟩ vanishes
    exact hnonzero (vanishes c hnetwork contains)
  · intro nonvanishing
    obtain ⟨c, hnetwork, hcontains, hnonzero, hsize⟩ := complete a nonvanishing
    have hmem : rawClosed c ∈ candidates a := rawClosed_mem_boundedCandidates hnetwork (bound a) hsize
    exact ⟨rawClosed c, hmem, c, rfl, hnetwork, hcontains, hnonzero⟩

/-- The witness-size result for a switch at the first label. -/
theorem noComputableWitnessBound (s : Setting)
    (test : ComputablePred fun x : (SetCode × ℕ) × RawClosed => VanishingWitness s x.1 x.2)
    {α : Type} [Primcodable α] {code : α → SetCode} (hcode : Computable code)
    (undecidable : ¬ ComputablePred fun a => (s.palette (code a)).Vanishes 0) :
    ¬ ∃ bound : α → ℕ, Computable bound ∧
      ∀ a, let S := s.palette (code a)
        ¬ S.Vanishes 0 →
        ∃ c : Code, c.IsNetwork S ∧ c.Contains 0 ∧ holant S c ≠ 0 ∧
          c.left.length + c.right.length ≤ bound a :=
  noComputableWitnessBound_at s test (hcode.pair (Computable.const 0)) undecidable

/-- Once the raw witness test is computable, a bound for any switch family would
turn the certified finite search into a decision procedure for its word problem. -/
theorem noComputableBound_of_witnessTest (s : Setting)
    (test : ComputablePred fun x : (SetCode × ℕ) × RawClosed => VanishingWitness s x.1 x.2) :
    NoComputableBoundStatement s := by
  intro n relators member family
  refine noComputableWitnessBound_at s test family.computable fun decides => family.undecidable ?_
  exact (decides.of_eq family.vanishes_switch_iff).not.of_eq fun _ => not_not

end Undec.Recognition
