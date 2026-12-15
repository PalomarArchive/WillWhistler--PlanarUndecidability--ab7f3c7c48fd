module

public import Undec.Recognition.SearchSpace
public import Undec.Recognition.MapTables

/-! Decoding and validating the raw closed-network search space. -/

@[expose] public section

namespace Undec.Recognition

namespace RawClosed

/-- The edge incidences on one side, in row and port order. -/
def ports (rows : List RawRow) : List ℕ :=
  rows.flatMap Prod.snd

theorem ports_primrec : Primrec ports :=
  Primrec.list_flatMap Primrec.id (Primrec.snd.comp Primrec.snd).to₂

private theorem ports_rawRow {e : ℕ} (rows : List (Row e)) :
    ports (rows.map rawRow) = (sidePorts rows).map Fin.val := by
  simp [ports, rawRow, sidePorts, List.flatMap_map, List.map_flatMap]

def decodeRow (e : ℕ) (r : RawRow) : Row e :=
  ⟨r.1, r.2.filterMap fun port => if h : port < e then some ⟨port, h⟩ else none⟩

/-- Interpret the raw closed code. The well-formedness test checks the port bounds
before this interpretation is used. -/
def toCode (raw : RawClosed) : Code :=
  ⟨raw.1, raw.2.1.map (decodeRow raw.1), raw.2.2.map (decodeRow raw.1), []⟩

@[simp] private theorem decodeRow_rawRow {e : ℕ} (r : Row e) : decodeRow e (rawRow r) = r := by
  rcases r with ⟨label, ps⟩
  simp [decodeRow, rawRow, List.filterMap_map]

@[simp] theorem toCode_rawClosed (c : Code) (h : c.legs = []) : toCode (rawClosed c) = c := by
  rcases c with ⟨e, left, right, legs⟩
  change legs = [] at h
  subst legs
  simp [toCode, rawClosed, List.map_map, Function.comp_def]

/-- Every raw port lies in the declared edge range. -/
def InRange (raw : RawClosed) : Prop :=
  (∀ a ∈ ports raw.2.1, a < raw.1) ∧ ∀ a ∈ ports raw.2.2, a < raw.1

theorem inRange_primrec : PrimrecPred InRange := by
  have bounded := Primrec.nat_lt.forall_mem_list
  exact (bounded.comp (ports_primrec.comp (Primrec.fst.comp Primrec.snd)) Primrec.fst).and
    (bounded.comp (ports_primrec.comp (Primrec.snd.comp Primrec.snd)) Primrec.fst)

theorem inRange_rawClosed (c : Code) : InRange (rawClosed c) := by
  unfold InRange
  change (∀ a ∈ ports (c.left.map rawRow), a < c.edgeCount) ∧
    ∀ a ∈ ports (c.right.map rawRow), a < c.edgeCount
  simp [ports_rawRow]

private theorem rawRow_decodeRow (e : ℕ) (r : RawRow) (h : ∀ p ∈ r.2, p < e) :
    rawRow (decodeRow e r) = r := by
  rcases r with ⟨label, ps⟩
  suffices (ps.filterMap fun p => if h : p < e then some (⟨p, h⟩ : Fin e) else none).map Fin.val =
      ps by simpa [rawRow, decodeRow] using this
  rw [List.map_filterMap]
  have simplify : (fun p => (if h : p < e then some (⟨p, h⟩ : Fin e) else none).map Fin.val) =
      (fun p => if p < e then some p else none) := by
    funext p
    split_ifs <;> rfl
  rw [simplify]
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have hp : p < e := h p (by simp)
    simp [hp, ih (fun a ha => h a (by simp [ha]))]

theorem rawClosed_toCode (raw : RawClosed) (h : InRange raw) : rawClosed raw.toCode = raw := by
  rcases raw with ⟨e, left, right⟩
  simp only [toCode, rawClosed, Prod.mk.injEq, true_and, List.map_map]
  have leftEq : left.map (rawRow ∘ decodeRow e) = left.map id :=
    List.map_congr_left (fun r hr =>
      rawRow_decodeRow e r fun p hp => h.1 p (List.mem_flatMap.mpr ⟨r, hr, hp⟩))
  have rightEq : right.map (rawRow ∘ decodeRow e) = right.map id :=
    List.map_congr_left (fun r hr =>
      rawRow_decodeRow e r fun p hp => h.2 p (List.mem_flatMap.mpr ⟨r, hr, hp⟩))
  exact ⟨by simpa only [List.map_id] using leftEq, by simpa only [List.map_id] using rightEq⟩

/-- Arity lists and the mode of the structural side. -/
abbrev Rules := List ℕ × List ℕ × Bool

def arities (rows : List TensorCode) : List ℕ := rows.map fun t => t.1.val

theorem arities_primrec : Primrec arities := by
  have pnatVal : Primrec (PNat.val : ℕ+ → ℕ) :=
    (Primrec.succ.comp Primrec.encode).of_eq fun x => Nat.succ_pred_eq_of_pos x.pos
  exact Primrec.list_map Primrec.id (pnatVal.comp (Primrec.fst.comp Primrec.snd)).to₂

def rules (s : Setting) (code : SetCode) : Rules :=
  match s.framework with
  | .bipartite => (arities code.1, arities code.2, false)
  | .holant => (arities code.1, [2], false)
  | .csp => (arities code.1, [], true)

theorem rules_primrec (s : Setting) : Primrec (rules s) := by
  unfold rules
  cases s.framework
  · exact (arities_primrec.comp Primrec.fst).pair
      ((arities_primrec.comp Primrec.snd).pair (Primrec.const false))
  · exact (arities_primrec.comp Primrec.fst).pair (Primrec.const ([2], false))
  · exact (arities_primrec.comp Primrec.fst).pair (Primrec.const ([], true))

theorem rules_eq (s : Setting) (code : SetCode) :
    rules s code = ((s.palette code).left.map Signature.arity, (s.palette code).right.map Signature.arity,
      (s.palette code).equalities) := by
  cases hs : s.framework <;> simp [hs, rules, arities, Setting.palette, Setting.tensor, equality,
    List.map_map, Function.comp_def]

def rowValid (arities : List ℕ) (r : RawRow) : Prop :=
  arities[r.1]? = some r.2.length

private theorem rowValid_primrec : PrimrecRel (fun r lengths => rowValid lengths r) :=
  Primrec.eq.comp
    (Primrec.list_getElem?.comp Primrec.snd (Primrec.fst.comp Primrec.fst))
    (Primrec.option_some.comp (Primrec.list_length.comp (Primrec.snd.comp Primrec.fst)))

def structuralValid (rules : List ℕ × Bool) (r : RawRow) : Prop :=
  rowValid rules.1 r ∨ (rules.2 = true ∧ r.1 = rules.1.length ∧ r.2 ≠ [])

private theorem structuralValid_primrec : PrimrecRel (fun r rs => structuralValid rs r) :=
  (rowValid_primrec.comp Primrec.fst (Primrec.fst.comp Primrec.snd)).or
    ((Primrec.eq.comp (Primrec.snd.comp Primrec.snd) (Primrec.const true)).and
      ((Primrec.eq.comp (Primrec.fst.comp Primrec.fst)
        (Primrec.list_length.comp (Primrec.fst.comp Primrec.snd))).and
        (Primrec.eq.comp (Primrec.snd.comp Primrec.fst) (Primrec.const [])).not))

private theorem listCount_primrec : Primrec₂ (fun xs (d : ℕ) => List.count d xs) :=
  (Primrec.list_length.comp Primrec.eq.listFilter).to₂.of_eq fun _ _ =>
    List.count_eq_length_filter.symm

/-- Validate the arities and unit incidence of each edge number. -/
def WellFormed (rules : Rules) (raw : RawClosed) : Prop :=
  raw.InRange ∧ (∀ r ∈ raw.2.1, rowValid rules.1 r) ∧
    (∀ r ∈ raw.2.2, structuralValid rules.2 r) ∧
    ∀ d < raw.1, (ports raw.2.1).count d = 1 ∧ (ports raw.2.2).count d = 1

theorem wellFormed_primrec : PrimrecRel (fun (r : RawClosed) (rules : Rules) => r.WellFormed rules) := by
  open Primrec in
  have left : PrimrecPred fun a : RawClosed × Rules => ∀ r ∈ a.1.2.1, rowValid a.2.1 r :=
    rowValid_primrec.forall_mem_list.comp (fst.comp (snd.comp fst)) (fst.comp snd)
  have right : PrimrecPred fun a : RawClosed × Rules => ∀ r ∈ a.1.2.2, structuralValid a.2.2 r :=
    structuralValid_primrec.forall_mem_list.comp (snd.comp (snd.comp fst)) (snd.comp snd)
  let Params := RawClosed × Rules
  have leftCount : Primrec fun a : ℕ × Params => (ports a.2.1.2.1).count a.1 :=
    listCount_primrec.comp (ports_primrec.comp (fst.comp (snd.comp (fst.comp snd)))) fst
  have rightCount : Primrec fun a : ℕ × Params => (ports a.2.1.2.2).count a.1 :=
    listCount_primrec.comp (ports_primrec.comp (snd.comp (snd.comp (fst.comp snd)))) fst
  have unit : PrimrecRel fun d (a : Params) =>
      (ports a.1.2.1).count d = 1 ∧ (ports a.1.2.2).count d = 1 :=
    (Primrec.eq.comp leftCount (const 1)).and (Primrec.eq.comp rightCount (const 1))
  have counted : PrimrecPred fun a : Params => ∀ d < a.1.1,
      (ports a.1.2.1).count d = 1 ∧ (ports a.1.2.2).count d = 1 :=
    (unit.forall_mem_list.comp (list_range.comp (fst.comp fst)) Primrec.id).of_eq
      (fun _ => by simp)
  exact (inRange_primrec.comp fst).and (left.and (right.and counted))

private theorem rowValid_rawRow_iff {K : Type} {q e : ℕ} (list : List (Signature K q))
    (r : Row e) : rowValid (list.map Signature.arity) (rawRow r) ↔ r.Valid list := by
  unfold rowValid Row.Valid
  rw [List.getElem?_eq_some_iff]
  simp only [rawRow, List.length_map, List.getElem_map, List.get_eq_getElem]
  exact exists_congr fun _ => eq_comm

private theorem structuralValid_rawRow_iff {K : Type} {q e : ℕ} (p : Palette K q) (r : Row e) :
    structuralValid (p.right.map Signature.arity, p.equalities) (rawRow r) ↔ r.ValidStructural p := by
  unfold structuralValid Row.ValidStructural
  rw [rowValid_rawRow_iff]
  simp [rawRow]

theorem wellFormed_rawClosed_iff {K : Type} {q : ℕ} (p : Palette K q) (c : Code)
    (closed : c.legs = []) :
    WellFormed (p.left.map Signature.arity, p.right.map Signature.arity, p.equalities) (rawClosed c) ↔
      c.WellFormed p := by
  have incidence (rows : List (Row c.edgeCount)) (d : Fin c.edgeCount) :
      (ports (rows.map rawRow)).count d.val = (sidePorts rows).count d := by
    rw [ports_rawRow, List.count_map_of_injective _ _ Fin.val_injective]
  simp only [WellFormed, inRange_rawClosed, true_and]
  simp only [rawClosed, List.forall_mem_map, Code.WellFormed,
    rowValid_rawRow_iff, structuralValid_rawRow_iff, closed, List.count_nil, Nat.add_zero, zero_le,
    and_true]
  constructor
  · rintro ⟨left, right, counts⟩
    refine ⟨left, right, fun d => ?_⟩
    simpa only [incidence] using counts d.val d.isLt
  · rintro ⟨left, right, counts⟩
    refine ⟨left, right, fun d hd => ?_⟩
    simpa only [incidence c.left ⟨d, hd⟩, incidence c.right ⟨d, hd⟩] using counts ⟨d, hd⟩

theorem wellFormed_iff_toCode (s : Setting) (code : SetCode) (raw : RawClosed) (h : raw.InRange) :
    raw.WellFormed (rules s code) ↔ raw.toCode.WellFormed (s.palette code) := by
  rw [rules_eq]
  simpa only [rawClosed_toCode raw h] using
    wellFormed_rawClosed_iff (s.palette code) raw.toCode rfl

end RawClosed

end Undec.Recognition
