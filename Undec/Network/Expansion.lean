module

public import Undec.Network.Factorization
public import Undec.Network.Lettering
public import Undec.Core.Holant.Bridge.ChallengeVertex

/-! Expanding network values in a lettering. -/

@[expose] public section

namespace Undec

open scoped BigOperators

namespace Row

variable {e q : ℕ}

/-- Restriction of an edge assignment to the ordered ports of a row. -/
def onPorts {A : Type*} (r : Row e) (state : Fin e → A) : Fin r.ports.length → A :=
  state ∘ r.ports.get

/-- The listed tensor of a row, indexed by the ports of the row. -/
noncomputable def listedTensor (side : List (Signature Qbar q)) (r : Row e) : Signature Qbar q where
  arity := r.ports.length
  table := fun state =>
    if hlabel : r.label < side.length then
      let sig := side.get ⟨r.label, hlabel⟩
      if harity : r.ports.length = sig.arity then
        sig.table (fun i => state (i.cast harity.symm))
      else 0
    else 0

/-- The structural tensor of a row, allowing the implicit equality label. -/
noncomputable def structuralTensor (p : Palette Qbar q) (r : Row e) : Signature Qbar q where
  arity := r.ports.length
  table := fun state =>
    if p.equalities = true ∧ r.label = p.right.length then (equality Qbar q r.ports.length).table state
    else (r.listedTensor p.right).table state

@[simp] theorem listedTensor_arity (side : List (Signature Qbar q)) (r : Row e) :
    (r.listedTensor side).arity = r.ports.length := rfl

@[simp] theorem structuralTensor_arity (p : Palette Qbar q) (r : Row e) :
    (r.structuralTensor p).arity = r.ports.length := rfl

theorem listedTensor_eq (side : List (Signature Qbar q)) (r : Row e)
    (h : r.label < side.length) (harity : r.ports.length = (side.get ⟨r.label, h⟩).arity) :
    r.listedTensor side = side.get ⟨r.label, h⟩ := by
  simp only [listedTensor, dite_eq_left h, dite_eq_left harity]
  suffices ∀ (S : Signature Qbar q) (n : ℕ) (heq : n = S.arity),
      (⟨n, fun state => S.table (fun i => state (i.cast heq.symm))⟩ : Signature Qbar q) = S
    from this _ _ harity
  rintro ⟨arity, table⟩ n heq
  change n = arity at heq
  subst n
  rfl

theorem structuralTensor_eq_equality (p : Palette Qbar q) (r : Row e)
    (h : p.equalities = true ∧ r.label = p.right.length) :
    r.structuralTensor p = equality Qbar q r.ports.length := by
  simp only [structuralTensor, ite_eq_left h]
  rfl

theorem structuralTensor_eq_listed (p : Palette Qbar q) (r : Row e)
    (h : r.label < p.right.length) :
    r.structuralTensor p = r.listedTensor p.right := by
  have hlabel : ¬(p.equalities = true ∧ r.label = p.right.length) :=
    fun he => (Nat.ne_of_lt h) he.2
  simp only [structuralTensor, ite_eq_right hlabel]
  rfl

theorem listedTensor_onPorts (side : List (Signature Qbar q)) (r : Row e)
    (state : Fin e → Fin q) :
    (r.listedTensor side).table (r.onPorts state) = rowValue side state r := rfl

theorem structuralTensor_onPorts (p : Palette Qbar q) (r : Row e) (state : Fin e → Fin q) :
    (r.structuralTensor p).table (r.onPorts state) = structuralValue p state r := by
  simp only [structuralTensor, structuralValue]
  split
  · change (if ∀ i j : Fin r.ports.length, r.onPorts state i = r.onPorts state j
      then 1 else 0) = _
    congr 1
    apply propext
    constructor
    · intro h a ha b hb
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp ha
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hb
      exact h i j
    · intro h i j
      exact h _ (List.get_mem _ _) _ (List.get_mem _ _)
  · exact r.listedTensor_onPorts p.right state

end Row

namespace Lettering

variable {q e : ℕ} {Γ : Type} (L : Lettering q Γ)

/-- The finite bilinear pairing of two tensors, expanding the first in letters. -/
theorem pairing_expansion (F G : (Fin e → Fin q) → Qbar) :
    (∑ state : Fin e → Fin q, F state * G state) =
      ∑ letters : Fin e → Fin q,
        L.coefficient (⟨e, F⟩ : Signature Qbar q) letters *
          (⟨e, G⟩ : Signature Qbar q).onLetters (fun j => L.letter (letters j)) := by
  calc
    _ = ∑ state : Fin e → Fin q,
        (∑ letters : Fin e → Fin q, L.coefficient (⟨e, F⟩ : Signature Qbar q) letters *
          ∏ j, L.letter (letters j) (state j)) * G state := by
      refine Finset.sum_congr rfl fun state _ => ?_
      rw [← L.tensor_expansion (⟨e, F⟩ : Signature Qbar q)]
    _ = _ := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      simp only [Signature.onLetters, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end Lettering

namespace Code

open Undec.Core.Holant.Bridge (card_ports_eq_count)
open Undec.Core.Holant.Problem.EdgeCSP (incidenceDegree portIncidenceMap
  portIncidenceMap_bijective_of_hasDegree_one)

variable (c : Code) {q : ℕ} {Γ : Type} (L : Lettering q Γ) (p : Palette Qbar q)

/-- The factor of a left vertex in the expansion. -/
noncomputable def constraintFactor (r : Row c.edgeCount) (a : Fin c.edgeCount → Fin q) :
    Qbar :=
  L.coefficient (r.listedTensor p.left) (r.onPorts a)

/-- The factor of a right vertex in the expansion. -/
noncomputable def structuralFactor (r : Row c.edgeCount) (a : Fin c.edgeCount → Fin q) :
    Qbar :=
  (r.structuralTensor p).onLetters (fun j => L.letter (r.onPorts a j))

/-- Every internal vertex has a nonzero local factor for this assignment of letters. -/
def Supported (a : Fin c.edgeCount → Fin q) : Prop :=
  (∀ r ∈ c.left, c.constraintFactor L p r a ≠ 0) ∧
    (∀ r ∈ c.right, c.structuralFactor L p r a ≠ 0)

/-- The factor contributed by all internal vertices for this assignment. -/
noncomputable def configurationWeight (a : Fin c.edgeCount → Fin q) : Qbar :=
  (c.left.map fun r => c.constraintFactor L p r a).prod *
    (c.right.map fun r => c.structuralFactor L p r a).prod

theorem configurationWeight_ne_zero_iff (a : Fin c.edgeCount → Fin q) :
    c.configurationWeight L p a ≠ 0 ↔ c.Supported L p a := by
  simp only [configurationWeight, Supported, mul_ne_zero_iff, ne_eq, List.prod_eq_zero_iff,
    List.mem_map, not_exists, not_and]

/-- The free ends of a gadget, evaluated at a specified state. -/
noncomputable def boundaryFactor (x : Fin c.legs.length → Fin q)
    (a : Fin c.edgeCount → Fin q) : Qbar :=
  ∏ i : Fin c.legs.length,
    let dart := c.legs.get i
    if dart.2 then L.letter (a dart.1) (x i) else L.dualLetter (a dart.1) (x i)

private def pinPorts (side : Bool) (i : Fin c.legs.length) : List (Fin c.edgeCount) :=
  if (c.legs.get i).2 = side then [(c.legs.get i).1] else []

private theorem pinPorts_count (side : Bool) (i : Fin c.legs.length) (edge : Fin c.edgeCount) :
    (c.pinPorts side i).count edge = if c.legs.get i = (edge, side) then 1 else 0 := by
  rcases h : c.legs.get i with ⟨e, s⟩
  rw [pinPorts, h]
  by_cases hs : s = side
  · subst side
    by_cases he : e = edge <;> simp [he]
  · simp [hs]

private def sumRow (rows : List (Row c.edgeCount)) (side : Bool) :
    Fin rows.length ⊕ Fin c.legs.length → Row c.edgeCount
  | .inl i => rows.get i
  | .inr i => ⟨0, c.pinPorts side i⟩

private theorem side_incidenceDegree (rows : List (Row c.edgeCount)) (side : Bool)
    (edge : Fin c.edgeCount) :
    incidenceDegree (fun i => (c.sumRow rows side i).ports.length)
      (fun i => (c.sumRow rows side i).ports.get) edge =
      (sidePorts rows).count edge + c.legs.count (edge, side) := by
  unfold incidenceDegree
  rw [Fintype.sum_sum_type]
  simp_rw [card_ports_eq_count]
  congr 1
  · change (∑ i : Fin rows.length, (rows.get i).ports.count edge) = _
    rw [sidePorts, List.count_flatMap]
    exact Fin.sum_univ_fun_getElem rows (fun r => r.ports.count edge)
  · change (∑ i : Fin c.legs.length, (c.pinPorts side i).count edge) = _
    simp_rw [pinPorts_count]
    let darts : List.Vector (Dart c) c.legs.length := ⟨c.legs, rfl⟩
    have h := Fin.card_filter_univ_eq_vector_get_eq_count (edge, side) darts
    rw [Finset.card_filter] at h
    exact h

private noncomputable def sidePortEquiv (rows : List (Row c.edgeCount)) (side : Bool)
    (count : ∀ e : Fin c.edgeCount, (sidePorts rows).count e + c.legs.count (e, side) = 1) :
    (Σ i : Fin rows.length ⊕ Fin c.legs.length, Fin (c.sumRow rows side i).ports.length) ≃
      Fin c.edgeCount :=
  Equiv.ofBijective (portIncidenceMap (fun i => (c.sumRow rows side i).ports.length)
    (fun i => (c.sumRow rows side i).ports.get))
    (portIncidenceMap_bijective_of_hasDegree_one _ _ fun e =>
      (c.side_incidenceDegree rows side e).trans (count e))

private noncomputable def pinTable {n : ℕ} (x : Fin q) (state : Fin n → Fin q) : Qbar :=
  ∏ j, if state j = x then 1 else 0

private theorem sum_pinTable {n : ℕ} (x : Fin q) (factor : Fin n → Fin q → Qbar) :
    (∑ state : Fin n → Fin q, pinTable x state * ∏ j, factor j (state j)) =
      ∏ j, factor j x := by
  classical
  simp only [pinTable, Fintype.prod_boole, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (fun _ => x)]
  · simp
  · exact fun state _ h => ite_eq_right (fun same => h (funext same))
  · simp

private noncomputable def sideTable (rows : List (Row c.edgeCount)) (side : Bool)
    (x : Fin c.legs.length → Fin q) (table : (r : Row c.edgeCount) → (Fin r.ports.length → Fin q) → Qbar) :
    (i : Fin rows.length ⊕ Fin c.legs.length) →
      (Fin (c.sumRow rows side i).ports.length → Fin q) → Qbar
  | .inl i => table (rows.get i)
  | .inr i => pinTable (x i)

private noncomputable def sideValue (rows : List (Row c.edgeCount)) (side : Bool)
    (x : Fin c.legs.length → Fin q)
    (table : (r : Row c.edgeCount) → (Fin r.ports.length → Fin q) → Qbar)
    (state : Fin c.edgeCount → Fin q) : Qbar :=
  ∏ i, c.sideTable rows side x table i ((c.sumRow rows side i).onPorts state)

private theorem sideValue_eq (rows : List (Row c.edgeCount)) (side : Bool)
    (x : Fin c.legs.length → Fin q)
    (table : (r : Row c.edgeCount) → (Fin r.ports.length → Fin q) → Qbar)
    (state : Fin c.edgeCount → Fin q) :
    c.sideValue rows side x table state =
      (rows.map fun r => table r (r.onPorts state)).prod *
        (if ∀ i : Fin c.legs.length, (c.legs.get i).2 = side → state (c.legs.get i).1 = x i
          then 1 else 0) := by
  unfold sideValue
  rw [Fintype.prod_sum_type]
  congr 1
  · change (∏ i : Fin rows.length, table (rows.get i) ((rows.get i).onPorts state)) = _
    exact Fin.prod_univ_fun_getElem rows (fun r => table r (r.onPorts state))
  · have single (i : Fin c.legs.length) :
        pinTable (x i) ((⟨0, c.pinPorts side i⟩ : Row c.edgeCount).onPorts state) =
          if (c.legs.get i).2 = side → state (c.legs.get i).1 = x i then 1 else 0 := by
      change (∏ j : Fin (c.pinPorts side i).length,
        if state ((c.pinPorts side i).get j) = x i then (1 : Qbar) else 0) = _
      calc
        _ = ((c.pinPorts side i).map fun e => if state e = x i then (1 : Qbar) else 0).prod :=
          Fin.prod_univ_fun_getElem (c.pinPorts side i) _
        _ = _ := by
          rw [pinPorts]
          split_ifs <;> simp_all
    change (∏ i : Fin c.legs.length,
      pinTable (x i) ((⟨0, c.pinPorts side i⟩ : Row c.edgeCount).onPorts state)) = _
    simp only [single, Fintype.prod_boole]
    split_ifs <;> rfl

private theorem sum_sideValue_mul (rows : List (Row c.edgeCount)) (side : Bool)
    (count : ∀ e : Fin c.edgeCount, (sidePorts rows).count e + c.legs.count (e, side) = 1)
    (x : Fin c.legs.length → Fin q)
    (table : (r : Row c.edgeCount) → (Fin r.ports.length → Fin q) → Qbar)
    (factor : Fin c.edgeCount → Fin q → Qbar) :
    (∑ state : Fin c.edgeCount → Fin q, c.sideValue rows side x table state *
      ∏ e, factor e (state e)) =
      (rows.map fun r => ∑ state : Fin r.ports.length → Fin q,
        table r state * ∏ j, factor (r.ports.get j) (state j)).prod *
      (∏ i : Fin c.legs.length,
        if (c.legs.get i).2 = side then factor (c.legs.get i).1 (x i) else 1) := by
  classical
  let port := c.sidePortEquiv rows side count
  have split := sum_weight_mul_portProduct port (c.sideTable rows side x table) factor
  change (∑ state : Fin c.edgeCount → Fin q,
    c.sideValue rows side x table state * ∏ e, factor e (state e)) =
    ∏ i : Fin rows.length ⊕ Fin c.legs.length, ∑ state : Fin (c.sumRow rows side i).ports.length → Fin q,
      c.sideTable rows side x table i state *
        ∏ j, factor ((c.sumRow rows side i).ports.get j) (state j) at split
  rw [split, Fintype.prod_sum_type]
  congr 1
  · change (∏ i : Fin rows.length, ∑ state : Fin (rows.get i).ports.length → Fin q,
      table (rows.get i) state * ∏ j, factor ((rows.get i).ports.get j) (state j)) = _
    exact Fin.prod_univ_fun_getElem rows (fun r =>
      ∑ state : Fin r.ports.length → Fin q, table r state * ∏ j, factor (r.ports.get j) (state j))
  · apply Finset.prod_congr rfl
    intro i _
    change (∑ state : Fin (c.pinPorts side i).length → Fin q,
      pinTable (x i) state * ∏ j, factor ((c.pinPorts side i).get j) (state j)) = _
    rw [sum_pinTable]
    calc
      _ = ((c.pinPorts side i).map fun e => factor e (x i)).prod :=
        Fin.prod_univ_fun_getElem (c.pinPorts side i) _
      _ = _ := by rw [pinPorts]; split_ifs <;> simp

/-- Expand an open code in the lettering. The boundary contributes ordinary letters
at structural ends and dual letters at constraint ends. -/
theorem gadget_expansion (h : c.WellFormed p) (x : Fin c.legs.length → Fin q) :
    gadgetValue p c x = ∑ a : Fin c.edgeCount → Fin q,
      c.configurationWeight L p a * c.boundaryFactor L x a := by
  classical
  let leftTable (r : Row c.edgeCount) : (Fin r.ports.length → Fin q) → Qbar :=
    (r.listedTensor p.left).table
  let rightTable (r : Row c.edgeCount) : (Fin r.ports.length → Fin q) → Qbar :=
    (r.structuralTensor p).table
  let F := c.sideValue c.left false x leftTable
  let G := c.sideValue c.right true x rightTable
  have value : gadgetValue p c x = ∑ state : Fin c.edgeCount → Fin q, F state * G state := by
    apply Finset.sum_congr rfl
    intro state _
    change (if ∀ i, state (c.legs.get i).1 = x i then c.weight p state else 0) =
      c.sideValue c.left false x leftTable state * c.sideValue c.right true x rightTable state
    rw [c.sideValue_eq, c.sideValue_eq]
    simp only [leftTable, rightTable, Row.listedTensor_onPorts, Row.structuralTensor_onPorts]
    have pins : (∀ i : Fin c.legs.length, state (c.legs.get i).1 = x i) ↔
        (∀ i : Fin c.legs.length, (c.legs.get i).2 = false → state (c.legs.get i).1 = x i) ∧
          (∀ i : Fin c.legs.length, (c.legs.get i).2 = true → state (c.legs.get i).1 = x i) :=
      ⟨fun h => ⟨fun i _ => h i, fun i _ => h i⟩, fun h i =>
        match hd : (c.legs.get i).2 with
        | false => h.1 i hd
        | true => h.2 i hd⟩
    by_cases hf : ∀ i : Fin c.legs.length, (c.legs.get i).2 = false → state (c.legs.get i).1 = x i
    · by_cases ht : ∀ i : Fin c.legs.length, (c.legs.get i).2 = true → state (c.legs.get i).1 = x i
      · simp only [ite_eq_left (pins.mpr ⟨hf, ht⟩), ite_eq_left hf, ite_eq_left ht,
          mul_one, Code.weight]
      · rw [ite_eq_right (fun hall => ht (pins.mp hall).2), ite_eq_right ht, mul_zero, mul_zero]
    · rw [ite_eq_right (fun hall => hf (pins.mp hall).1), ite_eq_right hf, mul_zero, zero_mul]
  rw [value, L.pairing_expansion]
  apply Finset.sum_congr rfl
  intro a _
  have left := c.sum_sideValue_mul c.left false (fun e => (h.2.2 e).1) x leftTable
    (fun e => L.dualLetter (a e))
  have right := c.sum_sideValue_mul c.right true (fun e => (h.2.2 e).2.1) x rightTable
    (fun e => L.letter (a e))
  change L.coefficient (⟨c.edgeCount, F⟩ : Signature Qbar q) a =
    (c.left.map fun r => c.constraintFactor L p r a).prod *
      (∏ i : Fin c.legs.length,
        if (c.legs.get i).2 = false then L.dualLetter (a (c.legs.get i).1) (x i) else 1) at left
  change (⟨c.edgeCount, G⟩ : Signature Qbar q).onLetters (fun j => L.letter (a j)) =
    (c.right.map fun r => c.structuralFactor L p r a).prod *
      (∏ i : Fin c.legs.length,
        if (c.legs.get i).2 = true then L.letter (a (c.legs.get i).1) (x i) else 1) at right
  rw [left, right, configurationWeight, boundaryFactor]
  have factors :
      (∏ i : Fin c.legs.length,
        if (c.legs.get i).2 = false then L.dualLetter (a (c.legs.get i).1) (x i) else 1) *
      (∏ i : Fin c.legs.length,
        if (c.legs.get i).2 = true then L.letter (a (c.legs.get i).1) (x i) else 1) =
      ∏ i : Fin c.legs.length,
        if (c.legs.get i).2 then L.letter (a (c.legs.get i).1) (x i)
        else L.dualLetter (a (c.legs.get i).1) (x i) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by cases (c.legs.get i).2 <;> simp
  rw [← factors]
  ac_rfl

/-- The network expansion for a closed well-formed code. -/
theorem holant_expansion (h : c.WellFormed p) (closed : c.legs = []) :
    holant p c = ∑ a : Fin c.edgeCount → Fin q, c.configurationWeight L p a := by
  have : IsEmpty (Fin c.legs.length) := ⟨fun i => by simpa [closed] using i.isLt⟩
  let x : Fin c.legs.length → Fin q := isEmptyElim
  have eval : gadgetValue p c x = holant p c := by
    unfold gadgetValue holant
    exact Finset.sum_congr rfl fun _ _ => ite_eq_left (fun i => isEmptyElim i)
  rw [← eval, c.gadget_expansion L p h x]
  simp [boundaryFactor]

/-- A gadget with a nonzero entry has a supported configuration on all edges. -/
theorem exists_supported_of_gadgetValue_ne_zero (h : c.WellFormed p)
    (x : Fin c.legs.length → Fin q) (nonzero : gadgetValue p c x ≠ 0) :
    ∃ a : Fin c.edgeCount → Fin q, c.Supported L p a := by
  rw [c.gadget_expansion L p h x] at nonzero
  by_contra! absent
  apply nonzero
  apply Finset.sum_eq_zero
  intro a _
  have hz : c.configurationWeight L p a = 0 :=
    not_ne_iff.mp ((c.configurationWeight_ne_zero_iff L p a).not.mpr (absent a))
  rw [hz, zero_mul]

/-- A closed network of nonzero value has a supported configuration. -/
theorem exists_supported_of_holant_ne_zero (h : c.WellFormed p)
    (closed : c.legs = []) (nonzero : holant p c ≠ 0) :
    ∃ a : Fin c.edgeCount → Fin q, c.Supported L p a := by
  rw [c.holant_expansion L p h closed] at nonzero
  by_contra! absent
  apply nonzero
  exact Finset.sum_eq_zero fun a _ =>
    not_ne_iff.mp ((c.configurationWeight_ne_zero_iff L p a).not.mpr (absent a))

end Code

end Undec
