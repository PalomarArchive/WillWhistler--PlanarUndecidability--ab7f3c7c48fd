module

public import Undec.Network.BinaryEquality
public import Undec.Network.CloseBoundary

/-! Listing the finitely many equality arities in a fixed gadget. -/

@[expose] public section

namespace Undec

variable {K : Type} {d e : ℕ}

/-- Keep the listed tensors and list the equalities of arities `1` through `bound`. -/
def Palette.listEqualities [Zero K] [One K] (p : Palette K d) (bound : ℕ) : Palette K d :=
  ⟨p.left, p.right ++ (List.range bound).map (fun k => equality K d (k + 1)), false⟩

/-- Listing the equality tensors commutes with a change of coefficient field. -/
theorem Palette.map_listEqualities {L : Type} [NonAssocSemiring K] [NonAssocSemiring L]
    (p : Palette K d) (f : K →+* L) (bound : ℕ) :
    (p.listEqualities bound).map f = (p.map f).listEqualities bound := by
  have mapped (arity : ℕ) : (equality K d arity).map f = equality L d arity := by
    refine congrArg (Signature.mk arity) (funext fun _ => ?_)
    simp [equality, apply_ite f]
  simp [Palette.map, Palette.listEqualities, List.map_map, Function.comp_def, mapped]

private abbrev Row.withLabel (row : Row e) (label : ℕ) : Row e := ⟨label, row.ports⟩

/-- Change structural labels while retaining the cyclic order at every vertex. -/
def Code.labelStructural (c : Code) (label : Row c.edgeCount → ℕ) : Code :=
  { c with right := c.right.map fun row => ⟨label row, row.ports⟩ }

private theorem Code.labelStructural_isPlane (c : Code) (label : Row c.edgeCount → ℕ)
    (plane : c.IsPlane) : (c.labelStructural label).IsPlane := by
  obtain ⟨turn, ⟨left, right, boundary⟩, euler⟩ := plane
  refine ⟨turn, ⟨left, ?_, boundary⟩, ?_⟩
  · intro row mem i
    obtain ⟨old, hold, rfl⟩ := List.mem_map.mp mem
    exact right old hold i
  · have count : (c.labelStructural label).vertexCount = c.vertexCount := by
      simp [Code.vertexCount, Code.labelStructural, List.filter_map, Function.comp_def]
    rw [count]
    exact euler

private theorem Code.labelStructural_wellFormed {p target : Palette K d} (c : Code)
    (label : Row c.edgeCount → ℕ) (same : p.left = target.left) (valid : c.WellFormed p)
    (right : ∀ row ∈ c.right, (row.withLabel (label row)).ValidStructural target) :
    (c.labelStructural label).WellFormed target := by
  refine ⟨same ▸ valid.1, ?_, ?_⟩
  · intro row mem
    obtain ⟨old, hold, rfl⟩ := List.mem_map.mp mem
    exact right old hold
  · have ports : sidePorts (c.labelStructural label).right = sidePorts c.right := by
      simp only [Code.labelStructural, sidePorts, List.flatMap_map]
    intro i
    rw [ports]
    exact valid.2.2 i

private theorem Code.labelStructural_weight [CommSemiring K] {p target : Palette K d}
    (c : Code) (label : Row c.edgeCount → ℕ) (same : p.left = target.left)
    (state : Fin c.edgeCount → Fin d)
    (right : ∀ row ∈ c.right,
      structuralValue target state (row.withLabel (label row)) = structuralValue p state row) :
    (c.labelStructural label).weight target state = c.weight p state := by
  simp only [Code.weight, Code.labelStructural, ← same, List.map_map, Function.comp_def]
  exact congrArg (fun values => (c.left.map (rowValue p.left state)).prod * values.prod)
    (List.map_congr_left right)

theorem Palette.listEqualities_get_listed [Zero K] [One K] (p : Palette K d)
    (bound : ℕ) {i : ℕ} (hi : i < p.right.length) :
    ∃ h : i < (p.listEqualities bound).right.length,
      (p.listEqualities bound).right.get ⟨i, h⟩ = p.right.get ⟨i, hi⟩ := by
  refine ⟨by simp [Palette.listEqualities]; omega, ?_⟩
  exact List.getElem_append_left hi

theorem Palette.listEqualities_get_equality [Zero K] [One K] (p : Palette K d)
    (bound : ℕ) {k : ℕ} (hk : k < bound) :
    ∃ h : p.right.length + k < (p.listEqualities bound).right.length,
      (p.listEqualities bound).right.get ⟨p.right.length + k, h⟩ = equality K d (k + 1) := by
  refine ⟨by simp [Palette.listEqualities]; omega, ?_⟩
  simp [Palette.listEqualities, List.getElem_append_right (by omega : p.right.length ≤ p.right.length + k)]

private theorem rowValue_compatible [Zero K] {source target : List (Signature K d)}
    {state : Fin e → Fin d} {row : Row e} {i : ℕ} (h : row.label < source.length)
    (hi : i < target.length) (same : target.get ⟨i, hi⟩ = source.get ⟨row.label, h⟩) :
    rowValue target state (row.withLabel i) = rowValue source state row := by
  let entry (sig : Signature K d) : K :=
    if width : row.ports.length = sig.arity then
      sig.table (fun i => state (row.ports.get ⟨i.val, by rw [width]; exact i.isLt⟩))
    else 0
  change (if h : i < target.length then entry (target.get ⟨i, h⟩) else 0) =
    (if h : row.label < source.length then entry (source.get ⟨row.label, h⟩) else 0)
  simp only [dite_eq_left hi, dite_eq_left h, same]

private theorem rowValue_listedEquality [Zero K] [One K] {side : List (Signature K d)}
    (state : Fin e → Fin d) (row : Row e) (i : Fin side.length)
    (same : side.get i = equality K d row.ports.length) :
    rowValue side state (row.withLabel i.val) =
      (if ∀ a ∈ row.ports, ∀ b ∈ row.ports, state a = state b then 1 else 0) := by
  have all : (∀ j k : Fin row.ports.length, state (row.ports.get j) = state (row.ports.get k)) ↔
      ∀ a ∈ row.ports, ∀ b ∈ row.ports, state a = state b := by
    constructor
    · intro h a ha b hb
      obtain ⟨j, hj⟩ := List.mem_iff_get.mp ha
      obtain ⟨k, hk⟩ := List.mem_iff_get.mp hb
      rw [← hj, ← hk]
      exact h j k
    · exact fun h j k => h _ (List.get_mem _ _) _ (List.get_mem _ _)
  let singleton := [equality K d row.ports.length]
  have first : 0 < singleton.length := by simp [singleton]
  have copy := rowValue_compatible (row := row.withLabel i.val) (state := state) i.isLt first same.symm
  refine copy.symm.trans ?_
  change rowValue singleton state (row.withLabel 0) = _
  have equal : rowValue singleton state (row.withLabel 0) =
      (if ∀ j k : Fin row.ports.length, state (row.ports.get j) = state (row.ports.get k) then 1 else 0) := by
    simp only [rowValue, dite_eq_left first]
    have arity : row.ports.length = (singleton.get ⟨0, first⟩).arity := rfl
    rw [dite_eq_left arity]
    rfl
  simp only [equal, all]

/-- Label each implicit equality by its arity in the finite palette. -/
def Code.listEqualities (c : Code) (listed : ℕ) : Code :=
  c.labelStructural fun row => if row.label = listed then listed + (row.ports.length - 1) else row.label

private theorem listEqualities_row [Zero K] [One K] {p : Palette K d}
    {bound : ℕ} {row : Row e} (valid : row.ValidStructural p) (width : row.ports.length ≤ bound) :
    let labelled := row.withLabel (if row.label = p.right.length then
      p.right.length + (row.ports.length - 1) else row.label)
    labelled.ValidStructural (p.listEqualities bound) ∧
      ∀ state : Fin e → Fin d,
        structuralValue (p.listEqualities bound) state labelled = structuralValue p state row := by
  rcases valid with ⟨h, arity⟩ | ⟨implicit, label, positive⟩
  · have different := Nat.ne_of_lt h
    obtain ⟨i, same⟩ := p.listEqualities_get_listed bound h
    dsimp only
    rw [ite_eq_right different]
    refine ⟨Or.inl ⟨i, arity.trans (congrArg Signature.arity same).symm⟩, fun state => ?_⟩
    simp only [structuralValue, Palette.listEqualities, Bool.false_eq_true, false_and, ite_false,
      different, and_false]
    exact rowValue_compatible h i same
  · have nonempty := List.length_pos_of_ne_nil positive
    obtain ⟨i, same⟩ := p.listEqualities_get_equality bound (show row.ports.length - 1 < bound by omega)
    have length : row.ports.length - 1 + 1 = row.ports.length := by omega
    rw [length] at same
    dsimp only
    rw [ite_eq_left label]
    refine ⟨Or.inl ⟨i, (congrArg Signature.arity same).symm⟩, fun state => ?_⟩
    simp only [structuralValue, Palette.listEqualities, Bool.false_eq_true, false_and, ite_false,
      implicit, label, and_self, ite_true]
    exact rowValue_listedEquality state row ⟨_, i⟩ same

/-- Listing the equalities preserves the drawing and its exact open value. -/
theorem Code.Realizes.listEqualities [CommSemiring K] {p : Palette K d} {c : Code}
    {n bound : ℕ} {F : (Fin n → Fin d) → K} (realizes : c.Realizes p F)
    (width : ∀ row ∈ c.right, row.ports.length ≤ bound) :
    (c.listEqualities p.right.length).Realizes (p.listEqualities bound) F := by
  refine ⟨realizes.width, c.labelStructural_wellFormed (p := p) (target := p.listEqualities bound) _ rfl
    realizes.wellFormed (fun row mem => (listEqualities_row (realizes.wellFormed.2.1 row mem) (width row mem)).1),
    c.labelStructural_isPlane _ realizes.plane, realizes.structural, ?_⟩
  intro x
  refine (Finset.sum_congr rfl ?_).trans (realizes.value x)
  intro state _
  have value : (c.listEqualities p.right.length).weight (p.listEqualities bound) state = c.weight p state :=
    c.labelStructural_weight (p := p) (target := p.listEqualities bound) _ rfl state
      (fun row mem => (listEqualities_row (realizes.wellFormed.2.1 row mem) (width row mem)).2 state)
  rw [value]
  rfl

/-- Return the appended equality labels to the implicit equality label. -/
def Code.unlistEqualities (c : Code) (listed : ℕ) : Code :=
  c.labelStructural fun row => min row.label listed

@[simp] theorem Code.unlistEqualities_closeBoundaryTail (c : Code) (listed keep label : ℕ) :
    (c.closeBoundaryTail keep label).unlistEqualities listed =
      (c.unlistEqualities listed).closeBoundaryTail keep (min label listed) := rfl

/-- Listing and restoring the equality labels returns the same gadget code. -/
theorem Code.unlistEqualities_listEqualities {p : Palette K d} {c : Code} (valid : c.WellFormed p) :
    (c.listEqualities p.right.length).unlistEqualities p.right.length = c := by
  have labels : c.right.map (fun row => row.withLabel (min
      (if row.label = p.right.length then p.right.length + (row.ports.length - 1) else row.label)
      p.right.length)) = c.right := by
    conv_rhs => rw [← List.map_id c.right]
    refine List.map_congr_left fun row mem => ?_
    rcases valid.2.1 row mem with ⟨index, _⟩ | ⟨_, label, _⟩
    · simp only [ite_eq_right (Nat.ne_of_lt index), Nat.min_eq_left index.le, id_eq]
    · simp only [label, ite_true, Nat.min_eq_right (Nat.le_add_right _ _), id_eq]
      exact congrArg row.withLabel label.symm
  simp only [Code.unlistEqualities, Code.listEqualities, Code.labelStructural, List.map_map, Function.comp_def]
  rw [show (c.right.map fun row => (⟨min
      (if row.label = p.right.length then p.right.length + (row.ports.length - 1) else row.label)
      p.right.length, row.ports⟩ : Row c.edgeCount)) = c.right from labels]

private theorem unlistEqualities_row [Zero K] [One K] {p : Palette K d} (implicit : p.equalities = true)
    {bound : ℕ} {row : Row e} (valid : row.Valid (p.listEqualities bound).right) :
    let labelled := row.withLabel (min row.label p.right.length)
    labelled.ValidStructural p ∧ ∀ state : Fin e → Fin d,
      structuralValue p state labelled = structuralValue (p.listEqualities bound) state row := by
  obtain ⟨index, arity⟩ := valid
  by_cases h : row.label < p.right.length
  · obtain ⟨_, same⟩ := p.listEqualities_get_listed bound h
    dsimp only
    rw [Nat.min_eq_left h.le]
    refine ⟨Or.inl ⟨h, arity.trans (congrArg Signature.arity same)⟩, fun state => ?_⟩
    simp only [structuralValue, Palette.listEqualities, Bool.false_eq_true, false_and, ite_false,
      Row.withLabel, Nat.ne_of_lt h, and_false]
    exact rowValue_compatible index h same.symm
  · have ge := Nat.le_of_not_gt h
    have range : row.label - p.right.length < bound := by
      simp only [Palette.listEqualities, List.length_append, List.length_map, List.length_range] at index
      omega
    obtain ⟨_, same⟩ := p.listEqualities_get_equality bound range
    have label : p.right.length + (row.label - p.right.length) = row.label := by omega
    simp only [List.get_eq_getElem] at same arity
    simp only [label] at same
    rw [same] at arity
    change row.ports.length = row.label - p.right.length + 1 at arity
    dsimp only
    rw [Nat.min_eq_right ge]
    have positive : 0 < row.ports.length := by omega
    refine ⟨Or.inr ⟨implicit, rfl, List.ne_nil_of_length_pos positive⟩, fun state => ?_⟩
    simp only [structuralValue, Palette.listEqualities, Bool.false_eq_true, false_and, ite_false,
      Row.withLabel, implicit, and_self, ite_true]
    exact (rowValue_listedEquality state row ⟨row.label, index⟩ (same.trans
      (congrArg (equality K d) arity.symm))).symm

private theorem Code.unlistEqualities_weights [CommSemiring K] {p : Palette K d}
    (implicit : p.equalities = true) {c : Code} {bound : ℕ} (valid : c.WellFormed (p.listEqualities bound)) :
    (c.unlistEqualities p.right.length).WellFormed p ∧ ∀ state : Fin c.edgeCount → Fin d,
      (c.unlistEqualities p.right.length).weight p state = c.weight (p.listEqualities bound) state := by
  have row (r : Row c.edgeCount) (mem : r ∈ c.right) := unlistEqualities_row implicit
    ((valid.2.1 r mem).resolve_right (by simp [Palette.listEqualities]))
  exact ⟨c.labelStructural_wellFormed (p := p.listEqualities bound) (target := p) _ rfl
    valid (fun r mem => (row r mem).1), fun state =>
      c.labelStructural_weight (p := p.listEqualities bound) (target := p) _ rfl state
        fun r mem => (row r mem).2 state⟩

/-- Restoring the implicit equality label only changes labels in the query. -/
theorem Code.unlistEqualities_results [CommSemiring K] {p : Palette K d} (implicit : p.equalities = true)
    {c : Code} {bound : ℕ} (network : c.IsNetwork (p.listEqualities bound)) :
    (c.unlistEqualities p.right.length).IsNetwork p ∧
      holant p (c.unlistEqualities p.right.length) = holant (p.listEqualities bound) c := by
  obtain ⟨valid, weight⟩ := Code.unlistEqualities_weights implicit network.2.1
  exact ⟨⟨network.1, valid, c.labelStructural_isPlane _ network.2.2⟩,
    Finset.sum_congr rfl fun state _ => weight state⟩

/-- Covering all implicit-equality gadgets also covers every finite list of equality arities. -/
theorem Palette.FiniteType.listEqualities {p : Palette Qbar d} (finite : p.FiniteType)
    (bound : ℕ) (implicit : p.equalities = true) : (p.listEqualities bound).FiniteType := by
  intro n positive
  obtain ⟨T, ht, cover⟩ := finite n positive
  refine ⟨T, ht, fun c width valid plane => ?_⟩
  obtain ⟨valid', weight⟩ := Code.unlistEqualities_weights implicit valid
  obtain ⟨t, member, γ, value⟩ := cover (c.unlistEqualities p.right.length) width
    valid' (c.labelStructural_isPlane _ plane)
  refine ⟨t, member, γ, fun x => ?_⟩
  refine Eq.trans (Finset.sum_congr rfl (fun state _ => ?_)) (value x)
  rw [weight state]
  rfl

end Undec
