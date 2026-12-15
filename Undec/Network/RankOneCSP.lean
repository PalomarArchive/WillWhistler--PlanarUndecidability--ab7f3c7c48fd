module

public import Undec.Network.Expansion
public import Undec.Network.RankOneTensor
public import Undec.Network.Rotation

/-! The value of a network of rank-one constraints factors over its variables. -/

@[expose] public section

namespace Undec.Code

open Undec.Core.Holant
open scoped BigOperators Classical

private abbrev RowPort {e : ℕ} (rows : List (Row e)) :=
  Σ r : Fin rows.length, Fin (rows.get r).ports.length

private def corePorts {e : ℕ} (rows : List (Row e)) :
    RowPort rows ≃ Bridge.RowPort (rows.map Row.toHolant) :=
  Equiv.sigmaCongr (finCongr (List.length_map _).symm) (fun r =>
    finCongr (by simp [List.get_eq_getElem, Row.toHolant]))

private def sideEquiv {e : ℕ} (rows : List (Row e))
    (counts : ∀ i : Fin e, (sidePorts rows).count i = 1) : RowPort rows ≃ Fin e :=
  (corePorts rows).trans (Bridge.sidePortEquiv (rows.map Row.toHolant) (fun i => by
    simpa [Statement.sidePorts, sidePorts, List.flatMap_map, Row.toHolant] using counts i))

private theorem sideEquiv_apply {e : ℕ} (rows : List (Row e))
    (counts : ∀ i : Fin e, (sidePorts rows).count i = 1) (r : Fin rows.length)
    (i : Fin (rows.get r).ports.length) : sideEquiv rows counts ⟨r, i⟩ = (rows.get r).ports.get i := by
  change ((rows.map Row.toHolant).get _).ports.get _ = _
  simp only [List.get_eq_getElem, List.getElem_map, Row.toHolant]
  rfl

variable {q n : ℕ} (f : Fin n → Fin q → Qbar) {c : Code}
  (closed : c.legs = []) (valid : c.WellFormed (cspPalette (Signature.rankOneTensor f)))

private def leftPorts : RowPort c.left ≃ Fin c.edgeCount :=
  sideEquiv c.left fun e => by simpa [closed] using (valid.2.2 e).1

private def rightPorts : RowPort c.right ≃ Fin c.edgeCount :=
  sideEquiv c.right fun e => by simpa [closed] using (valid.2.2 e).2.1

include valid in
theorem rankOneCSP_left_arity {row : Row c.edgeCount} (hrow : row ∈ c.left) : row.ports.length = n := by
  obtain ⟨inRange, arity⟩ := valid.1 row hrow
  have listed : (cspPalette (Signature.rankOneTensor f)).left.get ⟨row.label, inRange⟩ =
      Signature.rankOneTensor f := List.mem_singleton.mp (List.get_mem _ _)
  exact arity.trans (congrArg Signature.arity listed)

include valid in
private theorem right_data (r : Fin c.right.length) :
    (c.right.get r).label = 0 ∧ 0 < (c.right.get r).ports.length := by
  rcases valid.2.1 _ (List.get_mem c.right r) with ⟨bound, _⟩ | equality
  · have noLabel : (c.right.get r).label < 0 := bound
    exact (Nat.not_lt_zero _ noLabel).elim
  · exact ⟨equality.2.1, List.length_pos_of_ne_nil equality.2.2⟩

include closed valid in
theorem rankOneCSP_edgeCount : c.edgeCount = n * c.left.length := by
  have card := Fintype.card_congr (leftPorts f closed valid)
  simpa [Fintype.card_sigma, rankOneCSP_left_arity f valid, Nat.mul_comm] using card.symm

include closed valid in
theorem rankOneCSP_right_port_count : (∑ r : Fin c.right.length, (c.right.get r).ports.length) = c.edgeCount := by
  simpa [Fintype.card_sigma] using Fintype.card_congr (rightPorts f closed valid)

private def variableAt (e : Fin c.edgeCount) : Fin c.right.length := ((rightPorts f closed valid).symm e).1

private theorem variableAt_right (r : Fin c.right.length) (i : Fin (c.right.get r).ports.length) :
    variableAt f closed valid ((c.right.get r).ports.get i) = r := by
  rw [← show rightPorts f closed valid ⟨r, i⟩ = (c.right.get r).ports.get i from sideEquiv_apply _ _ _ _]
  simp [variableAt]

private def factorAt (e : Fin c.edgeCount) : Fin q → Qbar :=
  let port := (leftPorts f closed valid).symm e
  f (port.2.cast (rankOneCSP_left_arity f valid (List.get_mem c.left port.1)))

private theorem factorAt_left (r : Fin c.left.length) (i : Fin (c.left.get r).ports.length) :
    factorAt f closed valid ((c.left.get r).ports.get i) =
      f (i.cast (rankOneCSP_left_arity f valid (List.get_mem c.left r))) := by
  rw [← show leftPorts f closed valid ⟨r, i⟩ = (c.left.get r).ports.get i from sideEquiv_apply _ _ _ _]
  let term (p : RowPort c.left) := f (p.2.cast (rankOneCSP_left_arity f valid (List.get_mem c.left p.1)))
  exact congrArg term ((leftPorts f closed valid).symm_apply_apply ⟨r, i⟩)

include valid in
private theorem leftRowValue (colour : Fin c.edgeCount → Fin q) (r : Fin c.left.length) :
    rowValue (cspPalette (Signature.rankOneTensor f)).left colour (c.left.get r) =
      ∏ i : Fin (c.left.get r).ports.length,
        f (i.cast (rankOneCSP_left_arity f valid (List.get_mem c.left r))) (colour ((c.left.get r).ports.get i)) := by
  obtain ⟨inRange, arity⟩ := valid.1 _ (List.get_mem c.left r)
  let row := c.left.get r
  have listed : (cspPalette (Signature.rankOneTensor f)).left.get ⟨row.label, inRange⟩ =
      Signature.rankOneTensor f := List.mem_singleton.mp (List.get_mem _ _)
  rw [rowValue, dite_eq_left inRange, dite_eq_left arity]
  let term (i : Fin row.ports.length) := f (i.cast (rankOneCSP_left_arity f valid (List.get_mem c.left r)))
    (colour (row.ports.get i))
  have eval (sig : Signature Qbar q) (h : sig = Signature.rankOneTensor f)
      (len : row.ports.length = sig.arity) :
      sig.table (fun i => colour (row.ports.get (i.cast len.symm))) = ∏ i, term i := by
    subst sig
    exact Equiv.prod_comp (finCongr len).symm term
  exact eval _ listed arity

private theorem leftProduct (colour : Fin c.edgeCount → Fin q) :
    (c.left.map (rowValue (cspPalette (Signature.rankOneTensor f)).left colour)).prod =
      ∏ e, factorAt f closed valid e (colour e) := by
  rw [← Fin.prod_univ_fun_getElem, ← Equiv.prod_comp (leftPorts f closed valid), Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun r _ => ?_
  change rowValue _ colour (c.left.get r) = _
  rw [leftRowValue f valid]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [show leftPorts f closed valid ⟨r, i⟩ = (c.left.get r).ports.get i from sideEquiv_apply _ _ _ _,
    factorAt_left]

private def Uniform (c : Code) (colour : Fin c.edgeCount → Fin q) : Prop :=
  ∀ r : Fin c.right.length, ∀ i j : Fin (c.right.get r).ports.length,
    colour ((c.right.get r).ports.get i) = colour ((c.right.get r).ports.get j)

include valid in
private theorem rightProduct (colour : Fin c.edgeCount → Fin q) :
    (c.right.map (structuralValue (cspPalette (Signature.rankOneTensor f)) colour)).prod =
      if Uniform c colour then 1 else 0 := by
  have row (r : Fin c.right.length) :
      structuralValue (cspPalette (Signature.rankOneTensor f)) colour (c.right.get r) =
        if ∀ i j : Fin (c.right.get r).ports.length,
          colour ((c.right.get r).ports.get i) = colour ((c.right.get r).ports.get j) then 1 else 0 := by
    have same : (∀ a ∈ (c.right.get r).ports, ∀ b ∈ (c.right.get r).ports, colour a = colour b) ↔
        ∀ i j : Fin (c.right.get r).ports.length,
          colour ((c.right.get r).ports.get i) = colour ((c.right.get r).ports.get j) := by
      constructor
      · intro constant i j
        exact constant _ (List.get_mem _ _) _ (List.get_mem _ _)
      · intro constant a ha b hb
        obtain ⟨i, rfl⟩ := List.mem_iff_get.mp ha
        obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hb
        exact constant i j
    simp only [structuralValue, cspPalette, List.length_nil, (right_data f valid r).1, and_self, ite_true, same]
  rw [← Fin.prod_univ_fun_getElem]
  change (∏ r : Fin c.right.length, structuralValue _ colour (c.right.get r)) = _
  simp_rw [row]
  by_cases constant : Uniform c colour
  · rw [ite_eq_left constant]
    exact Finset.prod_eq_one fun r _ => ite_eq_left (constant r)
  · rw [ite_eq_right constant]
    obtain ⟨r, bad⟩ := not_forall.mp constant
    exact Finset.prod_eq_zero (Finset.mem_univ r) (ite_eq_right bad)

private def colourEquiv : (Fin c.right.length → Fin q) ≃ {colour : Fin c.edgeCount → Fin q // Uniform c colour} where
  toFun colour := ⟨colour ∘ variableAt f closed valid, fun r i j => by
    change colour (variableAt f closed valid ((c.right.get r).ports.get i)) =
      colour (variableAt f closed valid ((c.right.get r).ports.get j))
    rw [variableAt_right, variableAt_right]⟩
  invFun colour r := colour.val ((c.right.get r).ports.get ⟨0, (right_data f valid r).2⟩)
  left_inv colour := by
    funext r
    change colour (variableAt f closed valid ((c.right.get r).ports.get ⟨0, (right_data f valid r).2⟩)) = colour r
    rw [variableAt_right]
  right_inv colour := by
    apply Subtype.ext
    funext e
    obtain ⟨⟨r, i⟩, rfl⟩ := (rightPorts f closed valid).surjective e
    rw [show rightPorts f closed valid ⟨r, i⟩ = (c.right.get r).ports.get i from sideEquiv_apply _ _ _ _]
    let first (r : Fin c.right.length) := (c.right.get r).ports.get ⟨0, (right_data f valid r).2⟩
    exact (congrArg (colour.val ∘ first) (variableAt_right f closed valid r i)).trans
      (colour.property r ⟨0, (right_data f valid r).2⟩ i)

private theorem variableProduct (colour : Fin c.right.length → Fin q) :
    (∏ e, factorAt f closed valid e (colour (variableAt f closed valid e))) =
      ∏ r, ∏ i : Fin (c.right.get r).ports.length,
        factorAt f closed valid ((c.right.get r).ports.get i) (colour r) := by
  rw [← Equiv.prod_comp (rightPorts f closed valid), Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun r _ => Finset.prod_congr rfl fun i _ => ?_
  rw [show rightPorts f closed valid ⟨r, i⟩ = (c.right.get r).ports.get i from sideEquiv_apply _ _ _ _,
    variableAt_right]

private noncomputable def variableMoment (r : Fin c.right.length) : Qbar :=
  ∑ x : Fin q, ∏ i : Fin (c.right.get r).ports.length, factorAt f closed valid ((c.right.get r).ports.get i) x

private theorem value_eq_moments : holant (cspPalette (Signature.rankOneTensor f)) c =
    ∏ r : Fin c.right.length, variableMoment f closed valid r := by
  unfold holant Code.weight
  simp_rw [leftProduct f closed valid, rightProduct f valid, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
  let term (colour : {a : Fin c.edgeCount → Fin q // Uniform c a}) : Qbar :=
    ∏ e, factorAt f closed valid e (colour.val e)
  change (∑ colour, term colour) = _
  rw [← Equiv.sum_comp (colourEquiv f closed valid) term]
  change (∑ colour : Fin c.right.length → Fin q,
    ∏ e, factorAt f closed valid e (colour (variableAt f closed valid e))) = _
  simp_rw [variableProduct f closed valid]
  exact (Fintype.prod_sum (fun (r : Fin c.right.length) (x : Fin q) =>
    ∏ i : Fin (c.right.get r).ports.length, factorAt f closed valid ((c.right.get r).ports.get i) x)).symm

/-- When every port has the same unary factor, a variable contributes the
power sum of degree equal to its number of incident ports. -/
theorem rankOneCSP_uniform_factors_value (g : Fin q → Qbar) (closed : c.legs = [])
    (valid : c.WellFormed (cspPalette (Signature.rankOneTensor (fun _ : Fin n => g)))) :
    holant (cspPalette (Signature.rankOneTensor (fun _ : Fin n => g))) c =
      ∏ r : Fin c.right.length, ∑ x : Fin q, g x ^ (c.right.get r).ports.length := by
  rw [value_eq_moments _ closed valid]
  apply Finset.prod_congr rfl
  intro r _
  simp [variableMoment, factorAt]

include closed in
/-- A nonzero closed equality network over a rank-one tensor with zero-sum
factors has a supported assignment and contains no unary equality rows. -/
theorem rankOneCSP_exists_supported (sums : ∀ i, ∑ x, f i x = 0)
    (nonzero : holant (cspPalette (Signature.rankOneTensor f)) c ≠ 0) :
    ∃ a : Fin c.edgeCount → Fin q,
      (∀ row ∈ c.right, ∀ e ∈ row.ports, ∀ e' ∈ row.ports, a e = a e') ∧
      (∀ row (hr : row ∈ c.left) (i : Fin row.ports.length),
        f (i.cast (rankOneCSP_left_arity f valid hr)) (a (row.ports.get i)) ≠ 0) ∧
      (∀ row ∈ c.right, 2 ≤ row.ports.length) := by
  classical
  rw [value_eq_moments f closed valid] at nonzero
  have moment_ne (r : Fin c.right.length) : variableMoment f closed valid r ≠ 0 :=
    Finset.prod_ne_zero_iff.mp nonzero r (Finset.mem_univ r)
  have chooseValue (r : Fin c.right.length) : ∃ x : Fin q,
      ∀ i : Fin (c.right.get r).ports.length, factorAt f closed valid ((c.right.get r).ports.get i) x ≠ 0 := by
    have h := moment_ne r
    unfold variableMoment at h
    obtain ⟨x, _, px⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact ⟨x, fun i => Finset.prod_ne_zero_iff.mp px i (Finset.mem_univ i)⟩
  choose colour supported using chooseValue
  let a := (colourEquiv f closed valid colour).val
  have supportedEvery (e : Fin c.edgeCount) : factorAt f closed valid e (a e) ≠ 0 := by
    obtain ⟨⟨r, i⟩, rfl⟩ := (rightPorts f closed valid).surjective e
    rw [show rightPorts f closed valid ⟨r, i⟩ = (c.right.get r).ports.get i from sideEquiv_apply _ _ _ _]
    change factorAt f closed valid ((c.right.get r).ports.get i)
      (colour (variableAt f closed valid ((c.right.get r).ports.get i))) ≠ 0
    rw [variableAt_right]
    exact supported r i
  refine ⟨a, ?_, ?_, ?_⟩
  · intro row hr e he e' he'
    obtain ⟨r, rfl⟩ := List.mem_iff_get.mp hr
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp he
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp he'
    exact (colourEquiv f closed valid colour).property r i j
  · intro row hr i
    obtain ⟨r, rfl⟩ := List.mem_iff_get.mp hr
    simpa only [factorAt_left] using supportedEvery ((c.left.get r).ports.get i)
  · intro row hr
    obtain ⟨r, rfl⟩ := List.mem_iff_get.mp hr
    by_contra! short
    have positive := (right_data f valid r).2
    have width : (c.right.get r).ports.length = 1 := by omega
    let port : Fin (c.right.get r).ports.length := ⟨0, positive⟩
    have reduce (x : Fin q) : (∏ i : Fin (c.right.get r).ports.length,
        factorAt f closed valid ((c.right.get r).ports.get i) x) =
          factorAt f closed valid ((c.right.get r).ports.get port) x := by
      rw [← Equiv.prod_comp (finCongr width).symm]
      simp [port]
    apply moment_ne r
    unfold variableMoment
    simp_rw [reduce]
    exact sums _

include valid in
/-- A nonzero pinned gadget has a supported assignment constant at each variable. -/
theorem rankOneCSP_gadget_exists_supported (x : Fin c.legs.length → Fin q)
    (nonzero : gadgetValue (cspPalette (Signature.rankOneTensor f)) c x ≠ 0) :
    ∃ a : Fin c.edgeCount → Fin q,
      (∀ i, a (c.legs.get i).1 = x i) ∧
      (∀ row ∈ c.right, ∀ e ∈ row.ports, ∀ e' ∈ row.ports, a e = a e') ∧
      (∀ row (hr : row ∈ c.left) (i : Fin row.ports.length),
        f (i.cast (rankOneCSP_left_arity f valid hr)) (a (row.ports.get i)) ≠ 0) := by
  unfold gadgetValue at nonzero
  obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero nonzero
  by_cases pinned : ∀ i, a (c.legs.get i).1 = x i
  · rw [ite_eq_left pinned, Code.weight, rightProduct f valid] at ha
    have uniform : Uniform c a := by
      by_contra h
      rw [ite_eq_right h, mul_zero] at ha
      exact ha rfl
    rw [ite_eq_left uniform, mul_one, ← Fin.prod_univ_fun_getElem] at ha
    refine ⟨a, pinned, ?_, ?_⟩
    · intro row hr e he e' he'
      obtain ⟨r, rfl⟩ := List.mem_iff_get.mp hr
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp he
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp he'
      exact uniform r i j
    · intro row hr i
      obtain ⟨r, rfl⟩ := List.mem_iff_get.mp hr
      have rowNe := Finset.prod_ne_zero_iff.mp ha r (Finset.mem_univ r)
      change rowValue (cspPalette (Signature.rankOneTensor f)).left a (c.left.get r) ≠ 0 at rowNe
      rw [leftRowValue f valid a r] at rowNe
      exact Finset.prod_ne_zero_iff.mp rowNe i (Finset.mem_univ i)
  · exact (ha (ite_eq_right pinned)).elim

private theorem count_split_row {e : ℕ} (edge : Fin e) (rows before after : List (Row e))
    (row : Row e) (split : rows = before ++ row :: after) (atRow : edge ∈ row.ports)
    (count : (sidePorts rows).count edge = 1) :
    edge ∉ sidePorts before ∧ edge ∉ sidePorts after := by
  have positive := List.count_pos_iff.mpr atRow
  rw [split, sidePorts, List.flatMap_append, List.flatMap_cons, List.count_append,
    List.count_append] at count
  change (sidePorts before).count edge + (row.ports.count edge + (sidePorts after).count edge) = 1 at count
  constructor <;> intro h <;> have := List.count_pos_iff.mpr h <;> omega

private theorem sum_zero_of_update {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [Nonempty β]
    (term : (α → β) → Qbar) (e : α) (g : β → Qbar) (gSum : ∑ y, g y = 0)
    (factor : ∀ a, ∃ b : Qbar, ∀ y, term (Function.update a e y) = b * g y) :
    ∑ a, term a = 0 := by
  classical
  let split := Equiv.funSplitAt e β
  let default : β := Classical.choice inferInstance
  rw [← Equiv.sum_comp split.symm term, Fintype.sum_prod_type_right]
  apply Finset.sum_eq_zero
  intro rest _
  let base := split.symm (default, rest)
  obtain ⟨b, hb⟩ := factor base
  have setVal (y : β) : split.symm (y, rest) = Function.update base e y := by
    funext i
    by_cases hi : i = e
    · subst i
      simp [split, Equiv.funSplitAt_symm_apply]
    · simp [split, base, Equiv.funSplitAt_symm_apply, hi]
  simp only [setVal, hb, ← Finset.mul_sum, gSum, mul_zero]

private theorem constraintProduct_update {q : ℕ} {rows : List (Row c.edgeCount)}
    (p : Palette Qbar q) (a : Fin c.edgeCount → Fin q) (e : Fin c.edgeCount)
    (y : Fin q) (out : e ∉ sidePorts rows) :
    (rows.map (rowValue p.left (Function.update a e y))).prod =
      (rows.map (rowValue p.left a)).prod := by
  congr 1
  apply List.map_congr_left
  intro row hr
  rw [← row.listedTensor_onPorts, ← row.listedTensor_onPorts]
  congr 1
  funext i
  have notHere : row.ports.get i ≠ e := fun equal =>
    out (List.mem_flatMap.mpr ⟨row, hr, by rw [← equal]; exact List.get_mem _ i⟩)
  exact Function.update_of_ne notHere _ _

private theorem structuralProduct_update {q : ℕ} {rows : List (Row c.edgeCount)}
    (p : Palette Qbar q) (a : Fin c.edgeCount → Fin q) (e : Fin c.edgeCount)
    (y : Fin q) (out : e ∉ sidePorts rows) :
    (rows.map (structuralValue p (Function.update a e y))).prod =
      (rows.map (structuralValue p a)).prod := by
  congr 1
  apply List.map_congr_left
  intro row hr
  rw [← row.structuralTensor_onPorts, ← row.structuralTensor_onPorts]
  congr 1
  funext i
  have notHere : row.ports.get i ≠ e := fun equal =>
    out (List.mem_flatMap.mpr ⟨row, hr, by rw [← equal]; exact List.get_mem _ i⟩)
  exact Function.update_of_ne notHere _ _

include valid in
/-- A unary variable attached to a constraint cancels in a pinned rank-one
gadget whose unary factors have zero sum. -/
theorem rankOneCSP_gadget_right_degree_of_touch [NeZero q] (x : Fin c.legs.length → Fin q)
    (sums : ∀ i, ∑ y, f i y = 0)
    {row : Row c.edgeCount} (hr : row ∈ c.right)
    (touchesConstraint : ∃ e ∈ row.ports, (e, false) ∉ c.legs)
    (nonzero : gadgetValue (cspPalette (Signature.rankOneTensor f)) c x ≠ 0) :
    2 ≤ row.ports.length := by
  classical
  obtain ⟨r, rfl⟩ := List.mem_iff_get.mp hr
  let right := c.right.get r
  have hr : right ∈ c.right := List.get_mem _ _
  by_contra! tooShort
  have rightLength : right.ports.length = 1 := by
    change right.ports.length < 2 at tooShort
    have positive : 0 < right.ports.length := (right_data f valid r).2
    omega
  obtain ⟨e, onRight, notFalse⟩ := touchesConstraint
  have singleton : right.ports = [e] := by
    obtain ⟨j, hj⟩ := List.length_eq_one_iff.mp rightLength
    have same : e = j := List.mem_singleton.mp (hj ▸ onRight)
    simpa only [same] using hj
  have rightCount : (sidePorts c.right).count e = 1 := by
    have mem : e ∈ sidePorts c.right := List.mem_flatMap.mpr ⟨right, hr, onRight⟩
    have pos := List.count_pos_iff.mpr mem
    have h := (valid.2.2 e).2.1
    omega
  have notTrue : (e, true) ∉ c.legs := by
    intro he
    have pos := List.count_pos_iff.mpr he
    have h := (valid.2.2 e).2.1
    omega
  have notPinned (i : Fin c.legs.length) : (c.legs.get i).1 ≠ e := by
    intro equal
    have mem := List.get_mem c.legs i
    rcases h : c.legs.get i with ⟨e', side⟩
    rw [h] at equal mem
    change e' = e at equal
    subst e'
    cases side
    · exact notFalse mem
    · exact notTrue mem
  have leftCount : (sidePorts c.left).count e = 1 := by
    have absent := List.count_eq_zero_of_not_mem notFalse
    have h := (valid.2.2 e).1
    omega
  obtain ⟨left, hl, onLeft⟩ := List.mem_flatMap.mp (List.count_pos_iff.mp
    (show 0 < (sidePorts c.left).count e by omega))
  obtain ⟨i, port⟩ := List.mem_iff_get.mp onLeft
  obtain ⟨before, after, leftSplit, _⟩ := List.eq_append_cons_of_mem hl
  obtain ⟨pre, post, rightSplit, _⟩ := List.eq_append_cons_of_mem hr
  obtain ⟨beforeOut, afterOut⟩ := count_split_row e c.left before after left leftSplit onLeft leftCount
  obtain ⟨preOut, postOut⟩ := count_split_row e c.right pre post right rightSplit onRight rightCount
  have distinct : left.ports.Nodup := List.nodup_iff_count_le_one.mpr (fun edge => by
    have h := (valid.2.2 edge).1
    rw [leftSplit, sidePorts, List.flatMap_append, List.flatMap_cons, List.count_append,
      List.count_append] at h
    omega)
  let p := cspPalette (Signature.rankOneTensor f)
  let unary (j : Fin left.ports.length) := f (j.cast (rankOneCSP_left_arity f valid hl))
  have leftValue (a : Fin c.edgeCount → Fin q) :
      rowValue p.left a left = ∏ j, unary j (a (left.ports.get j)) := by
    obtain ⟨r, rfl⟩ := List.mem_iff_get.mp hl
    exact leftRowValue f valid a r
  have rightValue (a : Fin c.edgeCount → Fin q) : structuralValue p a right = 1 := by
    have label : right.label = p.right.length := (right_data f valid r).1
    simp [structuralValue, p, cspPalette, label, singleton]
  apply nonzero
  unfold gadgetValue
  apply sum_zero_of_update _ e (unary i) (sums _)
  intro a
  let leftRest := (before.map (rowValue p.left a)).prod *
    (∏ j ∈ Finset.univ.erase i, unary j (a (left.ports.get j))) *
    (after.map (rowValue p.left a)).prod
  let rightRest := (pre.map (structuralValue p a)).prod * (post.map (structuralValue p a)).prod
  refine ⟨if ∀ j, a (c.legs.get j).1 = x j then leftRest * rightRest else 0, fun y => ?_⟩
  let updated := Function.update a e y
  have pinEq (j : Fin c.legs.length) : updated (c.legs.get j).1 = a (c.legs.get j).1 :=
    Function.update_of_ne (notPinned j) _ _
  simp only [show Function.update a e y = updated from rfl, pinEq]
  by_cases pinned : ∀ j, a (c.legs.get j).1 = x j
  · rw [ite_eq_left pinned, ite_eq_left pinned]
    have leftEntry : rowValue p.left updated left =
        (∏ j ∈ Finset.univ.erase i, unary j (a (left.ports.get j))) * unary i y := by
      rw [leftValue, ← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i)]
      have valueAt : updated (left.ports.get i) = y := by rw [port]; simp [updated]
      rw [valueAt]
      congr 1
      apply Finset.prod_congr rfl
      intro j hj
      rw [show updated (left.ports.get j) = a (left.ports.get j) from
        Function.update_of_ne (fun eq => (Finset.ne_of_mem_erase hj)
          (distinct.get_inj_iff.mp (eq.trans port.symm))) _ _]
    change c.weight p updated = (leftRest * rightRest) * unary i y
    rw [Code.weight, leftSplit, rightSplit]
    simp only [List.map_append, List.prod_append, List.map_cons, List.prod_cons, leftEntry, rightValue,
      updated, constraintProduct_update p a e y beforeOut, constraintProduct_update p a e y afterOut,
      structuralProduct_update p a e y preOut, structuralProduct_update p a e y postOut]
    dsimp only [leftRest, rightRest]
    ring
  · rw [ite_eq_right pinned, ite_eq_right pinned, zero_mul]

include valid in
/-- Every variable has degree at least two in a nonzero pinned gadget in
which every variable meets a constraint and the unary factors have zero sum. -/
theorem rankOneCSP_gadget_right_degree [NeZero q] (x : Fin c.legs.length → Fin q)
    (sums : ∀ i, ∑ y, f i y = 0)
    (touchesConstraint : ∀ row ∈ c.right, ∃ e ∈ row.ports, (e, false) ∉ c.legs)
    (nonzero : gadgetValue (cspPalette (Signature.rankOneTensor f)) c x ≠ 0) :
    ∀ row ∈ c.right, 2 ≤ row.ports.length :=
  fun row hr => rankOneCSP_gadget_right_degree_of_touch f valid x sums hr
    (touchesConstraint row hr) nonzero

end Undec.Code
