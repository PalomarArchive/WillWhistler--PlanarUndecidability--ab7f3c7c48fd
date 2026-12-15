module

public import Undec.SingleConstraint.PlatonicValues
public import Undec.Network.Rotation

/-! Factoring an alternating-tile network into independent variable moments. -/

@[expose] public section

namespace Undec.SingleConstraint

open Undec.Core.Holant Undec.Core.Holant.Problem
open scoped Classical BigOperators

/-- Closed unit-incidence data over the alternating tensor and all equalities. -/
def TileIncidences (ω : Qbar) (m : ℕ) (c : Code) : Prop :=
  c.legs = [] ∧ c.WellFormed (cspPalette (alternatingTile ω m))

private abbrev RowPort {e : ℕ} (rows : List (Row e)) :=
  Σ row : Fin rows.length, Fin (rows.get row).ports.length

private noncomputable def sideEquiv {e : ℕ} (rows : List (Row e))
    (counts : ∀ edge : Fin e, (sidePorts rows).count edge = 1) : RowPort rows ≃ Fin e :=
  Equiv.ofBijective (fun port => (rows.get port.1).ports.get port.2) (by
    change Function.Bijective (EdgeCSP.portIncidenceMap
      (fun r : Fin rows.length => (rows.get r).ports.length) (fun r i => (rows.get r).ports.get i))
    apply EdgeCSP.portIncidenceMap_bijective_of_hasDegree_one
    intro edge
    unfold EdgeCSP.incidenceDegree
    simp_rw [Bridge.card_ports_eq_count]
    rw [← Fin.sum_ofFn]
    have mapped : (List.ofFn fun r : Fin rows.length => (rows.get r).ports.count edge) =
        rows.map (fun row => row.ports.count edge) := by
      rw [show (fun r : Fin rows.length => (rows.get r).ports.count edge) =
          (fun row : Row e => row.ports.count edge) ∘ rows.get from rfl,
        ← List.map_ofFn, List.ofFn_get]
    rw [mapped]
    change (rows.map (List.count edge ∘ Row.ports)).sum = 1
    rw [← List.count_flatMap]
    exact counts edge)

private theorem sideEquiv_apply {e : ℕ} (rows : List (Row e))
    (counts : ∀ edge : Fin e, (sidePorts rows).count edge = 1) (port : RowPort rows) :
    sideEquiv rows counts port = (rows.get port.1).ports.get port.2 := rfl

namespace TileIncidences

variable {ω : Qbar} {m : ℕ} {c : Code} (h : TileIncidences ω m c)

private noncomputable def leftEquiv : RowPort c.left ≃ Fin c.edgeCount :=
  sideEquiv c.left fun e => by simpa [h.1] using (h.2.2.2 e).1

private noncomputable def rightEquiv : RowPort c.right ≃ Fin c.edgeCount :=
  sideEquiv c.right fun e => by simpa [h.1] using (h.2.2.2 e).2.1

theorem leftArity (h : TileIncidences ω m c) (r : Fin c.left.length) :
    (c.left.get r).ports.length = 2 * m := by
  obtain ⟨label, arity⟩ := h.2.1 _ (List.get_mem c.left r)
  simpa [cspPalette, alternatingTile] using arity

theorem rightValid (h : TileIncidences ω m c) (r : Fin c.right.length) :
    (c.right.get r).label = 0 ∧ 0 < (c.right.get r).ports.length := by
  rcases h.2.2.1 _ (List.get_mem c.right r) with invalid | valid
  · obtain ⟨bound, _⟩ := invalid
    simp [cspPalette] at bound
  · exact ⟨valid.2.1, List.length_pos_of_ne_nil valid.2.2⟩

/-- An edge has its even or odd port number at the unique constraint it meets. -/
@[no_expose] def evenLeg (edge : Fin c.edgeCount) : Prop := ((h.leftEquiv).symm edge).2.val % 2 = 0

/-- The index of the unique variable at this edge. -/
@[no_expose] noncomputable def variableAt (edge : Fin c.edgeCount) : Fin c.right.length :=
  ((h.rightEquiv).symm edge).1

@[simp] theorem evenLeg_leftPort (r : Fin c.left.length) (i : Fin (c.left.get r).ports.length) :
    h.evenLeg ((c.left.get r).ports.get i) ↔ i.val % 2 = 0 := by
  rw [← show h.leftEquiv ⟨r, i⟩ = (c.left.get r).ports.get i from sideEquiv_apply _ _ _]
  unfold evenLeg
  rw [Equiv.symm_apply_apply]

@[simp] theorem variableAt_rightPort (r : Fin c.right.length)
    (i : Fin (c.right.get r).ports.length) : h.variableAt ((c.right.get r).ports.get i) = r := by
  rw [← show h.rightEquiv ⟨r, i⟩ = (c.right.get r).ports.get i from sideEquiv_apply _ _ _]
  simp [variableAt]

theorem exists_leftPort (h : TileIncidences ω m c) (edge : Fin c.edgeCount) :
    ∃ r : Fin c.left.length, ∃ i : Fin (c.left.get r).ports.length,
      (c.left.get r).ports.get i = edge := by
  obtain ⟨⟨row, slot⟩, rfl⟩ := h.leftEquiv.surjective edge
  have occurs : h.leftEquiv ⟨row, slot⟩ = (c.left.get row).ports.get slot :=
    sideEquiv_apply c.left _ ⟨row, slot⟩
  exact ⟨row, slot, occurs.symm⟩

theorem exists_rightPort (edge : Fin c.edgeCount) :
    ∃ i : Fin (c.right.get (h.variableAt edge)).ports.length,
      (c.right.get (h.variableAt edge)).ports.get i = edge := by
  refine ⟨(h.rightEquiv.symm edge).2, ?_⟩
  exact (sideEquiv_apply _ _ _).symm.trans (h.rightEquiv.apply_symm_apply edge)

private theorem leftRow_value (h : TileIncidences ω m c) (colour : Fin c.edgeCount → Fin 5)
    (r : Fin c.left.length) :
    rowValue (cspPalette (alternatingTile ω m)).left colour (c.left.get r) =
      ∏ i : Fin (c.left.get r).ports.length,
        if i.val % 2 = 0 then unaryU (colour ((c.left.get r).ports.get i))
        else unaryS ω (colour ((c.left.get r).ports.get i)) := by
  obtain ⟨valid, arity⟩ := h.2.1 _ (List.get_mem c.left r)
  rw [rowValue, dite_eq_left valid, dite_eq_left arity]
  let row := c.left.get r
  let f (i : Fin row.ports.length) : Qbar :=
    if i.val % 2 = 0 then unaryU (colour (row.ports.get i)) else unaryS ω (colour (row.ports.get i))
  have table (sig : Signature Qbar 5) (hs : sig = alternatingTile ω m)
      (hlen : row.ports.length = sig.arity) :
      sig.table (fun i => colour (row.ports.get (i.cast hlen.symm))) = ∏ i, f i := by
    subst sig
    exact Equiv.prod_comp (finCongr hlen).symm f
  apply table _ _ arity
  simpa only [cspPalette, List.mem_singleton] using
    List.get_mem ((cspPalette (alternatingTile ω m)).left) ⟨row.label, valid⟩

private noncomputable def portWeight (colour : Fin c.edgeCount → Fin 5) (edge : Fin c.edgeCount) : Qbar :=
  if h.evenLeg edge then unaryU (colour edge) else unaryS ω (colour edge)

private theorem leftProduct (colour : Fin c.edgeCount → Fin 5) :
    (c.left.map (rowValue (cspPalette (alternatingTile ω m)).left colour)).prod =
      ∏ edge, h.portWeight colour edge := by
  rw [← Fin.prod_univ_fun_getElem, ← Equiv.prod_comp h.leftEquiv, Fintype.prod_sigma]
  apply Finset.prod_congr rfl
  intro r _
  change rowValue _ colour (c.left.get r) = _
  rw [h.leftRow_value colour r]
  apply Finset.prod_congr rfl
  intro i _
  rw [show h.leftEquiv ⟨r, i⟩ = (c.left.get r).ports.get i from sideEquiv_apply _ _ _]
  simp only [portWeight, evenLeg_leftPort]

private def Uniform (colour : Fin c.edgeCount → Fin 5) : Prop :=
  ∀ r : Fin c.right.length, ∀ a b : Fin (c.right.get r).ports.length,
    colour ((c.right.get r).ports.get a) = colour ((c.right.get r).ports.get b)

private theorem rightProduct (h : TileIncidences ω m c) (colour : Fin c.edgeCount → Fin 5) :
    (c.right.map (structuralValue (cspPalette (alternatingTile ω m)) colour)).prod =
      if Uniform (c := c) colour then 1 else 0 := by
  have row (r : Fin c.right.length) :
      structuralValue (cspPalette (alternatingTile ω m)) colour (c.right.get r) =
        if ∀ a b : Fin (c.right.get r).ports.length,
          colour ((c.right.get r).ports.get a) = colour ((c.right.get r).ports.get b) then 1 else 0 := by
    have same : (∀ a ∈ (c.right.get r).ports, ∀ b ∈ (c.right.get r).ports, colour a = colour b) ↔
        ∀ a b : Fin (c.right.get r).ports.length,
          colour ((c.right.get r).ports.get a) = colour ((c.right.get r).ports.get b) := by
      constructor
      · intro constant a b
        exact constant _ (List.get_mem _ _) _ (List.get_mem _ _)
      · intro constant a ha b hb
        obtain ⟨i, rfl⟩ := List.mem_iff_get.mp ha
        obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hb
        exact constant i j
    simp only [structuralValue, cspPalette, List.length_nil, (h.rightValid r).1,
      and_self, ite_true, same]
  rw [← Fin.prod_univ_fun_getElem]
  change (∏ r : Fin c.right.length, structuralValue _ colour (c.right.get r)) = _
  simp_rw [row]
  by_cases constant : Uniform (c := c) colour
  · rw [ite_eq_left constant]
    exact Finset.prod_eq_one fun r _ => ite_eq_left (constant r)
  · rw [ite_eq_right constant]
    obtain ⟨r, bad⟩ := not_forall.mp constant
    exact Finset.prod_eq_zero (Finset.mem_univ r) (ite_eq_right bad)

private noncomputable def colourEquiv : (Fin c.right.length → Fin 5) ≃
    {colour : Fin c.edgeCount → Fin 5 // Uniform (c := c) colour} where
  toFun colour := ⟨colour ∘ h.variableAt, fun r a b => by
    change colour (h.variableAt ((c.right.get r).ports.get a)) =
      colour (h.variableAt ((c.right.get r).ports.get b))
    rw [h.variableAt_rightPort, h.variableAt_rightPort]⟩
  invFun colour r := colour.val ((c.right.get r).ports.get ⟨0, (h.rightValid r).2⟩)
  left_inv colour := by
    funext r
    change colour (h.variableAt ((c.right.get r).ports.get ⟨0, (h.rightValid r).2⟩)) = colour r
    rw [h.variableAt_rightPort]
  right_inv colour := by
    apply Subtype.ext
    funext edge
    obtain ⟨i, hi⟩ := h.exists_rightPort edge
    exact (colour.property (h.variableAt edge) _ i).trans (congrArg colour.val hi)

/-- The number of `u`-legs on each variable. -/
noncomputable def uCount (r : Fin c.right.length) : ℕ :=
  (Finset.univ.filter fun edge => h.variableAt edge = r ∧ h.evenLeg edge).card

/-- The number of `s`-legs on each variable. -/
noncomputable def sCount (r : Fin c.right.length) : ℕ :=
  (Finset.univ.filter fun edge => h.variableAt edge = r ∧ ¬ h.evenLeg edge).card

private theorem card_variable_ports (r : Fin c.right.length) (p : Fin c.edgeCount → Prop)
    [DecidablePred (fun i : Fin (c.right.get r).ports.length => p ((c.right.get r).ports.get i))]
    [DecidablePred (fun e => h.variableAt e = r ∧ p e)] :
    (Finset.univ.filter (fun i : Fin (c.right.get r).ports.length => p ((c.right.get r).ports.get i))).card =
      (Finset.univ.filter (fun e => h.variableAt e = r ∧ p e)).card := by
  let index (i : {i : Fin (c.right.get r).ports.length // p ((c.right.get r).ports.get i)}) :
      {e : Fin c.edgeCount // h.variableAt e = r ∧ p e} :=
    ⟨(c.right.get r).ports.get i.val, h.variableAt_rightPort r i.val, i.property⟩
  let e := Equiv.ofBijective index (by
    constructor
    · intro i j same
      have ports : (c.right.get r).ports.get i.val = (c.right.get r).ports.get j.val :=
        congrArg Subtype.val same
      have args : (⟨r, i.val⟩ : RowPort c.right) = ⟨r, j.val⟩ := by
        apply h.rightEquiv.injective
        exact ports
      exact Subtype.ext (eq_of_heq (Sigma.mk.inj_iff.mp args).2)
    · intro e
      have existsPort (x : Fin c.edgeCount) (eq : h.variableAt x = r) :
          ∃ i : Fin (c.right.get r).ports.length, (c.right.get r).ports.get i = x :=
        eq ▸ h.exists_rightPort x
      obtain ⟨i, hi⟩ := existsPort e.val e.property.1
      exact ⟨⟨i, hi.symm ▸ e.property.2⟩, Subtype.ext hi⟩)
  simpa only [Fintype.card_subtype] using Fintype.card_congr e

theorem counts_even_ports (r : Fin c.right.length) (even : ∀ e ∈ (c.right.get r).ports, h.evenLeg e) :
    h.uCount r = (c.right.get r).ports.length ∧ h.sCount r = 0 := by
  have each i := even ((c.right.get r).ports.get i) (List.get_mem _ i)
  constructor
  · rw [uCount, ← h.card_variable_ports r h.evenLeg]
    rw [Finset.filter_true_of_mem (fun i _ => each i)]
    simp
  · rw [sCount, ← h.card_variable_ports r (fun e => ¬ h.evenLeg e)]
    rw [Finset.filter_false_of_mem (fun i _ no => no (each i))]
    rfl

theorem counts_odd_ports (r : Fin c.right.length) (odd : ∀ e ∈ (c.right.get r).ports, ¬ h.evenLeg e) :
    h.uCount r = 0 ∧ h.sCount r = (c.right.get r).ports.length := by
  have each i := odd ((c.right.get r).ports.get i) (List.get_mem _ i)
  constructor
  · rw [uCount, ← h.card_variable_ports r h.evenLeg]
    rw [Finset.filter_false_of_mem (fun i _ => each i)]
    rfl
  · rw [sCount, ← h.card_variable_ports r (fun e => ¬ h.evenLeg e)]
    rw [Finset.filter_true_of_mem (fun i _ => each i)]
    simp

private theorem stateSum (F : (Fin c.edgeCount → Fin 5) → Qbar) :
    (∑ colour, if Uniform (c := c) colour then F colour else 0) =
      ∑ colour : Fin c.right.length → Fin 5, F (colour ∘ h.variableAt) := by
  rw [← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
  exact (Equiv.sum_comp h.colourEquiv (fun colour => F colour.val)).symm

private theorem variableProduct (colour : Fin c.right.length → Fin 5) :
    (∏ edge, h.portWeight (colour ∘ h.variableAt) edge) =
      ∏ r, unaryU (colour r) ^ h.uCount r * unaryS ω (colour r) ^ h.sCount r := by
  rw [← Finset.prod_fiberwise (g := h.variableAt) Finset.univ]
  apply Finset.prod_congr rfl
  intro r _
  rw [← Finset.prod_filter_mul_prod_filter_not _ h.evenLeg]
  simp only [Finset.filter_filter]
  have first : ∀ e ∈ Finset.univ.filter (fun e => h.variableAt e = r ∧ h.evenLeg e),
      h.portWeight (colour ∘ h.variableAt) e = unaryU (colour r) := by
    intro edge he
    obtain ⟨hv, even⟩ := (Finset.mem_filter.mp he).2
    simp [portWeight, hv, even]
  have second : ∀ e ∈ Finset.univ.filter (fun e => h.variableAt e = r ∧ ¬ h.evenLeg e),
      h.portWeight (colour ∘ h.variableAt) e = unaryS ω (colour r) := by
    intro edge he
    obtain ⟨hv, odd⟩ := (Finset.mem_filter.mp he).2
    simp [portWeight, hv, odd]
  rw [Finset.prod_congr rfl first, Finset.prod_congr rfl second]
  simp [uCount, sCount]

/-- The network value factors into one mixed moment for each structural variable. -/
theorem value_eq_mixedMoments :
    holant (cspPalette (alternatingTile ω m)) c =
      ∏ r : Fin c.right.length, mixedMoment ω (h.uCount r) (h.sCount r) := by
  unfold holant Code.weight
  simp_rw [h.leftProduct, h.rightProduct, mul_ite, mul_one, mul_zero]
  rw [h.stateSum]
  simp_rw [h.variableProduct]
  exact (Fintype.prod_sum (fun (r : Fin c.right.length) (value : Fin 5) =>
    unaryU value ^ h.uCount r * unaryS ω value ^ h.sCount r)).symm

theorem edgeCount_eq (h : TileIncidences ω m c) : c.edgeCount = 2 * (m * c.left.length) := by
  have card := Fintype.card_congr h.leftEquiv
  simp only [Fintype.card_sigma, Fintype.card_fin, h.leftArity, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at card
  exact card.symm.trans (by ac_rfl)

private def paritySlots (m b : ℕ) (hb : b < 2) :
    {i : Fin (2 * m) // i.val % 2 = b} ≃ Fin m where
  toFun i := ⟨i.val.val / 2, by have hi := i.val.isLt; omega⟩
  invFun j := ⟨⟨2 * j.val + b, by have hj := j.isLt; omega⟩, by dsimp; omega⟩
  left_inv i := by
    apply Subtype.ext
    apply Fin.ext
    have hi := i.property
    change 2 * (i.val.val / 2) + b = i.val.val
    omega
  right_inv j := by
    apply Fin.ext
    change (2 * j.val + b) / 2 = j.val
    omega

private theorem edgeParityCount (b : ℕ) (hb : b < 2) :
    (Finset.univ.filter (fun e => (h.leftEquiv.symm e).2.val % 2 = b)).card = m * c.left.length := by
  let slotFirst : {port : RowPort c.left // port.2.val % 2 = b} ≃
      (Σ r : Fin c.left.length, {i : Fin (c.left.get r).ports.length // i.val % 2 = b}) :=
    ⟨fun x => ⟨x.val.1, ⟨x.val.2, x.property⟩⟩, fun x => ⟨⟨x.1, x.2.val⟩, x.2.property⟩,
      fun _ => rfl, fun _ => rfl⟩
  let edgeSlots : {e : Fin c.edgeCount // (h.leftEquiv.symm e).2.val % 2 = b} ≃
      {port : RowPort c.left // port.2.val % 2 = b} :=
    h.leftEquiv.symm.subtypeEquiv (fun _ => Iff.rfl)
  let equalSize := Equiv.sigmaCongrRight (fun r : Fin c.left.length =>
    ((finCongr (h.leftArity r)).subtypeEquiv (fun _ => Iff.rfl)).trans (paritySlots m b hb))
  have card := Fintype.card_congr ((edgeSlots.trans slotFirst).trans equalSize)
  simp only [Fintype.card_subtype, Fintype.card_sigma, Fintype.card_fin, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at card
  exact card.trans (Nat.mul_comm _ _)

private theorem sum_counts (p : Fin c.edgeCount → Prop) :
    (∑ r, (Finset.univ.filter (fun e => h.variableAt e = r ∧ p e)).card) =
      (Finset.univ.filter p).card := by
  simpa only [Finset.filter_filter, and_comm] using
    (Finset.card_eq_sum_card_fiberwise (s := Finset.univ.filter p) (t := Finset.univ)
      (f := h.variableAt) (fun _ _ => Finset.mem_univ _)).symm

theorem sum_uCount (h : TileIncidences ω m c) : (∑ r, h.uCount r) = m * c.left.length := by
  calc
    _ = (Finset.univ.filter h.evenLeg).card := h.sum_counts h.evenLeg
    _ = (Finset.univ.filter (fun e => (h.leftEquiv.symm e).2.val % 2 = 0)).card := by
      congr 1
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, evenLeg]
    _ = _ := h.edgeParityCount 0 (by decide)

theorem sum_sCount (h : TileIncidences ω m c) : (∑ r, h.sCount r) = m * c.left.length := by
  calc
    _ = (Finset.univ.filter (fun e => ¬ h.evenLeg e)).card := by
      convert h.sum_counts (fun e => ¬ h.evenLeg e) using 1
      · apply Finset.sum_congr rfl
        intro r _
        unfold sCount
        congr 1
        ext e
        simp only [Finset.mem_filter]
      · congr 1
        ext e
        simp only [Finset.mem_filter]
    _ = (Finset.univ.filter (fun e => (h.leftEquiv.symm e).2.val % 2 = 1)).card := by
      congr 1
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, evenLeg]
      rcases Nat.mod_two_eq_zero_or_one (h.leftEquiv.symm e).2.val with hr | hr <;> simp [hr]
    _ = _ := h.edgeParityCount 1 (by decide)

private theorem uCount_pos {r : Fin c.right.length} {e : Fin c.edgeCount}
    (he : h.variableAt e = r) (even : h.evenLeg e) : 0 < h.uCount r :=
  Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, he, even⟩⟩

private theorem sCount_pos {r : Fin c.right.length} {e : Fin c.edgeCount}
    (he : h.variableAt e = r) (odd : ¬ h.evenLeg e) : 0 < h.sCount r :=
  Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, he, odd⟩⟩

theorem variableKind (h : TileIncidences ω m c) (hω : IsPrimitiveRoot ω 3)
    (nonzero : holant (cspPalette (alternatingTile ω m)) c ≠ 0) (r : Fin c.right.length) :
    (2 ≤ h.uCount r ∧ h.sCount r = 0) ∨ (h.uCount r = 0 ∧ 3 ≤ h.sCount r) := by
  rw [h.value_eq_mixedMoments] at nonzero
  let edge := (c.right.get r).ports.get ⟨0, (h.rightValid r).2⟩
  have hv : h.variableAt edge = r := h.variableAt_rightPort _ _
  apply mixedMoment_nonzero_arity hω _ (Finset.prod_ne_zero_iff.mp nonzero r (Finset.mem_univ r))
  by_cases he : h.evenLeg edge
  · have positive := h.uCount_pos hv he
    omega
  · have positive := h.sCount_pos hv he
    omega

theorem evenLeg_iff_of_sameVariable (h : TileIncidences ω m c) (hω : IsPrimitiveRoot ω 3)
    (nonzero : holant (cspPalette (alternatingTile ω m)) c ≠ 0) {e f : Fin c.edgeCount}
    (same : h.variableAt e = h.variableAt f) : h.evenLeg e ↔ h.evenLeg f := by
  rcases h.variableKind hω nonzero (h.variableAt f) with ⟨_, hs⟩ | ⟨hu, _⟩
  · have even (x : Fin c.edgeCount) (hx : h.variableAt x = h.variableAt f) : h.evenLeg x := by
      by_contra odd
      have positive := h.sCount_pos hx odd
      omega
    simp [even e same, even f rfl]
  · have odd (x : Fin c.edgeCount) (hx : h.variableAt x = h.variableAt f) : ¬ h.evenLeg x := by
      intro even
      have positive := h.uCount_pos hx even
      omega
    simp [odd e same, odd f rfl]

theorem variableCount_bound (h : TileIncidences ω m c) (hω : IsPrimitiveRoot ω 3)
    (nonzero : holant (cspPalette (alternatingTile ω m)) c ≠ 0) :
    6 * c.right.length ≤ 5 * (m * c.left.length) := by
  have weighted : (∑ _r : Fin c.right.length, (6 : ℕ)) ≤
      (∑ r : Fin c.right.length, (3 * h.uCount r + 2 * h.sCount r)) := by
    apply Finset.sum_le_sum
    intro r _
    rcases h.variableKind hω nonzero r with ⟨hu, hs⟩ | ⟨hu, hs⟩ <;> omega
  have rows : (∑ _r : Fin c.right.length, (6 : ℕ)) = 6 * c.right.length := by simp [Nat.mul_comm]
  rw [rows, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h.sum_uCount, h.sum_sCount] at weighted
  exact weighted.trans_eq (by omega)

end TileIncidences

end Undec.SingleConstraint
