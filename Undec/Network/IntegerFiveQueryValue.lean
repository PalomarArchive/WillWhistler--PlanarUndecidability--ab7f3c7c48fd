module

public import Undec.Network.IntegerFiveEdge
public import Undec.Network.IntegerFiveQueryGeometry
public import Undec.Core.Holant.Problem.PlanarPottsFixedFieldPoint

/-! Exact state sums for the signed Potts query. -/

@[expose] public section

namespace Undec.IntegerFiveValues

open Core.Holant.Problem Core.Holant.Source
open scoped BigOperators Classical

private abbrev SourceState (input : PlanarPottsInput) := Fin input.val.dartCount → Fin 5

private abbrev QueryState (input : PlanarPottsInput) := Fin (3 * input.val.dartCount) → Fin 5

private def RotationConstant (input : PlanarPottsInput) (a : SourceState input) : Prop :=
  ∀ d, a (input.val.rotation d) = a d

private def readTag (input : PlanarPottsInput) (s : QueryState input) (i : Fin 3) : SourceState input :=
  fun d => s (cubicQueryEdge i d)

private def LoopConstant (input : PlanarPottsInput) (s : QueryState input) : Prop :=
  ∀ d, readTag input s 2 d = readTag input s 1 (input.val.pairing d)

private theorem queryRightRows_label (input : PlanarPottsInput) (j : ℕ) {row : Row (3 * input.val.dartCount)}
    (mem : row ∈ (cubicQueryCode j input).right) : row.label = 0 := by
  rcases List.mem_append.mp mem with hr | hr <;> obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr <;> rfl

private theorem queryRightRows_uniform_iff (input : PlanarPottsInput) (j : ℕ) (s : QueryState input) :
    (∀ row ∈ (cubicQueryCode j input).right, ∀ a ∈ row.ports, ∀ b ∈ row.ports, s a = s b) ↔
      RotationConstant input (readTag input s 0) ∧ LoopConstant input s := by
  let A := input.val.canonicalOrderedRowsCertificate input.property.1
  let rows := A.rows.map (fun row => (⟨0, row.map (cubicQueryEdge 0)⟩ : Row (3 * input.val.dartCount)))
  let wires := (List.finRange input.val.dartCount).map (cubicQueryWireRow input)
  have loop (d : Fin input.val.dartCount) : (cubicQueryWireRow input d) ∈ wires :=
    List.mem_map.mpr ⟨_, List.mem_finRange _, rfl⟩
  constructor
  · intro h
    refine ⟨(cubicSourceRows_uniform_iff input _).mp ?_, ?_⟩
    · intro row mem a ha b hb
      exact h ⟨0, row.map (cubicQueryEdge 0)⟩
        (List.mem_append_left _ (List.mem_map.mpr ⟨row, mem, rfl⟩)) _
        (List.mem_map_of_mem ha) _ (List.mem_map_of_mem hb)
    · intro d
      let mate := input.val.pairing d
      have eq := h (cubicQueryWireRow input mate) (List.mem_append_right rows (loop mate))
        (cubicQueryEdge 2 (input.val.pairing mate)) (List.mem_cons_of_mem _ List.mem_cons_self)
        (cubicQueryEdge 1 mate) List.mem_cons_self
      change s (cubicQueryEdge 2 (input.val.pairing (input.val.pairing d))) = _ at eq
      rwa [input.property.1.2.1 d] at eq
  · rintro ⟨rotation, closed⟩ row mem a ha b hb
    rcases List.mem_append.mp mem with vertex | wire
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp vertex
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb
      exact (cubicSourceRows_uniform_iff input _).mpr rotation r hr i hi j hj
    · obtain ⟨d, _, rfl⟩ := List.mem_map.mp wire
      have eq := closed (input.val.pairing d)
      change s (cubicQueryEdge 2 (input.val.pairing d)) =
        s (cubicQueryEdge 1 (input.val.pairing (input.val.pairing d))) at eq
      rw [input.property.1.2.1 d] at eq
      change a ∈ [_, _] at ha
      change b ∈ [_, _] at hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [eq]

private def expandedAssignment (input : PlanarPottsInput) (a b : SourceState input) : QueryState input :=
  fun e =>
    let slot := (finProdFinEquiv : Fin 3 × Fin input.val.dartCount ≃ _).symm e
    ![a, b, fun d => b (input.val.pairing d)] slot.1 slot.2

private theorem readTag_expanded (input : PlanarPottsInput) (a b : SourceState input) (i : Fin 3) :
    readTag input (expandedAssignment input a b) i = ![a, b, fun d => b (input.val.pairing d)] i := by
  funext d
  unfold readTag expandedAssignment cubicQueryEdge
  rw [Equiv.symm_apply_apply]

private def assignmentEquiv (input : PlanarPottsInput) :
    ({a : SourceState input // RotationConstant input a} × SourceState input) ≃
      {s : QueryState input // RotationConstant input (readTag input s 0) ∧ LoopConstant input s} where
  toFun ab := ⟨expandedAssignment input ab.1.val ab.2, by
    constructor
    · rw [readTag_expanded]
      exact ab.1.property
    · intro d
      rw [readTag_expanded, readTag_expanded]
      rfl⟩
  invFun s := (⟨readTag input s.val 0, s.property.1⟩, readTag input s.val 1)
  left_inv := by
    intro ab
    refine Prod.ext (Subtype.ext ?_) ?_
    · change readTag input (expandedAssignment input ab.1.val ab.2) 0 = ab.1.val
      exact readTag_expanded input _ _ _
    · change readTag input (expandedAssignment input ab.1.val ab.2) 1 = ab.2
      exact readTag_expanded input _ _ _
  right_inv := by
    intro s
    apply Subtype.ext
    funext e
    obtain ⟨⟨i, d⟩, rfl⟩ := finProdFinEquiv.surjective e
    change readTag input (expandedAssignment input (readTag input s.val 0) (readTag input s.val 1)) i d = _
    rw [readTag_expanded]
    fin_cases i
    · rfl
    · rfl
    · exact (s.property.2 d).symm

variable {K : Type} [CommRing K] {p : Palette K 5}

private theorem queryWeight (mode : p.equalities = true) (right : p.right = [])
    (j : Fin p.left.length) (signature : p.left.get j = cubicTensor K)
    (input : PlanarPottsInput) (s : QueryState input) :
    (cubicQueryCode j.val input).weight p s =
      if RotationConstant input (readTag input s 0) ∧ LoopConstant input s then
        ∏ d, (cubicEntry ![readTag input s 0 d, readTag input s 1 d, readTag input s 2 d] : K)
      else 0 := by
  classical
  let c := cubicQueryCode j.val input
  let U := fun row : Row (3 * input.val.dartCount) => ∀ a ∈ row.ports, ∀ b ∈ row.ports, s a = s b
  have eqval {row} (mem : row ∈ c.right) : structuralValue p s row = if U row then 1 else 0 := by
    simp [structuralValue, mode, right, queryRightRows_label input j.val mem, U]
  have leftValue : (c.left.map (rowValue p.left s)).prod =
      ∏ d, (cubicEntry ![readTag input s 0 d, readTag input s 1 d, readTag input s 2 d] : K) := by
    unfold c cubicQueryCode
    simp only [List.finRange, List.map_ofFn, Fin.prod_ofFn, Function.comp_apply,
      cubicRowValue j signature, readTag]
  unfold Code.weight
  rw [leftValue]
  by_cases uniform : ∀ row ∈ c.right, U row
  · have rot := (queryRightRows_uniform_iff input j.val s).mp uniform
    rw [ite_eq_left rot]
    have prod : (c.right.map (structuralValue p s)).prod = 1 := by
      refine List.prod_eq_one (fun x hx => ?_)
      obtain ⟨row, hr, rfl⟩ := List.mem_map.mp hx
      rw [eqval hr, ite_eq_left (uniform row hr)]
    rw [prod, mul_one]
  · have rot := uniform ∘ (queryRightRows_uniform_iff input j.val s).mpr
    rw [ite_eq_right rot]
    push Not at uniform
    obtain ⟨row, hr, hrow⟩ := uniform
    have zero : structuralValue p s row = 0 := (eqval hr).trans (ite_eq_right hrow)
    rw [List.prod_eq_zero (List.mem_map.mpr ⟨row, hr, zero⟩), mul_zero]

private theorem contractWires (input : PlanarPottsInput) (a : SourceState input) :
    (∑ b : SourceState input,
      ∏ d, (cubicEntry ![a d, b d, b (input.val.pairing d)] : K)) =
    ∏ d ∈ planarPottsEdgeRepresentatives input.val,
      (signedEdgeEntry ![a d, a (input.val.pairing d)] : K) := by
  classical
  let A := FinitePairing.LowerEndpoint input.val.pairing
  let : Finite A := Finite.of_injective Subtype.val Subtype.val_injective
  let : Fintype A := Fintype.ofFinite _
  let edge : A × Fin 2 ≃ Fin input.val.dartCount :=
    ((Equiv.prodCongr (Equiv.refl A) finTwoEquiv).trans (Equiv.prodComm A Bool)).trans
      (FinitePairing.boolProdLowerEndpointEquiv _ input.property.1.2.1 input.property.1.2.2)
  have first (d : A) : edge (d, 0) = d.val := rfl
  have last (d : A) : edge (d, 1) = input.val.pairing d.val := rfl
  let state : (A → Fin 2 → Fin 5) ≃ SourceState input :=
    (Equiv.curry A (Fin 2) (Fin 5)).symm.trans (Equiv.arrowCongr edge (Equiv.refl _))
  have applyState (z : A → Fin 2 → Fin 5) (d : A) (i : Fin 2) : state z (edge (d, i)) = z d i := by
    change z (edge.symm (edge (d,i))).1 (edge.symm (edge (d,i))).2 = _
    rw [Equiv.symm_apply_apply]
  let site (d : A) (z : Fin 2 → Fin 5) :=
    (cubicEntry ![a d.val, z 0, z 1] : K) *
      (cubicEntry ![a (input.val.pairing d.val), z 1, z 0] : K)
  calc
    _ = ∑ z : A → Fin 2 → Fin 5, ∏ d : A, site d (z d) := by
      rw [← Equiv.sum_comp state]
      apply Finset.sum_congr rfl
      intro z _
      rw [← Equiv.prod_comp edge, Fintype.prod_prod_type]
      apply Finset.prod_congr rfl
      intro d _
      rw [Fin.prod_univ_two]
      have b0 : state z d.val = z d 0 := (first d) ▸ applyState z d 0
      have b1 : state z (input.val.pairing d.val) = z d 1 := (last d) ▸ applyState z d 1
      simp only [first, last, input.property.1.2.1 d.val, b0, b1, site]
    _ = ∏ d : A, ∑ z : Fin 2 → Fin 5, site d z := (Fintype.prod_sum site).symm
    _ = ∏ d : A, (signedEdgeEntry ![a d.val, a (input.val.pairing d.val)] : K) := by
      refine Finset.prod_congr rfl fun d _ => ?_
      simp only [site, ← Int.cast_mul, ← Int.cast_sum]
      exact congrArg (fun v : ℤ => (v : K)) (sum_cubicEntry_pair ![a d.val, a (input.val.pairing d.val)])
    _ = _ := (Finset.prod_subtype (p := fun d => d < input.val.pairing d)
      (F := (inferInstance : Fintype A)) (planarPottsEdgeRepresentatives input.val)
      (fun d => by simp [planarPottsEdgeRepresentatives])
      (fun d => (signedEdgeEntry ![a d, a (input.val.pairing d)] : K))).symm

private theorem cubicQueryCode_spinSum (mode : p.equalities = true) (right : p.right = [])
    (j : Fin p.left.length) (signature : p.left.get j = cubicTensor K) (input : PlanarPottsInput) :
    holant p (cubicQueryCode j.val input) =
      ∑ a : SourceState input, if RotationConstant input a then
        ∏ d ∈ planarPottsEdgeRepresentatives input.val,
          (signedEdgeEntry ![a d, a (input.val.pairing d)] : K)
      else 0 := by
  classical
  let f (s : QueryState input) : K :=
    ∏ d, (cubicEntry ![readTag input s 0 d, readTag input s 1 d, readTag input s 2 d] : K)
  let support (s : QueryState input) := RotationConstant input (readTag input s 0) ∧ LoopConstant input s
  let result (a : SourceState input) : K := ∏ d ∈ planarPottsEdgeRepresentatives input.val,
    (signedEdgeEntry ![a d, a (input.val.pairing d)] : K)
  calc
    _ = ∑ s : QueryState input, if support s then f s else 0 :=
      Finset.sum_congr rfl (fun s _ => queryWeight mode right j signature input s)
    _ = ∑ s : {s : QueryState input // support s}, f s.val := by
      rw [← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
    _ = ∑ a : {a : SourceState input // RotationConstant input a},
        ∑ b : SourceState input, f (expandedAssignment input a.val b) := by
      rw [← Equiv.sum_comp (assignmentEquiv input), Fintype.sum_prod_type]
      rfl
    _ = ∑ a : {a : SourceState input // RotationConstant input a}, result a.val := by
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [f, readTag_expanded]
      exact contractWires input a.val
    _ = _ := by
      change _ = ∑ a : SourceState input, (if RotationConstant input a then result a else 0)
      rw [← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]

private def OnThreeBlock (input : PlanarPottsInput) (a : SourceState input) : Prop :=
  ∀ d, 2 ≤ (a d).val

private def blockStateEquiv (input : PlanarPottsInput) :
    (Fin input.val.dartCount → Fin 3) ≃ {a : SourceState input // OnThreeBlock input a} where
  toFun a := ⟨fun d => (a d).natAdd 2, fun _ => Nat.le_add_right _ _⟩
  invFun a d := ⟨(a.val d).val - 2, by have upper := (a.val d).isLt; omega⟩
  left_inv a := by
    funext d
    apply Fin.ext
    change 2 + (a d).val - 2 = (a d).val
    omega
  right_inv a := by
    apply Subtype.ext
    funext d
    apply Fin.ext
    change 2 + ((a.val d).val - 2) = (a.val d).val
    have lower := a.property d
    omega

private theorem edgeProduct_zero_off_block (input : PlanarPottsInput) (a : SourceState input)
    (notBlock : ¬ OnThreeBlock input a) :
    (∏ d ∈ planarPottsEdgeRepresentatives input.val,
      (signedEdgeEntry ![a d, a (input.val.pairing d)] : K)) = 0 := by
  obtain ⟨d, bad⟩ : ∃ d, ¬ 2 ≤ (a d).val := not_forall.mp notBlock
  by_cases smaller : d < input.val.pairing d
  · refine Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ _, smaller⟩) ?_
    simp [signedEdgeEntry, bad]
  · let e := input.val.pairing d
    have reverse : e < input.val.pairing e :=
      (input.property.1.2.1 d).symm ▸ lt_of_le_of_ne (le_of_not_gt smaller) (input.property.1.2.2 d)
    refine Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ _, reverse⟩) ?_
    have pairing : input.val.pairing e = d := input.property.1.2.1 d
    simp [signedEdgeEntry, pairing, bad]

private theorem edgeProduct_on_block (input : PlanarPottsInput) (a : Fin input.val.dartCount → Fin 3) :
    (∏ d ∈ planarPottsEdgeRepresentatives input.val,
      (signedEdgeEntry ![(blockStateEquiv input a).val d,
        (blockStateEquiv input a).val (input.val.pairing d)] : K)) =
    (-3 : K) ^ input.val.edgeCount * ∏ d ∈ planarPottsEdgeRepresentatives input.val,
      if a (input.val.pairing d) = a d then 1 + (-3 : K) else 1 := by
  have pair (d : Fin input.val.dartCount) :
      (signedEdgeEntry ![(a d).natAdd 2, (a (input.val.pairing d)).natAdd 2] : K) =
        (-3 : K) * (if a (input.val.pairing d) = a d then 1 + (-3 : K) else 1) := by
    have left : 2 ≤ ((a d).natAdd 2).val := Nat.le_add_right _ _
    have right : 2 ≤ ((a (input.val.pairing d)).natAdd 2).val := Nat.le_add_right _ _
    have eq : (a d).natAdd 2 = (a (input.val.pairing d)).natAdd 2 ↔ a (input.val.pairing d) = a d :=
      (Fin.natAdd_injective _ _).eq_iff.trans eq_comm
    change ((if 2 ≤ ((a d).natAdd 2).val ∧ 2 ≤ ((a (input.val.pairing d)).natAdd 2).val then
      if (a d).natAdd 2 = (a (input.val.pairing d)).natAdd 2 then 6 else -3 else 0 : ℤ) : K) = _
    by_cases h : a (input.val.pairing d) = a d <;> norm_num [left, right, eq, h]
  change (∏ d ∈ planarPottsEdgeRepresentatives input.val,
    (signedEdgeEntry ![(a d).natAdd 2, (a (input.val.pairing d)).natAdd 2] : K)) = _
  simp_rw [pair]
  rw [Finset.prod_mul_distrib, Finset.prod_const,
    planarPottsEdgeRepresentatives_card_eq_edgeCount _ input.property.1]

/-- The query adds a factor `(-3)` per edge to the three-state Potts value
at edge weight `-3`. -/
theorem cubicQueryCode_value (mode : p.equalities = true) (right : p.right = [])
    (j : Fin p.left.length) (signature : p.left.get j = cubicTensor K) (input : PlanarPottsInput) :
    holant p (cubicQueryCode j.val input) =
      (-3 : K) ^ input.val.edgeCount * planarPottsQPointValue K 3 (-3) input := by
  classical
  let value (a : SourceState input) : K := if RotationConstant input a then
      ∏ d ∈ planarPottsEdgeRepresentatives input.val,
        (signedEdgeEntry ![a d, a (input.val.pairing d)] : K)
    else 0
  calc
    _ = ∑ a : SourceState input, if OnThreeBlock input a then value a else 0 := by
      rw [cubicQueryCode_spinSum mode right j signature input]
      refine Finset.sum_congr rfl fun a _ => ?_
      change value a = _
      by_cases h : OnThreeBlock input a
      · exact (ite_eq_left h).symm
      · simp only [ite_eq_right h, value]
        split_ifs with hrot
        · exact edgeProduct_zero_off_block input a h
        · rfl
    _ = ∑ a : {a : SourceState input // OnThreeBlock input a}, value a.val := by
      rw [← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
    _ = ∑ a : Fin input.val.dartCount → Fin 3, value (blockStateEquiv input a).val := by
      exact (Equiv.sum_comp (blockStateEquiv input) (fun a => value a.val)).symm
    _ = _ := by
      unfold planarPottsQPointValue planarPottsQPolynomial
      rw [Polynomial.eval₂_finsetSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have fixed : RotationConstant input (blockStateEquiv input a).val ↔
          ∀ d, a (input.val.rotation d) = a d := by
        simp only [RotationConstant, blockStateEquiv, Equiv.coe_fn_mk, (Fin.natAdd_injective _ _).eq_iff]
      simp only [value, fixed, apply_ite, Polynomial.eval₂_zero]
      by_cases h : ∀ d, a (input.val.rotation d) = a d
      · simp only [ite_eq_left h, edgeProduct_on_block, Polynomial.eval₂_finsetProd]
        congr 1
        refine Finset.prod_congr rfl fun d _ => ?_
        simp only [planarPottsQEdgePolynomial, apply_ite, Polynomial.eval₂_add, Polynomial.eval₂_one,
          Polynomial.eval₂_X]
        split_ifs <;> rfl
      · simp [h]

end Undec.IntegerFiveValues
