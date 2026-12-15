module

public import Undec.Medial.InverseWireHardness
public import Undec.Medial.WireStacks
public import Undec.Medial.WireTrace
public import Undec.Network.AlgebraicPalettePresentation

/-! The full inverse-wire cap corollary over the algebraic numbers. -/

@[expose] public section

namespace Undec.Medial

open scoped BigOperators Matrix

private theorem matrixWire_preimage {K L : Type} [Field K] [Field L] (f : K →+* L) {q : ℕ}
    (W : Signature K q) (B : Matrix (Fin q) (Fin q) L) (eq : W.map f = matrixWire B) :
    ∃ A : Matrix (Fin q) (Fin q) K, W = matrixWire A ∧ A.map f = B := by
  obtain ⟨arity, table⟩ := W
  have width : arity = 2 := congrArg Signature.arity eq
  subst arity
  let A : Matrix (Fin q) (Fin q) K := fun x y => table ![x,y]
  refine ⟨A, ?_, ?_⟩
  · apply congrArg (Signature.mk 2)
    funext a
    change table a = table ![a 0,a 1]
    congr 1
    funext i
    fin_cases i <;> rfl
  · change (⟨2, fun a => f (table a)⟩ : Signature L q) = ⟨2, fun a => B (a 0) (a 1)⟩ at eq
    have entries := eq_of_heq (Signature.mk.inj eq).2
    apply Matrix.ext
    intro x y
    exact congrFun entries ![x,y]

private theorem matrixWire_preimage_data {K L : Type} [Field K] [Field L] (f : K →+* L) {q : ℕ}
    {A : Matrix (Fin q) (Fin q) K} {B : Matrix (Fin q) (Fin q) L} (eq : A.map f = B)
    (symmetric : B.transpose = B) (invertible : IsUnit B.det) :
    A.transpose = A ∧ IsUnit A.det ∧ (A⁻¹ : Matrix (Fin q) (Fin q) K).map f = B⁻¹ := by
  have atEntry (i j : Fin q) : f (A i j) = B i j := congrArg (fun M => M i j) eq
  have hsymm : A.transpose = A := by
    apply Matrix.ext
    intro i j
    apply f.injective
    exact (atEntry j i).trans ((congrArg (fun M => M i j) symmetric).trans (atEntry i j).symm)
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr (fun zero => by
    have mapped : Matrix.det (A.map f) = f A.det := (f.map_det A).symm
    rw [eq, zero, map_zero] at mapped
    exact invertible.ne_zero mapped)
  let C : Matrix (Fin q) (Fin q) L := (A⁻¹ : Matrix (Fin q) (Fin q) K).map f
  have product : C * B = 1 := by
    have eqProd := congrArg (fun M : Matrix (Fin q) (Fin q) K => M.map f) (Matrix.nonsing_inv_mul A hunit)
    rw [Matrix.map_mul, Matrix.map_one f (map_zero f) (map_one f), eq] at eqProd
    exact eqProd
  refine ⟨hsymm, hunit, ?_⟩
  calc
    C = C * 1 := (mul_one C).symm
    _ = C * (B * B⁻¹) := congrArg (C * ·) (Matrix.mul_nonsing_inv B invertible).symm
    _ = B⁻¹ := by rw [← mul_assoc, product, one_mul]

private theorem inverseLoopTensor_table_map {K L : Type} [Field K] [Field L] (f : K →+* L) {q : ℕ}
    (A : Matrix (Fin q) (Fin q) K) (B : Matrix (Fin q) (Fin q) L)
    (eq : (A⁻¹ : Matrix (Fin q) (Fin q) K).map f = B⁻¹) (a : Fin 4 → Fin q) :
    f ((inverseLoopTensor A).table a) = (inverseLoopTensor B).table a := by
  have entry (i j : Fin q) : f ((A⁻¹ : Matrix (Fin q) (Fin q) K) i j) =
      (B⁻¹ : Matrix (Fin q) (Fin q) L) i j := congrArg (fun M => M i j) eq
  simp only [inverseLoopTensor, loopTensor, map_add, map_mul, entry]

private theorem inverseLoopTensor_has_nonzero_entry {K : Type} [Field K] [CharZero K] {q : ℕ}
    (positive : 0 < q) (B : Matrix (Fin q) (Fin q) K) (symmetric : B.transpose = B)
    (invertible : IsUnit B.det) : ∃ a : Fin 4 → Fin q, (inverseLoopTensor B).table a ≠ 0 := by
  by_contra! zero
  let a : Fin 2 → Fin q := fun _ => ⟨0, positive⟩
  have value := loopTensor_contract_inverse B symmetric invertible a a
  simp only [zero, zero_mul, Finset.sum_const_zero] at value
  change (0 : K) = ((1 : K) * 1 + 1 * 1) at value
  norm_num at value

/-- The width-one medial code, with label zero on its sites and turns. -/
noncomputable def inverseWireMedialCode (input : Core.Holant.Problem.PlanarPottsInput) : Code :=
  Code.ofHolant ⟨(input.val.dartCount * 2) * 1,
    Core.Holant.Problem.PottsMedial.rowsFromEquiv 0 (WidthOne.siteSlots input),
    Core.Holant.Problem.PottsMedial.rowsFromEquiv 0 (WidthOne.turnSlots input)⟩

/-- Lemma 4.4 on the algebraic numbers, for the actual medial code. -/
theorem inverseWireMedialCode_results {q : ℕ} (B : Matrix (Fin q) (Fin q) Qbar)
    (symmetric : B.transpose = B) (invertible : IsUnit B.det) (positive : 0 < q)
    (input : Core.Holant.Problem.PlanarPottsInput) :
    let S : Palette Qbar q := ⟨[inverseLoopTensor B], [matrixWire B], false⟩
    let c := inverseWireMedialCode input
    c.IsNetwork S ∧ holant S c = (q : Qbar) * tutteValue Qbar input (q + 1) (q + 1) := by
  let S : Palette Qbar q := ⟨[inverseLoopTensor B], [matrixWire B], false⟩
  let c := inverseWireMedialCode input
  obtain ⟨P, denotation⟩ := S.presented
  have wireMem : matrixWire B ∈ P.denotation.right := denotation.symm ▸ List.mem_singleton_self _
  change matrixWire B ∈ P.palette.right.map (Signature.map P.intoQbar) at wireMem
  obtain ⟨W, _, wireEq⟩ := List.mem_map.mp wireMem
  obtain ⟨A, localWire, maps⟩ := matrixWire_preimage P.intoQbar W B wireEq
  obtain ⟨symm, unit, inverse⟩ := matrixWire_preimage_data P.intoQbar maps symmetric invertible
  let localPalette : Palette P.K q := ⟨[inverseLoopTensor A], [matrixWire A], false⟩
  have site : (inverseLoopTensor A).map P.intoQbar = inverseLoopTensor B :=
    congrArg (Signature.mk 4) (funext (inverseLoopTensor_table_map P.intoQbar A B inverse))
  have wire : (matrixWire A).map P.intoQbar = matrixWire B :=
    (congrArg (Signature.map P.intoQbar) localWire.symm).trans wireEq
  have coefficients : localPalette.map P.intoQbar = S := by
    simp [localPalette, S, Palette.map, site, wire]
  let query := inverseWireQuery P.toHolant A input
  have code : c.toHolant = query.val := Code.toHolant_ofHolant query.val
  have well : c.WellFormed localPalette := by
    apply (c.wellFormed_toHolant_iff rfl rfl).mp
    exact code.symm ▸ query.property.1
  have plane : c.IsPlane := (c.isPlane_toHolant_iff rfl).mp (code.symm ▸ query.property.2)
  change c.IsNetwork S ∧ holant S c = _
  refine ⟨coefficients ▸ (Code.isNetwork_map_iff P.intoQbar localPalette c).mpr ⟨rfl, well, plane⟩, ?_⟩
  rw [← coefficients, holant_map, ← holant_toHolant (p := localPalette) rfl, code]
  refine (congrArg (fun x : P.K => P.intoQbar x)
    (inverseWireQuery_eq_tutteDiagonal P.toHolant A symm unit positive input)).trans ?_
  change P.intoQbar ((q : P.K) * tutteValue P.K input (q + 1) (q + 1)) = _
  simp [tutteValue_subset, map_sum]

/-- A cap over the algebraic numbers gives a costed reduction in any exact presentation. -/
theorem inverseWire_truthTableHard_of_cap {q : ℕ} {S : Palette Qbar q} (P : Presentation q)
    (denotation : P.denotation = S) (finite : S.equalities = false)
    (domain : 2 ≤ q) (B : Matrix (Fin q) (Fin q) Qbar)
    (symmetric : B.transpose = B) (invertible : IsUnit B.det) (wire : matrixWire B ∈ S.right)
    {c : Code} {factor : Qbar} (nonzero : factor ≠ 0)
    (cap : c.Realizes S (fun a => factor * (inverseLoopTensor B).table a)) : TruthTableHard P := by
  have finiteP : P.palette.equalities = false := (congrArg Palette.equalities denotation).trans finite
  have wireMem : matrixWire B ∈ P.denotation.right := denotation.symm ▸ wire
  change matrixWire B ∈ P.palette.right.map (Signature.map P.intoQbar) at wireMem
  obtain ⟨W, hW, wireEq⟩ := List.mem_map.mp wireMem
  obtain ⟨j, getW⟩ := List.mem_iff_get.mp hW
  obtain ⟨A, localWire, maps⟩ := matrixWire_preimage P.intoQbar W B wireEq
  obtain ⟨symm, unit, inverse⟩ := matrixWire_preimage_data P.intoQbar maps symmetric invertible
  have validDenotation : c.WellFormed P.denotation := denotation.symm ▸ cap.wellFormed
  have valid : c.WellFormed P.palette := (Code.wellFormed_map_iff P.intoQbar P.palette c).mp validDenotation
  let : CharZero P.K := Algebra.charZero_of_charZero ℚ P.K
  let T : (Fin 4 → Fin q) → P.K := (inverseLoopTensor A).table
  have tnonzero := inverseLoopTensor_has_nonzero_entry (show 0 < q by omega) A symm unit
  have upstairs (a : Fin c.legs.length → Fin q) : gadgetValue (P.palette.map P.intoQbar) c a =
      factor * P.intoQbar (T (a ∘ (finCongr cap.width).symm)) := by
    refine (congrArg (fun p => gadgetValue p c a) denotation).trans ((cap.value a).trans ?_)
    exact congrArg (factor * ·) (inverseLoopTensor_table_map P.intoQbar A B inverse _).symm
  obtain ⟨scale, hScale, value⟩ :=
    c.gadgetScalar_descends P.intoQbar P.palette cap.width T tnonzero factor nonzero upstairs
  have descends : c.Realizes P.palette (fun a => scale * (inverseLoopTensor A).table a) :=
    ⟨cap.width, valid, cap.plane, cap.structural, value⟩
  exact inverseWire_hard_of_cap P finiteP A symm unit domain j (getW.trans localWire) hScale descends

/-- A cap over the algebraic numbers gives hard evaluation in every presentation. -/
theorem inverseWire_sharpPHard_of_cap {q : ℕ} {S : Palette Qbar q} (finite : S.equalities = false)
    (domain : 2 ≤ q) (B : Matrix (Fin q) (Fin q) Qbar)
    (symmetric : B.transpose = B) (invertible : IsUnit B.det) (wire : matrixWire B ∈ S.right)
    {c : Code} {factor : Qbar} (nonzero : factor ≠ 0)
    (cap : c.Realizes S (fun a => factor * (inverseLoopTensor B).table a)) : S.SharpPHard := by
  exact ⟨S.presented, fun P denotation => (inverseWire_truthTableHard_of_cap P denotation finite domain
    B symmetric invertible wire nonzero cap).isTuringHard⟩

/-- Corollary 4.6. Closing the cap adds only two copies of the listed wire.
The original constraint rows remain available in the resulting nonzero
closed network, and the palette is hard and has infinite type. -/
theorem inverseWire_cap_results {q : ℕ} (domain : 2 ≤ q) {S : Palette Qbar q} (finite : S.equalities = false)
    (B : Matrix (Fin q) (Fin q) Qbar) (symmetric : B.transpose = B) (invertible : IsUnit B.det)
    (j : Fin S.right.length) (wire : S.right.get j = matrixWire B)
    {c : Code} {factor : Qbar} (nonzero : factor ≠ 0)
    (cap : c.Realizes S (fun a => factor * (inverseLoopTensor B).table a)) :
    let t := (c.closeBoundaryTail 2 j.val).closeBoundaryTail 0 j.val
    t.IsNetwork S ∧ t.left = c.left ∧ holant S t ≠ 0 ∧ S.SharpPHard ∧ ¬S.FiniteType := by
  obtain ⟨valid, value⟩ := closeInverseLoop B symmetric invertible j wire factor cap
  have qnz : (q : Qbar) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have qnext : (q : Qbar) + 1 ≠ 0 := by
    rw [← Nat.cast_one, ← Nat.cast_add]
    exact Nat.cast_ne_zero.mpr (by omega)
  refine ⟨valid, rfl, value.trans_ne (mul_ne_zero nonzero (mul_ne_zero qnz qnext)), ?_, ?_⟩
  · exact inverseWire_sharpPHard_of_cap finite domain B symmetric invertible
      (wire ▸ List.get_mem S.right j) nonzero cap
  · exact inverseWire_not_finiteType domain B symmetric invertible j wire nonzero cap

end Undec.Medial
