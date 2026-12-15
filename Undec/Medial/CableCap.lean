module

public import Undec.Medial.CableQuery
public import Undec.Medial.LoopChains
public import Undec.Network.AlgebraicPalettePresentation
public import Undec.Network.LiteralPairHardness

/-! Nonzero closure, exact hardness, and infinite type for a cabled payload cap. -/

@[expose] public section

namespace Undec.Medial.RestrictedCables

private theorem junction_map {K L : Type} [Semiring K] [Semiring L] (f : K →+* L) :
    (junction K).map f = junction L := by
  change (⟨4, fun a => f ((junction K).table a)⟩ : Signature L 2) = ⟨4, (junction L).table⟩
  congr 1
  funext a
  unfold junction physicalTensor equality
  dsimp only
  split_ifs <;> simp

private theorem payload_table_map {K L : Type} [Semiring K] [Semiring L] (f : K →+* L)
    (a : Fin 8 → Fin 2) : f ((payload K).table a) = (payload L).table a := by
  rw [payload_natural (K := K), payload_natural (K := L), map_natCast]

private theorem sharpPHard_of_cable_cap {S : Palette Qbar 2} (finite : S.equalities = false)
    (wire : junction Qbar ∈ S.right) {c : Code} {factor : Qbar} (nonzero : factor ≠ 0)
    (cap : c.Realizes S (fun a => factor * (payload Qbar).table a)) : S.SharpPHard := by
  obtain ⟨P, denotation⟩ := S.presented
  have finiteP : P.palette.equalities = false := (congrArg Palette.equalities denotation).trans finite
  have wireMem : junction Qbar ∈ P.denotation.right := denotation.symm ▸ wire
  change junction Qbar ∈ P.palette.right.map (Signature.map P.intoQbar) at wireMem
  obtain ⟨W, hW, wireEq⟩ := List.mem_map.mp wireMem
  obtain ⟨j, getW⟩ := List.mem_iff_get.mp hW
  have localWire : W = junction P.K :=
    Signature.map_injective P.intoQbar.injective (wireEq.trans (junction_map P.intoQbar).symm)
  have validDenotation : c.WellFormed P.denotation := denotation.symm ▸ cap.wellFormed
  have valid : c.WellFormed P.palette := (Code.wellFormed_map_iff P.intoQbar P.palette c).mp validDenotation
  let : CharZero P.K := Algebra.charZero_of_charZero ℚ P.K
  have entry : ∃ a, (payload P.K).table a ≠ 0 := by
    refine ⟨encode (n := 4) false (fun _ => 0), ?_⟩
    change (physicalTensor false (logicalPayload P.K)).table (encode false (fun _ => 0)) ≠ 0
    rw [physicalTensor_encode]
    change (1 : P.K) * 1 + 1 * 1 ≠ 0
    norm_num
  have width : c.legs.length = 8 := cap.width
  have value (a : Fin c.legs.length → Fin 2) : gadgetValue P.denotation c a =
      factor * P.intoQbar ((payload P.K).table (a ∘ (finCongr width).symm)) := by
    refine (congrArg (fun p => gadgetValue p c a) denotation).trans ((cap.value a).trans ?_)
    exact congrArg (factor * ·) (payload_table_map P.intoQbar (a ∘ (finCongr width).symm)).symm
  obtain ⟨scale, hScale, localValue⟩ := c.gadgetScalar_descends P.intoQbar P.palette width
    (payload P.K).table entry factor nonzero value
  let G := c.leftSingletonSubstitution P (payload P.K) finiteP valid cap.plane cap.width
    (fun i => cap.structural _ (List.get_mem _ i)) scale hScale localValue
  have hard := P.truthTableHard_of_literalPair finiteP (payload P.K) (junction P.K) j
    (getW.trans localWire) (fixed_isSharpPHard P.toHolant) G
  exact denotation ▸ P.sharpPHard_of_truthTableHard hard

/-- Lemma 8.4. The original gadget sits in a nonzero closed network obtained
by adding two junctions. The palette is hard and has infinite type. -/
theorem cable_cap_results {S : Palette Qbar 2} (finite : S.equalities = false)
    (j : Fin S.right.length) (wire : S.right.get j = junction Qbar) {c : Code} {factor : Qbar}
    (nonzero : factor ≠ 0) (cap : c.Realizes S (fun a => factor * (payload Qbar).table a)) :
    let t := (c.closeBoundaryTail 4 j.val).closeBoundaryTail 0 j.val
    t.IsNetwork S ∧ t.left = c.left ∧ t.right.drop 2 = c.right ∧ holant S t ≠ 0 ∧
      S.SharpPHard ∧ ¬S.FiniteType := by
  obtain ⟨valid, value⟩ := cap.closeCableLoop factor j wire
  have nz : (6 : Qbar) ≠ 0 := by norm_num
  exact ⟨valid, rfl, rfl, value.trans_ne (mul_ne_zero nonzero nz),
    sharpPHard_of_cable_cap finite (wire ▸ List.get_mem S.right j) nonzero cap,
    infinite_type_of_scaled_cable_loop j wire nonzero cap⟩

end Undec.Medial.RestrictedCables
