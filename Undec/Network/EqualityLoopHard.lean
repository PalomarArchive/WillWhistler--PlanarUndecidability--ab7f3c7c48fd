module

public import Undec.Network.EqualitySelectorHard
public import Undec.Network.PresentationHardness
public import Undec.Medial.LoopChains

/-! The hard side of a marked equality-loop cap with implicit equalities. -/

@[expose] public section

namespace Undec.Network.EqualitySelectorClosure

open Undec.Core.Holant

variable {q : ℕ}

/-- A marked plane realization of a nonzero multiple of the loop with listed binary equality. -/
def HasMarkedBinaryLoop (left : List (Signature Qbar q)) : Prop :=
  ∃ c : Code, c.Contains 0 ∧ ∃ scalar : Qbar, scalar ≠ 0 ∧
    c.Realizes (binaryEqualityPalette left) (fun a => scalar * (payload Qbar q).table a)

/-- A positive-domain marked loop closes to a nonzero network containing the marked constraint. -/
theorem not_vanishes_of_binary_loop (positive : 0 < q) {left : List (Signature Qbar q)}
    (cap : HasMarkedBinaryLoop left) : ¬ (allEqualitiesPalette left).Vanishes 0 := by
  let p := binaryEqualityPalette left
  let j : Fin p.right.length := ⟨0, Nat.succ_pos _⟩
  obtain ⟨c, hc, scalar, hs, h⟩ := cap
  obtain ⟨valid, value⟩ := h.closeLoop scalar j rfl
  intro vanish
  have hz := vanish _ ⟨valid.1, Code.wellFormed_allEqualities_of_binary valid.2.1, valid.2.2⟩ hc
  have succ_nonzero : (q : Qbar) + 1 ≠ 0 := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero q) : (↑(q + 1) : Qbar) ≠ 0)
  have nonzero : scalar * ((q : Qbar) * ((q : Qbar) + 1)) ≠ 0 :=
    mul_ne_zero hs (mul_ne_zero (Nat.cast_ne_zero.mpr positive.ne') succ_nonzero)
  exact nonzero ((value.symm.trans (holant_binaryEquality_eq_all valid.2.1)).trans hz)

/-- Chains of the loop are pairwise nonproportional for at least two values. -/
theorem not_finiteType_of_binary_loop (two : 2 ≤ q) {left : List (Signature Qbar q)}
    (cap : HasMarkedBinaryLoop left) : ¬ (allEqualitiesPalette left).FiniteType := by
  let p := binaryEqualityPalette left
  obtain ⟨c, _, scalar, nz, h⟩ := cap
  have infinite : ¬ p.FiniteType :=
    Medial.infinite_type_of_equality_loop two ⟨0, Nat.succ_pos _⟩ rfl nz h
  intro finite
  apply infinite
  intro arity positive
  obtain ⟨T, hT, cover⟩ := finite arity positive
  refine ⟨T, hT, fun g width hg hp => ?_⟩
  obtain ⟨t, ht, γ, value⟩ := cover g width (Code.wellFormed_allEqualities_of_binary hg) hp
  exact ⟨t, ht, γ, fun x => (gadgetValue_binaryEquality_eq_all hg _).trans (value x)⟩

/-- The exact width-one medial reduction substitutes a fixed equality-loop gadget at every site. -/
theorem binaryEquality_truthTableHard_of_binary_loop (P : Presentation q) (two : 2 ≤ q)
    (cap : HasMarkedBinaryLoop P.denotation.left) : TruthTableHard P.binaryEquality := by
  let Q := P.binaryEquality
  let S := payload Q.K q
  obtain ⟨c, _, scalar, nz, h⟩ := cap
  have binaryDenotation : Q.denotation = binaryEqualityPalette P.denotation.left := by
    change (binaryEqualityPalette P.palette.left).map P.intoQbar = _
    simp [Palette.map, binaryEqualityPalette, Presentation.denotation]
  have validDenotation : c.WellFormed Q.denotation := binaryDenotation.symm ▸ h.wellFormed
  have legal : c.WellFormed Q.palette :=
    (Code.wellFormed_map_iff Q.intoQbar Q.palette c).mp validDenotation
  have entries (a : Fin 4 → Fin q) : Q.intoQbar (S.table a) = (payload Qbar q).table a := by
    change Q.intoQbar ((payload Q.K q).table a) = _
    rw [table_payload, table_payload, map_add]
    simp only [apply_ite Q.intoQbar, map_one, map_zero]
  have nonzero : ∃ x, S.table x ≠ 0 := by
    let colour : Fin q := ⟨0, by omega⟩
    refine ⟨fun _ => colour, fun zero => ?_⟩
    have hzero := (entries (fun _ => colour)).symm.trans ((congrArg Q.intoQbar zero).trans Q.intoQbar.map_zero)
    rw [table_payload] at hzero
    norm_num at hzero
  obtain ⟨factor, hf, capValue⟩ := c.gadgetScalar_descends Q.intoQbar Q.palette h.width S.table nonzero
    scalar nz (fun x => by
      let tuple : Fin 4 → Fin q := x ∘ (finCongr h.width).symm
      change gadgetValue Q.denotation c x = scalar * Q.intoQbar (S.table tuple)
      calc
        _ = gadgetValue (binaryEqualityPalette P.denotation.left) c x := by rw [binaryDenotation]
        _ = scalar * (payload Qbar q).table tuple := h.value x
        _ = _ := congrArg (scalar * ·) (entries tuple).symm)
  let j : Fin Q.palette.right.length := ⟨0, Nat.succ_pos _⟩
  let cert := c.leftSingletonSubstitution Q S rfl legal h.plane h.width
    (fun i => h.structural _ (List.get_mem _ i)) factor hf capValue
  intro problem
  obtain ⟨reduction⟩ := payloadHard_of_cap Q two j rfl cert problem.toHolant
  exact ⟨TruthTableReduction.ofHolant rfl reduction⟩

/-- The same costed reduction uses only binary queries in the all-equalities presentation. -/
theorem allEqualities_truthTableHard_of_binary_loop (P : Presentation q) (two : 2 ≤ q)
    (cap : HasMarkedBinaryLoop P.denotation.left) : TruthTableHard P.allEqualities := by
  intro problem
  obtain ⟨reduction⟩ := binaryEquality_truthTableHard_of_binary_loop P two cap problem
  exact ⟨reduction.toAllEqualities (P := P)⟩

end Undec.Network.EqualitySelectorClosure
