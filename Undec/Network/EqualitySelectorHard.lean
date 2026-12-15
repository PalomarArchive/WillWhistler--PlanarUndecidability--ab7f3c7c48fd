module

public import Undec.Network.EqualitySelectorClosure
public import Undec.Network.StandardSwitch
public import Undec.Network.FourierSelector
public import Undec.Network.BinaryEquality
public import Undec.Medial.LoopHardness
public import Undec.Core.Holant.Bridge.PaletteLabelTableHardness

/-! Hard transfer through the ordinary equality selector closures. -/

@[expose] public section

namespace Undec.Network.EqualitySelectorClosure

open Undec.Core.Holant
open scoped BigOperators

/-- The physical loop payload with its two ordinary equality smoothings. -/
def payload (K : Type) [Semiring K] (q : ℕ) : Signature K q :=
  Undec.Medial.loopTensor (fun i j => if i = j then 1 else 0)

private theorem indicatorPair {K : Type} [Semiring K] (p q : Prop) [Decidable p] [Decidable q] :
    (if p ∧ q then (1 : K) else 0) = (if p then 1 else 0) * (if q then 1 else 0) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

theorem table_payload {K : Type} [Semiring K] {q : ℕ} (x : Fin 4 → Fin q) :
    (payload K q).table x = (if x 0 = x 3 ∧ x 1 = x 2 then 1 else 0) +
      if x 0 = x 1 ∧ x 2 = x 3 then 1 else 0 := by
  change ((if x 0 = x 1 then 1 else 0) * (if x 2 = x 3 then 1 else 0) +
    (if x 0 = x 3 then 1 else 0) * (if x 1 = x 2 then 1 else 0) : K) = _
  rw [add_comm]
  exact congrArg₂ (· + ·) (indicatorPair _ _).symm (indicatorPair _ _).symm

/-- Completing the single selecting pair gives one copy of each loop smoothing. -/
theorem selectorThree_sum_states {K : Type} [Semiring K] (a : Fin 4 → Fin 3) :
    (∑ t : Fin 3, (StandardSwitch.selectorThree K).table (Fin.append (m := 4) (n := 2) a (fun _ => t))) =
      (payload K 3).table a := by
  let sa (t : Fin 3) := Fin.append (m := 4) (n := 2) a (fun _ => t)
  have h0 (t : Fin 3) : sa t 0 = a 0 := Fin.append_left a _ 0
  have h1 (t : Fin 3) : sa t 1 = a 1 := Fin.append_left a _ 1
  have h2 (t : Fin 3) : sa t 2 = a 2 := Fin.append_left a _ 2
  have h3 (t : Fin 3) : sa t 3 = a 3 := Fin.append_left a _ 3
  have h4 (t : Fin 3) : sa t 4 = t := Fin.append_right a _ 0
  have h5 (t : Fin 3) : sa t 5 = t := Fin.append_right a _ 1
  change (∑ t : Fin 3, (StandardSwitch.selectorThree K).table (sa t)) = _
  rw [Fin.sum_univ_three, table_payload]
  simp only [StandardSwitch.selectorThree, BooleanTensors.tensor, StandardSwitch.selectingGate,
    decide_eq_true_eq, h0, h1, h2, h3, h4, h5]
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  simp [h01, h01.symm, h02.symm, h12.symm]

/-- The same contraction written in terms of functions assigning one state to each pair. -/
theorem selectorThree_sum {K : Type} [Semiring K] (a : Fin 4 → Fin 3) :
    (∑ b : Fin 1 → Fin 3, (StandardSwitch.selectorThree K).table (Fin.append (m := 4) (n := 2) a (repeated b))) =
      (payload K 3).table a := by
  exact (Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin 3)).symm
    (fun b => (StandardSwitch.selectorThree K).table (Fin.append a (repeated b)))).symm.trans
      (selectorThree_sum_states a)

/-- The five-value selector over any coefficient field. Its entries are still the same bits. -/
def selectorFive (K : Type) [Semiring K] : Signature K 5 :=
  ⟨8, fun a => (Fourier.selectorEntry (m := 2) (n := 3) a : K)⟩

@[simp] theorem selectorFive_map {K L : Type} [Semiring K] [Semiring L] (f : K →+* L) :
    (selectorFive K).map f = selectorFive L := by
  apply congrArg (Signature.mk 8)
  funext a
  exact map_natCast f _

def twoStates (q : ℕ) : Fin q × Fin q ≃ (Fin 2 → Fin q) := (finTwoArrowEquiv (Fin q)).symm

private theorem sum_twoStates {K : Type} [AddCommMonoid K] {q : ℕ} (f : (Fin 4 → Fin q) → K) :
    (∑ a : Fin 2 → Fin q, f (repeated a)) = ∑ x : Fin q, ∑ y : Fin q, f ![x, x, y, y] := by
  have hrepeated (x y : Fin q) : repeated (twoStates q (x, y)) = ![x, x, y, y] := by
    funext i
    fin_cases i <;> rfl
  calc
    _ = ∑ a : Fin q × Fin q, f (repeated (twoStates q a)) := (Equiv.sum_comp (twoStates q) _).symm
    _ = _ := by rw [Fintype.sum_prod_type]; simp only [hrepeated]

/-- Completing both selecting pairs multiplies both smoothings by the product of the block sizes. -/
theorem selectorFive_sum (P : Presentation 5) (a : Fin 4 → Fin 5) :
    (∑ b : Fin 2 → Fin 5, (selectorFive P.K).table (Fin.append (m := 4) (n := 4) a (repeated b))) =
      (6 : P.K) * (payload P.K 5).table a := by
  let entry (b : Fin 4 → Fin 5) : P.K := (selectorFive P.K).table (Fin.append a b)
  calc
    _ = ∑ x : Fin 5, ∑ y : Fin 5, entry ![x, x, y, y] := sum_twoStates entry
    _ = _ := by
      apply P.intoQbar.injective
      let f := P.intoQbar
      have left (b : Fin 4 → Fin 5) : f (entry b) = (Fourier.selector 2 3).table (Fin.append a b) :=
        map_natCast f _
      have right : f ((payload P.K 5).table a) = (Fourier.loopPayload 5).table a := by
        rw [table_payload]
        let p := a 0 = a 3 ∧ a 1 = a 2
        let q := a 0 = a 1 ∧ a 2 = a 3
        change f ((if p then 1 else 0) + (if q then 1 else 0)) =
          (if p then 1 else 0) + (if q then 1 else 0)
        rw [map_add]
        by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]
      change f (∑ x : Fin 5, ∑ y : Fin 5, entry ![x, x, y, y]) = f (6 * (payload P.K 5).table a)
      rw [map_mul, map_ofNat, right, map_sum]
      simp_rw [map_sum, left]
      exact Fourier.selector_joined_pairs a

private theorem medialSite {q : ℕ} (P : Presentation q) :
    (Undec.Medial.weightedMedialPresentation P.toHolant 1 1 1).palette.left =
      [(payload P.K q).toHolant] := by
  apply congrArg List.singleton
  apply congrArg (Statement.Signature.mk 4)
  funext x
  exact (Undec.Medial.equalityLoopTensor_table x).symm

private theorem medialWire {q : ℕ} (P : Presentation q) :
    (Undec.Medial.weightedMedialPresentation P.toHolant 1 1 1).palette.right =
      [(equality P.K q 2).toHolant] := by
  apply congrArg List.singleton
  apply congrArg (Statement.Signature.mk 2)
  funext x
  exact (equality_table x).symm

private noncomputable def siteLabels {q : ℕ} (P : Presentation q)
    (j : Fin P.palette.right.length) (hj : P.palette.right.get j = equality P.K q 2) :
    Statement.PaletteLabelTable (Undec.Medial.weightedMedialPresentation P.toHolant 1 1 1).palette
      (P.appendLeft (payload P.K q)).toHolant.palette := by
  let source := Undec.Medial.weightedMedialPresentation P.toHolant 1 1 1
  let target := P.appendLeft (payload P.K q)
  let i : Fin target.palette.left.length := ⟨P.palette.left.length, by
    change P.palette.left.length < (P.palette.left ++ [payload P.K q]).length
    simp⟩
  let i' : Fin target.toHolant.palette.left.length := i.cast (List.length_map _).symm
  let j' : Fin target.toHolant.palette.right.length := j.cast (List.length_map _).symm
  have hleft : target.palette.left.get i = payload P.K q := appendedLeft_get _ _ _
  have hleft' : target.toHolant.palette.left.get i' = (payload P.K q).toHolant :=
    (List.getElem_map Signature.toHolant).trans (congrArg Signature.toHolant hleft)
  have hright' : target.toHolant.palette.right.get j' = (equality P.K q 2).toHolant :=
    (List.getElem_map Signature.toHolant).trans (congrArg Signature.toHolant hj)
  exact singletonPaletteLabels source.palette target.toHolant.palette (payload P.K q).toHolant
    (equality P.K q 2).toHolant (medialSite P) (medialWire P) i' j' hleft' hright'

/-- A fixed gadget for the equality loop transfers the diagonal loop reduction. -/
theorem payloadHard_of_cap {q : ℕ} (P : Presentation q) (hq : 2 ≤ q)
    (j : Fin P.palette.right.length) (hj : P.palette.right.get j = equality P.K q 2)
    (cap : Bridge.FixedPaletteSubstitution P.toHolant [(payload P.K q).toHolant] []) :
    Statement.IsSharpPHard P.toHolant := by
  let source := Undec.Medial.weightedMedialPresentation P.toHolant 1 1 1
  let target := P.appendLeft (payload P.K q)
  exact P.hard_of_appendLeft _ cap (Bridge.isSharpPHard_mapPaletteLabelTable source target.toHolant.palette
    (siteLabels P j hj) (Undec.Medial.fixedLoop_isSharpPHard P.toHolant hq))

/-- Transfer the exact loop-query reduction through a fixed selector completion and then a cap. -/
theorem hard_of_cap {q pairs : ℕ} (P : Presentation q) (hq : 2 ≤ q)
    (pairs_supported : pairs = 1 ∨ pairs = 2) (finite : P.palette.equalities = false)
    (j : Fin P.palette.right.length) (hj : P.palette.right.get j = equality P.K q 2)
    (table : (Fin (4 + pairs * 2) → Fin q) → P.K)
    (cap : Bridge.FixedPaletteSubstitution P.toHolant [(⟨_, table⟩ : Signature P.K q).toHolant] [])
    (factor : P.K) (hfactor : factor ≠ 0)
    (sum : ∀ a : Fin 4 → Fin q, (∑ b : Fin pairs → Fin q, table (Fin.append a (repeated b))) =
      factor * (payload P.K q).table a) : Statement.IsSharpPHard P.toHolant := by
  let S : Signature P.K q := ⟨_, table⟩
  let Q := P.appendLeft S
  let i : Fin Q.palette.left.length := ⟨P.palette.left.length, by
    change P.palette.left.length < (P.palette.left ++ [S]).length
    simp⟩
  let j' : Fin Q.palette.right.length := j
  have hi : Q.palette.left.get i = S := appendedLeft_get _ _ _
  let c := code pairs i.val j'.val
  have hw := wellFormed pairs_supported Q.palette i j' (congrArg Signature.arity hi) hj
  let complete := c.leftSingletonSubstitution Q (payload Q.K q) finite hw (isPlane pairs_supported hw)
    (width _ _ _) (side _ _ _) factor hfactor (by
      intro x
      change gadgetValue Q.palette c x = factor * (payload Q.K q).table x
      exact (value Q.palette i j' table hi hj x).trans (sum x))
  exact P.hard_of_appendLeft S cap (payloadHard_of_cap Q hq j' hj complete)

theorem three_hard_of_cap (P : Presentation 3) (finite : P.palette.equalities = false)
    (j : Fin P.palette.right.length) (hj : P.palette.right.get j = equality P.K 3 2)
    (cap : Bridge.FixedPaletteSubstitution P.toHolant [(StandardSwitch.selectorThree P.K).toHolant] []) :
    Statement.IsSharpPHard P.toHolant :=
  hard_of_cap P (by decide) (Or.inl rfl : 1 = 1 ∨ 1 = 2) finite j hj
    (StandardSwitch.selectorThree P.K).table cap 1 one_ne_zero
    (fun a => (selectorThree_sum a).trans (one_mul _).symm)

theorem five_hard_of_cap (P : Presentation 5) (finite : P.palette.equalities = false)
    (j : Fin P.palette.right.length) (hj : P.palette.right.get j = equality P.K 5 2)
    (cap : Bridge.FixedPaletteSubstitution P.toHolant [(selectorFive P.K).toHolant] []) :
    Statement.IsSharpPHard P.toHolant := by
  have h6 : (6 : P.K) ≠ 0 := by
    intro h
    have he : (6 : Qbar) = 0 := by
      simpa only [map_ofNat, map_zero] using congrArg P.intoQbar h
    exact (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero 5) : (6 : Qbar) ≠ 0) he
  exact hard_of_cap P (by decide) (Or.inr rfl : 2 = 1 ∨ 2 = 2) finite j hj
    (selectorFive P.K).table cap 6 h6 (selectorFive_sum P)

end Undec.Network.EqualitySelectorClosure
