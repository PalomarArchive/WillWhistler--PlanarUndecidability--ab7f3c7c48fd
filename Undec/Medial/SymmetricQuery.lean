module

public import Undec.Medial.WidthOne
public import Undec.Medial.WireContraction
public import Undec.Medial.Tutte

/-! The physical width-one medial code has the same value for every
symmetric invertible wire and the loop tensor of its inverse. -/

@[expose] public section

namespace Undec.Medial

open Core.Holant Core.Holant.Problem Core.Holant.Problem.PottsMedial
open WidthOne
open scoped BigOperators Matrix

variable {q : ℕ}

private abbrev Site (input : PlanarPottsInput) := Fin input.val.edgeCount
private abbrev Turn (input : PlanarPottsInput) := Fin (input.val.dartCount * 1)
private abbrev Edge (input : PlanarPottsInput) := Fin ((input.val.dartCount * 2) * 1)

private def sitePort (i b : Fin 2) : Fin 4 := finProdFinEquiv (m := 2) (n := 2) (i, b)

private noncomputable def siteTurnSlots (input : PlanarPottsInput) :
    (Site input × Fin 2) × Fin 2 ≃ Turn input × Fin 2 :=
  ((Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv)).trans
    ((siteSlots input).trans (turnSlots input).symm)

private theorem siteTurnSlots_edge (input : PlanarPottsInput) (r : Site input) (i b : Fin 2) :
    turnSlots input (siteTurnSlots input ((r, i), b)) = siteSlots input (r, sitePort i b) := by
  change turnSlots input ((turnSlots input).symm (siteSlots input (r, sitePort i b))) = _
  exact (turnSlots input).apply_symm_apply _

private theorem siteTurnSlots_side (input : PlanarPottsInput) (r : Site input) (i b : Fin 2) :
    (siteTurnSlots input ((r, i), b)).2 = b := by
  have eq := congrArg (fun e : Edge input => e.val % 2) (siteTurnSlots_edge input r i b)
  rw [turnSlots_even, siteSlots_even, Nat.mod_eq_of_lt (siteTurnSlots input ((r,i), b)).2.isLt] at eq
  apply Fin.ext
  refine eq.trans ?_
  change (b.val + 2 * i.val) % 2 = b.val
  have h := b.isLt
  omega

private noncomputable def siteTurn (input : PlanarPottsInput) (b : Fin 2) :
    Site input × Fin 2 ≃ Turn input where
  toFun s := (siteTurnSlots input (s, b)).1
  invFun t := ((siteTurnSlots input).symm (t, b)).1
  left_inv s := by
    have h : ((siteTurnSlots input (s, b)).1, b) = siteTurnSlots input (s, b) :=
      Prod.ext rfl (siteTurnSlots_side input s.1 s.2 b).symm
    change ((siteTurnSlots input).symm (((siteTurnSlots input (s,b)).1), b)).1 = s
    rw [h, Equiv.symm_apply_apply]
  right_inv t := by
    let s := (siteTurnSlots input).symm (t, b)
    have h := siteTurnSlots_side input s.1.1 s.1.2 s.2
    change (siteTurnSlots input s).2 = s.2 at h
    have eq : siteTurnSlots input s = (t, b) := (siteTurnSlots input).apply_symm_apply _
    rw [eq] at h
    have point : (s.1, b) = s := Prod.ext rfl h
    change (siteTurnSlots input (s.1, b)).1 = t
    rw [point, eq]

private theorem siteTurn_edge (input : PlanarPottsInput) (r : Site input) (i b : Fin 2) :
    turnSlots input (siteTurn input b (r, i), b) = siteSlots input (r, sitePort i b) := by
  have point : (siteTurn input b (r,i), b) = siteTurnSlots input ((r,i), b) :=
    Prod.ext rfl (siteTurnSlots_side input r i b).symm
  exact (congrArg (turnSlots input) point).trans (siteTurnSlots_edge input r i b)

private noncomputable def separatedTurnStates (input : PlanarPottsInput) :
    (Turn input → Fin q) × (Turn input → Fin q) ≃ (Edge input → Fin q) where
  toFun v e :=
    let slot := (turnSlots input).symm e
    ![v.1 slot.1, v.2 slot.1] slot.2
  invFun s := (fun t => s (turnSlots input (t,0)), fun t => s (turnSlots input (t,1)))
  left_inv := by
    intro a
    apply Prod.ext <;> funext t
    · change ![a.1 ((turnSlots input).symm (turnSlots input (t, 0))).1,
        a.2 ((turnSlots input).symm (turnSlots input (t, 0))).1]
        ((turnSlots input).symm (turnSlots input (t, 0))).2 = a.1 t
      rw [Equiv.symm_apply_apply]
      rfl
    · change ![a.1 ((turnSlots input).symm (turnSlots input (t, 1))).1,
        a.2 ((turnSlots input).symm (turnSlots input (t, 1))).1]
        ((turnSlots input).symm (turnSlots input (t, 1))).2 = a.2 t
      rw [Equiv.symm_apply_apply]
      rfl
  right_inv := by
    intro s
    funext e
    obtain ⟨⟨t,b⟩, rfl⟩ := (turnSlots input).surjective e
    change ![s (turnSlots input (((turnSlots input).symm (turnSlots input (t,b))).1, 0)),
      s (turnSlots input (((turnSlots input).symm (turnSlots input (t,b))).1, 1))]
      ((turnSlots input).symm (turnSlots input (t,b))).2 = _
    rw [Equiv.symm_apply_apply]
    fin_cases b <;> rfl

private noncomputable def separatedStates (input : PlanarPottsInput) :
    (Turn input → Fin q) × (Site input → Fin 2 → Fin q) ≃ (Edge input → Fin q) :=
  (Equiv.prodCongr (Equiv.refl _)
    ((Equiv.curry (Site input) (Fin 2) (Fin q)).symm.trans (Equiv.arrowCongr (siteTurn input 1)
      (Equiv.refl _)))).trans (separatedTurnStates input)

private theorem separatedStates_even (input : PlanarPottsInput) (a : Turn input → Fin q)
    (b : Site input → Fin 2 → Fin q) (t : Turn input) :
    separatedStates input (a,b) (turnSlots input (t,0)) = a t := by
  change ![a ((turnSlots input).symm (turnSlots input (t,0))).1, _]
    ((turnSlots input).symm (turnSlots input (t,0))).2 = _
  rw [Equiv.symm_apply_apply]
  rfl

private theorem separatedStates_odd (input : PlanarPottsInput) (a : Turn input → Fin q)
    (b : Site input → Fin 2 → Fin q) (r : Site input) (i : Fin 2) :
    separatedStates input (a,b) (turnSlots input (siteTurn input 1 (r,i), 1)) = b r i := by
  let t := siteTurn input 1 (r,i)
  change ![a ((turnSlots input).symm (turnSlots input (t,1))).1, _]
    ((turnSlots input).symm (turnSlots input (t,1))).2 = _
  rw [Equiv.symm_apply_apply]
  change b ((siteTurn input 1).symm t).1 ((siteTurn input 1).symm t).2 = _
  exact congrArg (fun s => b s.1 s.2) ((siteTurn input 1).symm_apply_apply (r,i))

private noncomputable def turnColours (input : PlanarPottsInput) (a : Turn input → Fin q)
    (r : Site input) (side : Fin 2) : Fin 2 → Fin q :=
  fun i => a (siteTurn input side (r, i))

private theorem separatedState_site (input : PlanarPottsInput) (a : Turn input → Fin q)
    (b : Site input → Fin 2 → Fin q) (r : Site input) :
    (fun s => separatedStates input (a,b) (siteSlots input (r, s))) =
      interleave (turnColours input a r 0) (b r) := by
  have even (i : Fin 2) : separatedStates input (a,b) (siteSlots input (r, sitePort i 0)) =
      turnColours input a r 0 i := by
    rw [← siteTurn_edge input r i 0]
    exact separatedStates_even input a b _
  have odd (i : Fin 2) : separatedStates input (a,b) (siteSlots input (r, sitePort i 1)) = b r i := by
    rw [← siteTurn_edge input r i 1]
    exact separatedStates_odd input a b r i
  funext s
  fin_cases s
  · exact even 0
  · exact odd 0
  · exact even 1
  · exact odd 1

private theorem separatedState_turn (input : PlanarPottsInput) (a : Turn input → Fin q)
    (b : Site input → Fin 2 → Fin q) (r : Site input) (i : Fin 2) :
    (fun s => separatedStates input (a,b) (turnSlots input (siteTurn input 1 (r,i), s))) =
      ![turnColours input a r 1 i, b r i] := by
  funext s
  fin_cases s
  · exact separatedStates_even input a b _
  · exact separatedStates_odd input a b r i

private theorem rowProducts {K : Type} [CommSemiring K] {k m n : ℕ}
    (ports : Fin m × Fin k ≃ Fin n) (table : (Fin k → Fin q) → K) (s : Fin n → Fin q) :
    ((rowsFromEquiv 0 ports).map (Statement.rowValue [⟨k, table⟩] s)).prod =
      ∏ r : Fin m, table (fun i => s (ports (r,i))) := by
  simp only [rowsFromEquiv, List.finRange, List.map_ofFn, Fin.prod_ofFn, Function.comp_apply]
  apply Finset.prod_congr rfl
  intro r _
  simpa only [List.finRange, List.map_ofFn] using singletonRowValue s table (fun i => ports (r,i))

private theorem holisticWidthOne (P : Statement.Presentation q) (site : (Fin 4 → Fin q) → P.K)
    (wire : (Fin 2 → Fin q) → P.K) (input : PlanarPottsInput) :
    Statement.holant (WidthOne.presentation P site wire).palette (WidthOne.query P site wire input).val =
      ∑ s : Edge input → Fin q,
        (∏ r : Site input, site (fun i => s (siteSlots input (r,i)))) *
          (∏ t : Turn input, wire (fun i => s (turnSlots input (t,i)))) := by
  refine Finset.sum_congr rfl fun s _ => ?_
  exact congrArg₂ (· * ·) (rowProducts (siteSlots input) site s) (rowProducts (turnSlots input) wire s)

private noncomputable def fixedEvenSum (P : Statement.Presentation q) (input : PlanarPottsInput) : P.K :=
  ∑ a : Turn input → Fin q, ∏ r : Site input,
    (loopTensor (K := P.K) (fun i j => if i = j then 1 else 0)).table
      (interleave (turnColours input a r 0) (turnColours input a r 1))

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
private theorem widthOne_sum_inverse (P : Statement.Presentation q)
    (B C : Matrix (Fin q) (Fin q) P.K) (hB : B.transpose = B) (hC : C.transpose = C)
    (inverse : C * B = 1) (input : PlanarPottsInput) :
    Statement.holant (WidthOne.presentation P (loopTensor fun i j => C i j).table (matrixWire B).table).palette
      (WidthOne.query P (loopTensor fun i j => C i j).table (matrixWire B).table input).val = fixedEvenSum P input := by
  classical
  let F : (Fin 4 → Fin q) → P.K := (loopTensor fun i j => C i j).table
  let W : (Fin 2 → Fin q) → P.K := (matrixWire B).table
  refine (holisticWidthOne P F W input).trans ?_
  rw [← Equiv.sum_comp (separatedStates input), Fintype.sum_prod_type]
  unfold fixedEvenSum
  apply Finset.sum_congr rfl
  intro a _
  let localWeight (r : Site input) (z : Fin 2 → Fin q) : P.K :=
    F (interleave (turnColours input a r 0) z) * ∏ i : Fin 2, W ![turnColours input a r 1 i, z i]
  calc
    _ = ∑ b : Site input → Fin 2 → Fin q, ∏ r : Site input, localWeight r (b r) := by
      apply Finset.sum_congr rfl
      intro b _
      let s := separatedStates input (a,b)
      let t (j : Turn input) := W (fun i => s (turnSlots input (j,i)))
      have left : (∏ r : Site input, F (fun i => s (siteSlots input (r,i)))) =
          ∏ r : Site input, F (interleave (turnColours input a r 0) (b r)) :=
        Finset.prod_congr rfl fun r _ => congrArg F (separatedState_site input a b r)
      have right : (∏ j : Turn input, t j) =
          ∏ r : Site input, ∏ i : Fin 2, W ![turnColours input a r 1 i, b r i] := by
        refine (Equiv.prod_comp (siteTurn input 1) t).symm.trans ?_
        rw [Fintype.prod_prod_type]
        refine Finset.prod_congr rfl fun r _ => Finset.prod_congr rfl fun i _ => ?_
        exact congrArg W (separatedState_turn input a b r i)
      change ((∏ r : Site input, F (fun i => s (siteSlots input (r,i)))) * ∏ j : Turn input, t j) = _
      rw [left, right, ← Finset.prod_mul_distrib]
    _ = ∏ r : Site input, ∑ z : Fin 2 → Fin q, localWeight r z := (Fintype.prod_sum localWeight).symm
    _ = _ := Finset.prod_congr rfl fun r _ =>
      loopTensor_contract_odd B C hB hC inverse (turnColours input a r 0) (turnColours input a r 1)

private theorem widthOne_equality_sum (P : Statement.Presentation q) (input : PlanarPottsInput) :
    Statement.holant (ordinary P).palette (equalityQuery P input).val = fixedEvenSum P input := by
  let I : Matrix (Fin q) (Fin q) P.K := 1
  have invariant : I.transpose = I := Matrix.transpose_one
  have value := widthOne_sum_inverse P I I invariant invariant (one_mul 1) input
  have site : (show (Fin 4 → Fin q) → P.K from (loopTensor fun i j => I i j).table) =
      weightedReversedSiteTensor (u := 1) (1 : P.K) 1 := by
    funext a
    have eq : (I : Fin q → Fin q → P.K) = fun i j => if i = j then 1 else 0 :=
      funext fun i => funext fun j => Matrix.one_apply
    exact (congrArg (fun W : Fin q → Fin q → P.K => (loopTensor W).table a) eq).trans
      (equalityLoopTensor_table a)
  have wire : (show (Fin 2 → Fin q) → P.K from (matrixWire I).table) =
      fun a => if a 0 = a 1 then (1 : P.K) else 0 :=
    funext fun a => Matrix.one_apply
  change Statement.holant (⟨[⟨4, (loopTensor fun i j => I i j).table⟩], [⟨2, (matrixWire I).table⟩]⟩ :
    Statement.Palette P.K q) (equalityQuery P input).val = _ at value
  let pal (f : (Fin 4 → Fin q) → P.K) (g : (Fin 2 → Fin q) → P.K) : Statement.Palette P.K q :=
    ⟨[⟨4,f⟩],[⟨2,g⟩]⟩
  have eq : pal (loopTensor fun i j => I i j).table (matrixWire I).table =
      weightedMedialPalette P.K q 1 1 1 := congrArg₂ pal site wire
  exact (congrArg (fun p : Statement.Palette P.K q => Statement.holant p (equalityQuery P input).val) eq).symm.trans value

/-- Width-one medial queries for a symmetric nonsingular wire use the
loop tensor formed from its matrix inverse. -/
noncomputable def inverseWirePresentation (P : Statement.Presentation q)
    (B : Matrix (Fin q) (Fin q) P.K) : Statement.Presentation q :=
  WidthOne.presentation P (inverseLoopTensor B).table (matrixWire B).table

/-- The paper's medial network with a copy of the inverse-wire loop
tensor at each site and a copy of the wire at each turn. -/
noncomputable def inverseWireQuery (P : Statement.Presentation q) (B : Matrix (Fin q) (Fin q) P.K)
    (input : PlanarPottsInput) : Statement.PlaneInput (inverseWirePresentation P B) :=
  WidthOne.query P (inverseLoopTensor B).table (matrixWire B).table input

/-- The value of the actual query is invariant under a symmetric
nonsingular choice of wire. -/
theorem inverseWireQuery_value_eq (P : Statement.Presentation q) (B : Matrix (Fin q) (Fin q) P.K)
    (symmetric : B.transpose = B) (invertible : IsUnit B.det) (input : PlanarPottsInput) :
    Statement.holant (inverseWirePresentation P B).palette (inverseWireQuery P B input).val =
      Statement.holant (ordinary P).palette (equalityQuery P input).val :=
  (widthOne_sum_inverse P B B⁻¹ symmetric (by rw [Matrix.transpose_nonsing_inv, symmetric])
    (Matrix.nonsing_inv_mul B invertible) input).trans (widthOne_equality_sum P input).symm

/-- Lemma 4.4 for a symmetric nonsingular wire over the supplied exact field. -/
theorem inverseWireQuery_eq_tutteDiagonal (P : Statement.Presentation q)
    (B : Matrix (Fin q) (Fin q) P.K) (symmetric : B.transpose = B) (invertible : IsUnit B.det)
    (positive : 0 < q) (input : PlanarPottsInput) :
    Statement.holant (inverseWirePresentation P B).palette (inverseWireQuery P B input).val =
      (q : P.K) * tutteValue P.K input (q + 1) (q + 1) := by
  exact (inverseWireQuery_value_eq P B symmetric invertible input).trans
    (loopQuery_eq_tutteDiagonal (weightedMedialTables P 1 1 1 Nat.zero_lt_one) positive input)

/-- The equality-wire reduction's actual machine also works for every
symmetric nonsingular wire over the exact presentation. -/
theorem inverseWire_isSharpPHard (P : Statement.Presentation q) (B : Matrix (Fin q) (Fin q) P.K)
    (symmetric : B.transpose = B) (invertible : IsUnit B.det) (domain : 2 ≤ q) :
    Statement.IsSharpPHard (inverseWirePresentation P B) :=
  WidthOne.isSharpPHard P (inverseLoopTensor B).table (matrixWire B).table
    (inverseWireQuery_value_eq P B symmetric invertible) domain

end Undec.Medial
