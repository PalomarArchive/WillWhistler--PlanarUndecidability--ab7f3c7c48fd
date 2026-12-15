module

public import Undec.Medial.WidthOne
public import Undec.Network.FirstFamilyWire

/-! Local duality on the odd medial ports converts the paired-wire
query to the ordinary equality query with exactly the same value. -/

@[expose] public section

namespace Undec.Medial.Paired

open Core.Holant Core.Holant.Problem Core.Holant.Problem.PottsMedial
open WidthOne

variable {q : ℕ}

/-- The literal payload and paired wire over the supplied exact field. -/
noncomputable def presentation (P : Statement.Presentation q) (dual : Fin q → Fin q) :
    Statement.Presentation q :=
  WidthOne.presentation P (FirstFamily.payload P.K dual).table (FirstFamily.pairing P.K dual).table

/-- The actual medial code over the paired tables. -/
noncomputable def query (P : Statement.Presentation q) (dual : Fin q → Fin q) (input : PlanarPottsInput) :
    Statement.PlaneInput (presentation P dual) :=
  WidthOne.query P (FirstFamily.payload P.K dual).table (FirstFamily.pairing P.K dual).table input

private abbrev GaugeState (input : PlanarPottsInput) (q : ℕ) := Fin ((input.val.dartCount * 2) * 1) → Fin q

/-- Flip the state at every odd numeric medial edge. -/
private def oddGauge (dual : Fin q → Fin q) (inv : Function.Involutive dual) (input : PlanarPottsInput) :
    GaugeState input q ≃ GaugeState input q where
  toFun a e := if e.val % 2 = 0 then a e else dual (a e)
  invFun a e := if e.val % 2 = 0 then a e else dual (a e)
  left_inv a := by
    funext e
    by_cases h : e.val % 2 = 0 <;> simp [h, inv (a e)]
  right_inv a := by
    funext e
    by_cases h : e.val % 2 = 0 <;> simp [h, inv (a e)]

private theorem readSite (input : PlanarPottsInput) (dual : Fin q → Fin q) (inv : Function.Involutive dual)
    (a : GaugeState input q) (r : Fin input.val.edgeCount) :
    let t (i : Fin 4) := a (siteSlots input (r, i))
    (fun i : Fin 4 => oddGauge dual inv input a (siteSlots input (r, i))) =
      ![t 0, dual (t 1), t 2, dual (t 3)] := by
  dsimp only
  funext i
  change (if (siteSlots input (r, i)).val % 2 = 0 then _ else _) = _
  rw [siteSlots_even]
  fin_cases i <;> rfl

private theorem readTurn (input : PlanarPottsInput) (dual : Fin q → Fin q) (inv : Function.Involutive dual)
    (a : GaugeState input q) (r : Fin (input.val.dartCount * 1)) :
    let t (i : Fin 2) := a (turnSlots input (r, i))
    (fun i : Fin 2 => oddGauge dual inv input a (turnSlots input (r, i))) = ![t 0, dual (t 1)] := by
  dsimp only
  funext i
  change (if (turnSlots input (r, i)).val % 2 = 0 then _ else _) = _
  rw [turnSlots_even]
  fin_cases i <;> rfl

private theorem ordinarySiteValue (K : Type) [Field K] (a : Fin 4 → Fin q) :
    weightedReversedSiteTensor (u := 1) (1 : K) 1 a =
      (loopTensor (K := K) (fun i j => if i = j then 1 else 0)).table a := by
  exact (equalityLoopTensor_table a).symm

set_option backward.isDefEq.respectTransparency false in
theorem query_value_eq_ordinary (P : Statement.Presentation q) (dual : Fin q → Fin q)
    (inv : Function.Involutive dual) (input : PlanarPottsInput) :
    Statement.holant (presentation P dual).palette (query P dual input).val =
      Statement.holant (ordinary P).palette (equalityQuery P input).val := by
  classical
  let c := (equalityQuery P input).val
  let F := [(FirstFamily.payload P.K dual).toHolant]
  let G := [(FirstFamily.pairing P.K dual).toHolant]
  let weight (s : GaugeState input q) : P.K :=
    (c.left.map (Statement.rowValue F s)).prod * (c.right.map (Statement.rowValue G s)).prod
  change (∑ a : GaugeState input q, weight a) =
    Statement.holant (weightedMedialPalette P.K q 1 1 1) c
  refine (Equiv.sum_comp (oddGauge dual inv input) weight).symm.trans ?_
  apply Finset.sum_congr rfl
  intro a _
  dsimp only [weight, Function.comp_apply]
  congr 1
  · congr 1
    apply List.map_congr_left
    intro row hr
    change row ∈ rowsFromEquiv 0 (siteSlots input) at hr
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hr
    change Statement.rowValue [⟨4, (FirstFamily.payload P.K dual).table⟩] _ _ =
      Statement.rowValue [⟨4, weightedReversedSiteTensor (u := 1) (1 : P.K) 1⟩] _ _
    rw [singletonRowValue, singletonRowValue, readSite, ordinarySiteValue]
    exact FirstFamily.payload_flip_odd P.K dual inv (fun i => a (siteSlots input (r, i)))
  · congr 1
    apply List.map_congr_left
    intro row hr
    change row ∈ rowsFromEquiv 0 (turnSlots input) at hr
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hr
    change Statement.rowValue [⟨2, (FirstFamily.pairing P.K dual).table⟩] _ _ =
      Statement.rowValue [⟨2, fun x => if x 0 = x 1 then (1 : P.K) else 0⟩] _ _
    rw [singletonRowValue, singletonRowValue, readTurn]
    exact FirstFamily.wireEntry_flip_second P.K dual inv _ _

theorem isSharpPHard (P : Statement.Presentation q) (dual : Fin q → Fin q)
    (inv : Function.Involutive dual) (hq : 2 ≤ q) : Statement.IsSharpPHard (presentation P dual) :=
  WidthOne.isSharpPHard P (FirstFamily.payload P.K dual).table (FirstFamily.pairing P.K dual).table
    (query_value_eq_ordinary P dual inv) hq

end Undec.Medial.Paired
