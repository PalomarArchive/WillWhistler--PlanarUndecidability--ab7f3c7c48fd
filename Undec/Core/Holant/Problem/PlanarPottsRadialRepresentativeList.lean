module

public import Undec.Core.Holant.Problem.PlanarPottsRadialRepresentativeRank
public import Mathlib.Data.Finset.Sort
public import Mathlib.Tactic

/-!
# Ordered source edge list and representative indices

The source-paid smaller-dart scanner has the same increasing order as
the semantic edge-representative numbering. Its first-occurrence index
is the numbered tile index.
-/
@[expose] public section

namespace Undec.Core.Holant.Problem
open Undec.Core.Holant.Source

/-- The inherited order on smaller paired darts. -/
noncomputable instance radialEdgeRepresentativeLinearOrder (code : MapCode) :
    LinearOrder (RadialEdgeRepresentative code) := by
  classical
  change LinearOrder {d : Fin code.dartCount // d < code.pairing d}
  infer_instance

/-- Increasing order isomorphism from tile indices to source edges. -/
noncomputable def radialRepresentativeOrderIso
    (code : MapCode) (hwell : code.WellFormed) :
    Fin code.edgeCount ≃o RadialEdgeRepresentative code := by
  classical
  letI : LinearOrder (RadialEdgeRepresentative code) :=
    (inferInstance : LinearOrder {d : Fin code.dartCount // d < code.pairing d})
  letI : Fintype (RadialEdgeRepresentative code) :=
    (inferInstance : Fintype {d : Fin code.dartCount // d < code.pairing d})
  have hcard : Fintype.card (RadialEdgeRepresentative code) = code.edgeCount := by
    calc
      Fintype.card (RadialEdgeRepresentative code) =
          (Finset.univ.filter (fun d : Fin code.dartCount =>
            d < code.pairing d)).card := by
        change Fintype.card {d : Fin code.dartCount // d < code.pairing d} = _
        rw [Fintype.card_subtype]
      _ = code.edgeCount :=
        planarPottsEdgeRepresentatives_card_eq_edgeCount code hwell
  exact Fintype.orderIsoFinOfCardEq _ hcard

/-- The order isomorphism is the existing representative numbering. -/
theorem radialRepresentativeOrderIso_symm_eq
    (code : MapCode) (hwell : code.WellFormed) :
    (radialRepresentativeOrderIso code hwell).symm.toEquiv =
      radialRepresentativeNumbering code hwell := by
  rfl

private theorem idxOf_map_injective
    {α β : Type*} [BEq α] [LawfulBEq α]
    [BEq β] [LawfulBEq β]
    (f : α → β) (hf : Function.Injective f)
    (values : List α) (value : α) :
    (values.map f).idxOf (f value) = values.idxOf value := by
  induction values with
  | nil => rfl
  | cons first rest ih =>
      by_cases heq : first = value
      · subst first
        simp
      · have hne : f first ≠ f value := fun h => heq (hf h)
        simp [List.idxOf_cons_ne, heq, hne, ih]

/-- The filtered source dart list is the increasing tile order. -/
theorem radialRepresentativeLowerList_eq_orderIso
    (code : MapCode) (hwell : code.WellFormed) :
    ((List.finRange code.dartCount).filter
      (fun dart => decide (dart < code.pairing dart))) =
      List.ofFn (fun i : Fin code.edgeCount =>
        (radialRepresentativeOrderIso code hwell i).val) := by
  letI : LinearOrder (RadialEdgeRepresentative code) :=
    (inferInstance : LinearOrder {d : Fin code.dartCount // d < code.pairing d})
  let e := radialRepresentativeOrderIso code hwell
  have hleft :
      ((List.finRange code.dartCount).filter
        (fun dart => decide (dart < code.pairing dart))).SortedLT :=
    ((List.sortedLT_finRange code.dartCount).pairwise.filter _).sortedLT
  have hright :
      (List.ofFn (fun i : Fin code.edgeCount => (e i).val)).SortedLT := by
    apply StrictMono.sortedLT_ofFn
    exact (Subtype.strictMono_coe _).comp e.strictMono
  apply hleft.eq_of_mem_iff hright
  intro dart
  simp only [List.mem_filter, List.mem_finRange,
    true_and, List.mem_ofFn]
  constructor
  · intro hdart
    refine ⟨e.symm ⟨dart, of_decide_eq_true hdart⟩, ?_⟩
    exact congrArg Subtype.val
      (e.apply_symm_apply ⟨dart, of_decide_eq_true hdart⟩)
  · rintro ⟨i, hi⟩
    have hproperty := (e i).property
    simpa only [← hi] using (decide_eq_true hproperty)

/-- First occurrence in the source-paid list is the tile index. -/
theorem radialRepresentativeLowerList_idxOf
    (code : MapCode) (hwell : code.WellFormed)
    (representative : RadialEdgeRepresentative code) :
    (((List.finRange code.dartCount).filter
      (fun dart => decide (dart < code.pairing dart))).map Fin.val).idxOf
        representative.val.val =
      (radialRepresentativeNumbering code hwell representative).val := by
  rw [radialRepresentativeLowerList_eq_orderIso code hwell]
  let e := radialRepresentativeOrderIso code hwell
  rw [List.ofFn_eq_map]
  have hmap : Function.Injective
      (fun i : Fin code.edgeCount => (e i).val.val) :=
    (Fin.val_injective.comp Subtype.val_injective).comp e.injective
  have hvalue :
      (fun i : Fin code.edgeCount => (e i).val.val)
        (e.symm representative) = representative.val.val := by simp [e]
  rw [← hvalue]
  simp only [List.map_map, Function.comp_def]
  rw [idxOf_map_injective _ hmap _ (e.symm representative),
    List.idxOf_finRange]
  rw [← radialRepresentativeOrderIso_symm_eq code hwell]
  rfl

end Undec.Core.Holant.Problem
