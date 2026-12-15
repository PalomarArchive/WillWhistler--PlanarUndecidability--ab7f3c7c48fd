module

public import Undec.Core.Holant.Problem.PlanarPottsRadialIndexedLeafPairs
public import Mathlib.Data.Finset.Sort
public import Mathlib.Tactic

/-!
# Numeric rank of radial source edge representatives

The increasing lower-endpoint numbering agrees with a finite scan of
the public source pairing row.
-/
@[expose] public section

namespace Undec.Core.Holant.Problem
open Undec.Core.Holant.Source

private theorem orderIsoFin_symm_val_eq_card_lt
    {α : Type*} [LinearOrder α] [Fintype α]
    {n : ℕ} (hn : Fintype.card α = n) (x : α) :
    ((Fintype.orderIsoFinOfCardEq α hn).symm x).val =
      (Finset.univ.filter (fun y : α => y < x)).card := by
  let e := Fintype.orderIsoFinOfCardEq α hn
  have hset :
      (Finset.univ.filter (fun y : α => y < x)).image e.symm =
        (Finset.univ.filter (fun i : Fin n => i < e.symm x)) := by
    ext i
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact e.symm.strictMono hy
    · intro hi
      refine ⟨e i, ?_, by simp [e]⟩
      simpa only [e.apply_symm_apply] using e.strictMono hi
  calc
    _ = (Finset.univ.filter (fun i : Fin n => i < e.symm x)).card := by
      simp only [Fin.lt_def, Fin.card_filter_val_lt]
      exact (Nat.min_eq_right (Nat.le_of_lt (e.symm x).isLt)).symm
    _ = (Finset.univ.filter (fun y : α => y < x)).card := by
      rw [← hset]
      exact (Finset.card_image_of_injective _ e.symm.injective)


/-- A representative is numbered by the count of preceding lower endpoints. -/
theorem radialRepresentativeNumbering_val_eq_rank
    (code : MapCode) (hwell : code.WellFormed)
    (representative : RadialEdgeRepresentative code) :
    (radialRepresentativeNumbering code hwell representative).val =
      (Finset.univ.filter (fun d : Fin code.dartCount =>
        d < code.pairing d ∧ d < representative.val)).card := by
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
  have hrank := orderIsoFin_symm_val_eq_card_lt hcard representative
  have heq :
      ((Finset.univ.filter (fun y : RadialEdgeRepresentative code =>
        y < representative)).image Subtype.val) =
      (Finset.univ.filter (fun d : Fin code.dartCount =>
        d < code.pairing d ∧ d < representative.val)) := by
    ext d
    constructor
    · intro hd
      obtain ⟨y, hy, hval⟩ := Finset.mem_image.mp hd
      subst d
      have hlt : y < representative := (Finset.mem_filter.mp hy).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨y.property, hlt⟩⟩
    · intro hd
      obtain ⟨hpair, hlt⟩ := (Finset.mem_filter.mp hd).2
      apply Finset.mem_image.mpr
      exact ⟨⟨d, hpair⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
  change (radialRepresentativeNumbering code hwell representative).val = _
  calc
    _ = (Finset.univ.filter (fun y : RadialEdgeRepresentative code =>
        y < representative)).card := by
      exact hrank
    _ = _ := by
      rw [← heq]
      exact (Finset.card_image_of_injective _ Subtype.val_injective).symm

end Undec.Core.Holant.Problem
