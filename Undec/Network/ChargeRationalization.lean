module

public import Undec.Network.Charges
public import Mathlib.Topology.Instances.Rat

/-! A finite system of homogeneous rational equalities and strict inequalities
can use rational charges whenever it has real charges. -/

@[expose] public section

namespace Undec

open scoped BigOperators

/-- Approximate a basis of the rational span of the charges, preserving the
equalities exactly and retaining all the finitely many strict inequalities. -/
theorem exists_rational_charges {α ι : Type} [Finite α] [Finite ι]
    (words : ι → List α) (positive : ι → Bool) (charge : α → ℝ)
    (system : ∀ j, if positive j then 0 < ((words j).map charge).sum else ((words j).map charge).sum = 0) :
    ∃ c : α → ℚ, ∀ j, if positive j then 0 < ((words j).map c).sum else ((words j).map c).sum = 0 := by
  classical
  let span := Submodule.span ℚ (Set.range charge)
  let : FiniteDimensional ℚ span := FiniteDimensional.span_of_finite _ (Set.finite_range charge)
  let χ (i : α) : span := ⟨charge i, Submodule.subset_span ⟨i, rfl⟩⟩
  let total (j : ι) : span := ((words j).map χ).sum
  have total_val (j : ι) : (total j : ℝ) = ((words j).map charge).sum := by
    change span.subtype (((words j).map χ).sum) = _
    rw [map_list_sum, List.map_map]
    rfl
  let I := Fin (Module.finrank ℚ span)
  let basis : Module.Basis I ℚ span := Module.finBasis ℚ span
  let value (j : ι) (y : I → ℝ) : ℝ := ∑ i, (basis.equivFun (total j) i : ℝ) * y i
  have continuous (j : ι) : Continuous (value j) :=
    continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)
  let original (i : I) : ℝ := span.subtype (basis i)
  have original_value (j : ι) : value j original = (total j : ℝ) := by
    change value j original = span.subtype (total j)
    have sum := congrArg span.subtype (basis.sum_repr (total j))
    rw [map_sum] at sum
    simpa only [value, original, Module.Basis.equivFun_apply, LinearMap.map_smul, Rat.smul_def] using sum
  let J := {j : ι // positive j}
  let region : Set (I → ℝ) := ⋂ j : J, {y | 0 < value j.val y}
  have openRegion : IsOpen region := isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (continuous j.val)
  have nonempty : region.Nonempty := by
    refine ⟨original, Set.mem_iInter.mpr fun j => ?_⟩
    change 0 < value j.val original
    rw [original_value, total_val]
    simpa only [ite_eq_left j.property] using system j.val
  have dense : DenseRange (fun (z : I → ℚ) i => (z i : ℝ)) :=
    DenseRange.piMap (fun _ : I => (Rat.denseRange_cast : DenseRange (Rat.cast : ℚ → ℝ)))
  obtain ⟨z, mem⟩ := dense.exists_mem_open openRegion nonempty
  let convert : span →ₗ[ℚ] ℚ := basis.constr ℚ z
  let c (i : α) := convert (χ i)
  have new_total (j : ι) : ((words j).map c).sum = convert (total j) := by
    simp only [total, map_list_sum, List.map_map]
    rfl
  refine ⟨c, fun j => ?_⟩
  rw [new_total]
  by_cases active : positive j
  · rw [ite_eq_left active, ← Rat.cast_pos (K := ℝ)]
    have computed : (convert (total j) : ℝ) = value j (fun i => (z i : ℝ)) := by
      simp [convert, value, smul_eq_mul]
    exact computed.symm ▸ Set.mem_iInter.mp mem (⟨j, active⟩ : J)
  · rw [ite_eq_right active]
    have vanish := system j
    rw [ite_eq_right active] at vanish
    have zero : total j = 0 := Subtype.ext ((total_val j).trans vanish)
    rw [zero, map_zero]

end Undec
