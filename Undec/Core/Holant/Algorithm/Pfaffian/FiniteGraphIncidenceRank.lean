module

public import Undec.Core.Holant.Algorithm.Pfaffian.FiniteGraphParity

/-!
# Rank of a connected finite multigraph incidence map

Over `ZMod 2`, the edge-incidence image of a connected nonempty
labelled multigraph is the hyperplane of vectors with zero total
sum. Its rank is therefore one less than the vertex count. Loops
and parallel edge labels are allowed.
-/

@[expose] public section

namespace Undec.Core.Holant.Algorithm.Pfaffian

open scoped Classical

noncomputable section

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

/-- The coordinate sum as a linear map over `ZMod 2`. -/
def coordinateParitySum : (V → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun parity := ∑ vertex, parity vertex
  map_add' := by
    intro first second
    simp [Finset.sum_add_distrib]
  map_smul' := by
    intro scalar parity
    simp [Finset.mul_sum]

/-- The coordinate sum is onto when the index type has a chosen point. -/
theorem coordinateParitySum_surjective (root : V) :
    Function.Surjective (coordinateParitySum (V := V)) := by
  intro scalar
  refine ⟨Pi.single root scalar, ?_⟩
  simp [coordinateParitySum, Pi.single_apply]

/-- The connected edge-incidence image is exactly the kernel of
coordinate sum. -/
theorem edgeParityRange_eq_ker_coordinateSum
    (source target : E → V)
    (hconnected : ∀ first second : V,
      Relation.EqvGen (EndpointStep source target) first second) :
    LinearMap.range (edgeParityMap source target) =
      LinearMap.ker (coordinateParitySum (V := V)) := by
  ext parity
  rw [mem_edgeParityRange_iff_sum_eq_zero source target hconnected]
  simp [coordinateParitySum]

/-- Rank of the incidence map of a nonempty connected labelled
multigraph: `rank + 1 = number of vertices`. -/
theorem finrank_edgeParityRange_add_one_eq_card
    (source target : E → V)
    (root : V)
    (hconnected : ∀ first second : V,
      Relation.EqvGen (EndpointStep source target) first second) :
    Module.finrank (ZMod 2)
        (LinearMap.range (edgeParityMap source target)) + 1 =
      Fintype.card V := by
  rw [edgeParityRange_eq_ker_coordinateSum source target hconnected]
  have hne : coordinateParitySum (V := V) ≠ 0 := by
    intro hzero
    obtain ⟨parity, hparity⟩ :=
      coordinateParitySum_surjective root (1 : ZMod 2)
    rw [hzero] at hparity
    norm_num at hparity
  letI : DivisionRing (ZMod 2) := (ZMod.instField 2).toDivisionRing
  letI : AddCommGroup (ZMod 2) := (ZMod.instField 2).toDivisionRing.toAddCommGroup
  letI : Module (ZMod 2) (ZMod 2) :=
    @Semiring.toModule (ZMod 2) (ZMod.instField 2).toDivisionRing.toSemiring
  letI : Module (ZMod 2) (V → ZMod 2) := inferInstance
  simpa only [Module.finrank_fintype_fun_eq_card] using
    (Module.Dual.finrank_ker_add_one_of_ne_zero hne)

end
end Undec.Core.Holant.Algorithm.Pfaffian
