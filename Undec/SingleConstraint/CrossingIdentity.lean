module

public import Undec.Statement.Defs

/-! The local crossing identity on at most three colours. -/

@[expose] public section

namespace Undec.SingleConstraint

/-- A partition of four cyclic ports, recorded by the block name of each port. -/
abbrev FourPartition := Fin 4 → Fin 4

/-- The crossing partition has exactly the two pairs of opposite ports. -/
def FourPartition.Noncrossing (partition : FourPartition) : Prop :=
  ¬ (partition 0 = partition 2 ∧ partition 1 = partition 3 ∧ partition 0 ≠ partition 1)

instance (partition : FourPartition) : Decidable partition.Noncrossing := by
  unfold FourPartition.Noncrossing
  infer_instance

/-- The indicator that the state is constant on every block. -/
def partitionIndicator (K : Type) [Zero K] [One K] {D : Type} [DecidableEq D]
    (partition : FourPartition) (a : Fin 4 → D) : K :=
  if ∀ i j, partition i = partition j → a i = a j then 1 else 0

def oppositePairs : FourPartition := ![0, 1, 0, 1]

/-- The integer coefficients of the fourteen noncrossing equality constraints. -/
def crossingExpansion : List (ℤ × FourPartition) :=
  [(-1, ![0, 1, 2, 3]),
    (1, ![0, 0, 2, 3]), (1, ![0, 1, 0, 3]), (1, ![0, 1, 2, 0]),
    (1, ![0, 1, 1, 3]), (1, ![0, 1, 2, 1]), (1, ![0, 1, 2, 2]),
    (-1, ![0, 0, 2, 2]), (-1, ![0, 1, 1, 0]),
    (-2, ![0, 0, 0, 3]), (-2, ![0, 0, 2, 0]), (-2, ![0, 1, 0, 0]), (-2, ![0, 1, 1, 1]),
    (6, ![0, 0, 0, 0])]

theorem crossingExpansion_noncrossing :
    ∀ term ∈ crossingExpansion, term.2.Noncrossing := by
  intro term hterm
  simp only [crossingExpansion, List.mem_cons, List.not_mem_nil, or_false] at hterm
  rcases hterm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide

private theorem partitionIndicator_map {R S : Type} [Semiring R] [Semiring S]
    {D : Type} [DecidableEq D] (f : R →+* S) (partition : FourPartition) (a : Fin 4 → D) :
    f (partitionIndicator R partition a) = partitionIndicator S partition a := by
  simp [partitionIndicator, apply_ite f]

private theorem partitionIndicator_of_injective {K : Type} [Zero K] [One K]
    {D E : Type} [DecidableEq D] [DecidableEq E] {f : D → E} (hf : Function.Injective f)
    (partition : FourPartition) (a : Fin 4 → D) :
    partitionIndicator K partition (f ∘ a) = partitionIndicator K partition a := by
  simp only [partitionIndicator, Function.comp_apply, hf.eq_iff]

set_option maxRecDepth 2000 in
set_option maxHeartbeats 800000 in
private theorem crossingExpansion_integer : ∀ a : Fin 4 → Fin 3,
    partitionIndicator ℤ oppositePairs a =
      (crossingExpansion.map fun term => term.1 * partitionIndicator ℤ term.2 a).sum := by
  decide

/-- A plain crossing on at most three colours is the stated combination of noncrossing
partitions, in any commutative ring of coefficients. -/
theorem crossingIdentity (K : Type) [CommRing K] {q : ℕ} (hq : q ≤ 3) (a : Fin 4 → Fin q) :
    partitionIndicator K oppositePairs a =
      (crossingExpansion.map fun term => (term.1 : K) * partitionIndicator K term.2 a).sum := by
  have h := congrArg (Int.castRingHom K) (crossingExpansion_integer (Fin.castLE hq ∘ a))
  simp only [partitionIndicator_map, map_list_sum, List.map_map] at h
  have maps : (Int.castRingHom K ∘ fun term : ℤ × FourPartition =>
      term.1 * partitionIndicator ℤ term.2 (Fin.castLE hq ∘ a)) =
      (fun term => (term.1 : K) * partitionIndicator K term.2 a) := by
    funext term
    simp only [Function.comp_apply, map_mul, partitionIndicator_map,
      partitionIndicator_of_injective (Fin.castLE_injective hq)]
    rfl
  rw [maps] at h
  simpa only [partitionIndicator_of_injective (Fin.castLE_injective hq)] using h

end Undec.SingleConstraint
