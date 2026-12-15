module

public import Undec.Core.Holant.Source.MapCanonicalOrbitRows

/-!
# Canonical numeric numbering of permutation orbits

The canonical seed list contains the least numbered point of each
orbit. Its list position is a numeric orbit number. The point-to-number
map is computable from the permutation table; the equivalence to the
mathematical orbit quotient is used only in proofs.
-/

@[expose] public section

namespace Undec.Core.Holant.Source

open Undec.Core.Holant.Algorithm.Pfaffian

/-- The position of a point's least orbit representative in the
canonical seed list. -/
def canonicalOrbitIndex {n : ℕ}
    (rotation : Equiv.Perm (Fin n)) (point : Fin n) :
    Fin (canonicalOrbitSeeds rotation).length :=
  ⟨(canonicalOrbitSeeds rotation).idxOf
      (permutationOrbitId rotation point),
    List.idxOf_lt_length_iff.mpr
      (canonicalOrbitSeeds_id_mem rotation point)⟩

theorem canonicalOrbitSeeds_get_id {n : ℕ}
    (rotation : Equiv.Perm (Fin n))
    (index : Fin (canonicalOrbitSeeds rotation).length) :
    permutationOrbitId rotation
        ((canonicalOrbitSeeds rotation).get index) =
      (canonicalOrbitSeeds rotation).get index := by
  exact ((mem_canonicalOrbitSeeds rotation _).mp
    (List.get_mem _ _)).symm

/-- A canonical seed's orbit number is its list position. -/
theorem canonicalOrbitIndex_get {n : ℕ}
    (rotation : Equiv.Perm (Fin n))
    (index : Fin (canonicalOrbitSeeds rotation).length) :
    canonicalOrbitIndex rotation
      ((canonicalOrbitSeeds rotation).get index) = index := by
  apply Fin.ext
  simp only [canonicalOrbitIndex, canonicalOrbitSeeds_get_id]
  exact List.get_idxOf
    (canonicalOrbitSeeds_nodup rotation) index

/-- Equal numeric orbit numbers are exactly equal mathematical
rotation orbits. -/
theorem canonicalOrbitIndex_eq_iff_sameCycle {n : ℕ}
    (rotation : Equiv.Perm (Fin n))
    (first second : Fin n) :
    canonicalOrbitIndex rotation first =
        canonicalOrbitIndex rotation second ↔
      rotation.SameCycle first second := by
  rw [← permutationOrbitId_eq_iff_sameCycle rotation]
  constructor
  · intro h
    have hget := congrArg
      (fun index : Fin (canonicalOrbitSeeds rotation).length =>
        (canonicalOrbitSeeds rotation).get index) h
    simpa only [canonicalOrbitIndex, List.idxOf_get]
      using hget
  · intro h
    exact Fin.ext (congrArg
      ((canonicalOrbitSeeds rotation).idxOf) h)

/-- The canonical numeric positions are in bijection with the
mathematical quotient by rotation cycles. -/
noncomputable def canonicalOrbitEquiv {n : ℕ}
    (rotation : Equiv.Perm (Fin n)) :
    Fin (canonicalOrbitSeeds rotation).length ≃
      Permutation.OrbitQuotient rotation :=
  Equiv.ofBijective
    (fun index => (⟦(canonicalOrbitSeeds rotation).get index⟧ :
      Permutation.OrbitQuotient rotation))
    (by
      constructor
      · intro first second h
        apply (canonicalOrbitSeeds_nodup rotation).injective_get
        have hcycle : rotation.SameCycle
            ((canonicalOrbitSeeds rotation).get first)
            ((canonicalOrbitSeeds rotation).get second) :=
          Quotient.exact h
        have hid :=
          (permutationOrbitId_eq_iff_sameCycle rotation _ _).mpr
            hcycle
        simpa only [canonicalOrbitSeeds_get_id] using hid
      · intro orbit
        refine Quotient.inductionOn orbit (fun point => ?_)
        refine ⟨canonicalOrbitIndex rotation point, ?_⟩
        change (⟦(canonicalOrbitSeeds rotation).get
          (canonicalOrbitIndex rotation point)⟧ :
            Permutation.OrbitQuotient rotation) = ⟦point⟧
        have hget : (canonicalOrbitSeeds rotation).get
            (canonicalOrbitIndex rotation point) =
            permutationOrbitId rotation point := by
          exact List.idxOf_get
            (List.idxOf_lt_length_iff.mpr
              (canonicalOrbitSeeds_id_mem rotation point))
        rw [hget]
        exact Quotient.sound
          (permutationOrbitId_sameCycle rotation point).symm)

@[simp] theorem canonicalOrbitEquiv_apply_index {n : ℕ}
    (rotation : Equiv.Perm (Fin n)) (point : Fin n) :
    canonicalOrbitEquiv rotation
      (canonicalOrbitIndex rotation point) = ⟦point⟧ := by
  change (⟦(canonicalOrbitSeeds rotation).get
    (canonicalOrbitIndex rotation point)⟧ :
      Permutation.OrbitQuotient rotation) = ⟦point⟧
  have hget : (canonicalOrbitSeeds rotation).get
      (canonicalOrbitIndex rotation point) =
      permutationOrbitId rotation point := by
    exact List.idxOf_get
      (List.idxOf_lt_length_iff.mpr
        (canonicalOrbitSeeds_id_mem rotation point))
  rw [hget]
  exact Quotient.sound
    (permutationOrbitId_sameCycle rotation point).symm

end Undec.Core.Holant.Source
