module

public import Undec.Core.Holant.Source.PermutationSigmaOrbit
public import Undec.Core.Holant.Source.PermutationOrbitQuotient
public import Undec.Core.Holant.Source.PermutationOrbitSum

/-!
# Orbit count of finite cyclic rotation

The canonical predecessor and successor rotations each have one orbit on a
nonempty finite port order and no orbit on an empty order.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.Permutation

/-- Finite successor rotation has exactly one orbit when the carrier is
nonempty. -/
theorem orbitCount_finRotate (n : ℕ) :
    orbitCount (finRotate n) = if n = 0 then 0 else 1 := by
  cases n with
  | zero =>
      have hrotation :
          finRotate 0 = (1 : Equiv.Perm (Fin 0)) := by
        ext port
        exact port.elim0
      rw [hrotation, orbitCount_one]
      simp
  | succ n =>
      classical
      letI : Fintype (OrbitQuotient (finRotate (n + 1))) :=
        Fintype.ofFinite _
      have hcard :
          Fintype.card (OrbitQuotient (finRotate (n + 1))) = 1 := by
        apply Fintype.card_eq_one_iff.mpr
        refine ⟨Quotient.mk _ (0 : Fin (n + 1)), ?_⟩
        intro orbit
        refine Quotient.inductionOn orbit ?_
        intro port
        exact Quotient.sound (finRotate_sameCycle port 0)
      rw [← card_orbitQuotient, Nat.card_eq_fintype_card]
      simpa using hcard

/-- Cyclic predecessor has the same one-orbit count. -/
theorem orbitCount_finRotate_symm (n : ℕ) :
    orbitCount ((finRotate n)⁻¹) = if n = 0 then 0 else 1 := by
  rw [orbitCount_inv, orbitCount_finRotate]

end Undec.Core.Holant.Source.Permutation
