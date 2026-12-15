module

public import Undec.Core.Holant.Source.PermutationOrbitQuotient

/-!
# Independent copies of a permutation

When a permutation acts on the first coordinate and fixes the second,
its orbits are pairs of an original orbit and one second-coordinate
label. This is the width multiplication used by the radial boundary
matching model.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.Permutation

variable {α β : Type*}

/-- Act on the first coordinate and fix the second. -/
def prodIdentity (permutation : Equiv.Perm α) :
    Equiv.Perm (α × β) :=
  Equiv.prodCongr permutation (1 : Equiv.Perm β)

private theorem prodCongr_one_pow_apply
    (permutation : Equiv.Perm α) (count : ℕ) (point : α × β) :
    ((prodIdentity (β := β) permutation) ^ count) point =
      ((permutation ^ count) point.1, point.2) := by
  induction count with
  | zero => simp
  | succ count ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih]
      simp [prodIdentity, Equiv.Perm.mul_apply, pow_succ']

theorem prodCongr_one_sameCycle_iff
    [Finite α] [Finite β]
    (permutation : Equiv.Perm α)
    (first second : α × β) :
    (prodIdentity (β := β) permutation).SameCycle
        first second ↔
      permutation.SameCycle first.1 second.1 ∧
        first.2 = second.2 := by
  constructor
  · intro hsame
    obtain ⟨count, hcount⟩ := hsame.exists_nat_pow_eq
    rw [prodCongr_one_pow_apply] at hcount
    constructor
    · refine ⟨(count : ℤ), ?_⟩
      simpa only [zpow_natCast] using congrArg Prod.fst hcount
    · have hlabel :
          (((permutation ^ count) first.1, first.2) : α × β).2 =
            second.2 :=
        congrArg (fun pair : α × β => pair.2) hcount
      exact hlabel
  · rintro ⟨hsame, hlabel⟩
    obtain ⟨count, hcount⟩ := hsame.exists_nat_pow_eq
    refine ⟨(count : ℤ), ?_⟩
    rw [zpow_natCast, prodCongr_one_pow_apply]
    exact Prod.ext hcount hlabel

/-- A product orbit is one original orbit together with its fixed
second-coordinate label. -/
noncomputable def prodCongrOneOrbitEquiv
    [Finite α] [Finite β]
    (permutation : Equiv.Perm α) :
    OrbitQuotient
        (prodIdentity (β := β) permutation) ≃
      OrbitQuotient permutation × β := by
  let forward :
      OrbitQuotient
          (prodIdentity (β := β) permutation) →
        OrbitQuotient permutation × β :=
    Quotient.lift
      (fun point => (⟦point.1⟧, point.2))
      (by
        intro first second hsame
        obtain ⟨horbit, hlabel⟩ :=
          (prodCongr_one_sameCycle_iff permutation first second).mp hsame
        exact Prod.ext (Quotient.sound horbit) hlabel)
  refine Equiv.ofBijective forward ⟨?_, ?_⟩
  · intro first second heq
    revert heq
    refine Quotient.inductionOn₂ first second ?_
    intro a b heq
    change ((⟦a.1⟧ : OrbitQuotient permutation), a.2) =
      ((⟦b.1⟧ : OrbitQuotient permutation), b.2) at heq
    have hfirst : (⟦a.1⟧ : OrbitQuotient permutation) = ⟦b.1⟧ :=
      congrArg Prod.fst heq
    have hlabel :
        (((⟦a.1⟧ : OrbitQuotient permutation), a.2) :
          OrbitQuotient permutation × β).2 =
        (((⟦b.1⟧ : OrbitQuotient permutation), b.2) :
          OrbitQuotient permutation × β).2 :=
      congrArg (fun pair : OrbitQuotient permutation × β => pair.2) heq
    apply Quotient.sound
    exact (prodCongr_one_sameCycle_iff permutation a b).mpr
      ⟨Quotient.exact hfirst, hlabel⟩
  · rintro ⟨orbit, label⟩
    refine Quotient.inductionOn orbit ?_
    intro point
    exact ⟨⟦(point, label)⟧, rfl⟩

theorem orbitCount_prodCongr_one
    [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    (permutation : Equiv.Perm α) :
    orbitCount (prodIdentity (β := β) permutation) =
      orbitCount permutation * Fintype.card β := by
  rw [← card_orbitQuotient, ← card_orbitQuotient]
  calc
    Nat.card (OrbitQuotient
        (prodIdentity (β := β) permutation)) =
      Nat.card (OrbitQuotient permutation × β) :=
        Nat.card_congr (prodCongrOneOrbitEquiv permutation)
    _ = Nat.card (OrbitQuotient permutation) * Fintype.card β := by
      simp [Nat.card_prod]

end Undec.Core.Holant.Source.Permutation
