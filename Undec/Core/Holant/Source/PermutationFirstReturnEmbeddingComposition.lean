module

public import Undec.Core.Holant.Source.PermutationFirstReturnEmbedding

/-!
# Composition of indexed first-return systems

When one finite permutation is the first return to an indexed subset
and a second is the first return to a subset of those indices, their
composition is the first return to the smaller subset of the original
permutation.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.Permutation

private theorem firstReturnEmbedding_iterated
    {α β : Type*} (ambient : Equiv.Perm α)
    (middle : Equiv.Perm β) (embed : β → α)
    (hreturn : FirstReturnOnEmbedding ambient middle embed)
    (hinj : Function.Injective embed)
    (point : β) (count : ℕ) :
    ∃ length : ℕ,
      (count = 0 ↔ length = 0) ∧
      (ambient ^ length) (embed point) =
        embed ((middle ^ count) point) ∧
      ∀ step : ℕ, 0 < step → step < length →
        ∀ other : β,
          (ambient ^ step) (embed point) = embed other →
          ∃ m : ℕ, 0 < m ∧ m < count ∧
            other = (middle ^ m) point := by
  induction count with
  | zero =>
      refine ⟨0, by simp, by simp, ?_⟩
      intro step hpositive hshort
      omega
  | succ count ih =>
      obtain ⟨before, hbefore, hfinish, havoid⟩ := ih
      obtain ⟨last, hlastpos, hlastfinish, hlastavoid⟩ :=
        hreturn ((middle ^ count) point)
      refine ⟨before + last, ?_, ?_, ?_⟩
      · constructor
        · intro h
          omega
        · intro h
          omega
      · rw [pow_succ', Equiv.Perm.mul_apply]
        calc
          (ambient ^ (before + last)) (embed point) =
              (ambient ^ last) ((ambient ^ before) (embed point)) := by
                rw [Nat.add_comm before last, pow_add,
                  Equiv.Perm.mul_apply]
          _ = (ambient ^ last) (embed ((middle ^ count) point)) := by
                rw [hfinish]
          _ = embed (middle ((middle ^ count) point)) := hlastfinish
      · intro step hpositive hshort other heq
        by_cases hpre : step < before
        · obtain ⟨m, hmpos, hmlt, hother⟩ :=
            havoid step hpositive hpre other heq
          exact ⟨m, hmpos, by omega, hother⟩
        by_cases heqbefore : step = before
        · subst step
          have hother : embed ((middle ^ count) point) = embed other :=
            hfinish.symm.trans heq
          refine ⟨count, ?_, by omega, ?_⟩
          · have hcount : 0 < count := by
              have hbeforePos : 0 < before := by omega
              by_contra hzero
              have : count = 0 := by omega
              exact (by omega : before ≠ 0) (hbefore.mp this)
            exact hcount
          · exact (hinj hother).symm
        · have hlt : 0 < step - before ∧ step - before < last := by omega
          have hbad :
              (ambient ^ (step - before))
                (embed ((middle ^ count) point)) = embed other := by
            calc
              _ = (ambient ^ (step - before))
                    ((ambient ^ before) (embed point)) := by rw [hfinish]
              _ = (ambient ^ step) (embed point) := by
                rw [← Equiv.Perm.mul_apply, ← pow_add,
                  Nat.sub_add_cancel (by omega : before ≤ step)]
              _ = embed other := heq
          exact False.elim (hlastavoid (step - before)
            hlt.1 hlt.2 other hbad)

/-- First returns compose through an injectively embedded
intermediate carrier. -/
theorem FirstReturnOnEmbedding.trans
    {α β γ : Type*}
    (ambient : Equiv.Perm α) (middle : Equiv.Perm β)
    (small : Equiv.Perm γ)
    (embed : β → α) (embedSmall : γ → β)
    (hinj : Function.Injective embed)
    (hfirst : FirstReturnOnEmbedding ambient middle embed)
    (hsecond : FirstReturnOnEmbedding middle small embedSmall) :
    FirstReturnOnEmbedding ambient small (embed ∘ embedSmall) := by
  intro point
  obtain ⟨count, hpositive, hfinish, havoid⟩ := hsecond point
  obtain ⟨length, hzero, hpath, hobs⟩ :=
    firstReturnEmbedding_iterated ambient middle embed hfirst hinj
      (embedSmall point) count
  refine ⟨length, ?_, ?_, ?_⟩
  · by_contra hnot
    have hlen : length = 0 := by omega
    have : count = 0 := hzero.mpr hlen
    omega
  · rw [hfinish] at hpath
    exact hpath
  · intro step hstep hshort other heq
    obtain ⟨m, hmpositive, hmlt, hother⟩ :=
      hobs step hstep hshort (embedSmall other) heq
    exact (havoid m hmpositive hmlt other) hother.symm

/-- Transport an indexed first-return system across an equivalence
of ambient carriers that intertwines the two permutations. -/
theorem FirstReturnOnEmbedding.transportAmbient
    {α δ β : Type*} (ambient : Equiv.Perm α)
    (ambient' : Equiv.Perm δ) (small : Equiv.Perm β)
    (embed : β → α) (e : α ≃ δ)
    (hconj : ∀ x, ambient' (e x) = e (ambient x))
    (hreturn : FirstReturnOnEmbedding ambient small embed) :
    FirstReturnOnEmbedding ambient' small (e ∘ embed) := by
  have hpow (n : ℕ) (x : α) :
      (ambient' ^ n) (e x) = e ((ambient ^ n) x) := by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply,
          pow_succ', Equiv.Perm.mul_apply,
          ih, hconj]
  intro point
  obtain ⟨length, hpositive, hfinish, havoid⟩ := hreturn point
  refine ⟨length, hpositive, ?_, ?_⟩
  · change (ambient' ^ length) (e (embed point)) =
      e (embed (small point))
    rw [hpow, hfinish]
  · intro step hstep hshort other heq
    have hEq : (ambient' ^ step) (e (embed point)) =
        e (embed other) := heq
    rw [hpow] at hEq
    exact havoid step hstep hshort other (e.injective hEq)

end Undec.Core.Holant.Source.Permutation
