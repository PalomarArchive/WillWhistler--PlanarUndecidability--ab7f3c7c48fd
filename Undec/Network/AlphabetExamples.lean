module

public import Undec.Network.AlphabetPairing
public import Undec.Network.FourierLettering

/-! The groups that occur at the three thresholds. -/

@[expose] public section

namespace Undec

local notation "Modular" => Monoid.Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3))

private def modularU : Modular := Monoid.Coprod.inl (Multiplicative.ofAdd 1)

private def modularS : Modular := Monoid.Coprod.inr (Multiplicative.ofAdd 1)

private theorem zmod_generator (n : ℕ) [NeZero n] (a : Multiplicative (ZMod n)) :
    (Multiplicative.ofAdd (1 : ZMod n)) ^ a.toAdd.val = a := by
  apply Multiplicative.toAdd.injective
  change a.toAdd.val • (1 : ZMod n) = a.toAdd
  rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]

private theorem modular_generated : Subgroup.closure ({modularU, modularS} : Set Modular) = ⊤ := by
  apply top_unique
  intro a _
  let H := Subgroup.closure ({modularU, modularS} : Set Modular)
  have hU : modularU ∈ H := Subgroup.subset_closure (by simp)
  have hS : modularS ∈ H := Subgroup.subset_closure (by simp)
  refine Monoid.Coprod.induction_on (motive := fun x => x ∈ H) a ?_ ?_ ?_
  · intro x
    let addLeft : Multiplicative (ZMod 2) →* Modular := Monoid.Coprod.inl
    change addLeft x ∈ H
    rw [← zmod_generator 2 x, map_pow]
    exact H.pow_mem hU x.toAdd.val
  · intro x
    let addRight : Multiplicative (ZMod 3) →* Modular := Monoid.Coprod.inr
    change addRight x ∈ H
    rw [← zmod_generator 3 x, map_pow]
    exact H.pow_mem hS x.toAdd.val
  · exact fun _ _ => H.mul_mem

theorem modular_occurs_bipartite : Occurs .bipartite 2 Modular := by
  let deg : Fin 2 → Modular := ![modularU, modularS]
  refine ⟨Lettering.standard 2 deg, ?_, trivial⟩
  have range : Set.range deg = {modularU, modularS} := by
    ext g
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp [deg]
    · rintro (ha | hb)
      · exact ⟨0, ha.symm⟩
      · exact ⟨1, hb.symm⟩
  change Subgroup.closure (Set.range deg) = _
  rw [range]
  exact modular_generated

theorem modular_occurs_csp (ω : Qbar) (hω : IsPrimitiveRoot ω 3) : Occurs .csp 5 Modular := by
  let e := Fourier.blockNumber 2 3
  have hneg := IsPrimitiveRoot.neg_one (R := Qbar) 0 (by decide)
  let first : Multiplicative (ZMod 2) →* Modular := Monoid.Coprod.inl
  let second : Multiplicative (ZMod 3) →* Modular := Monoid.Coprod.inr
  let L : Lettering 5 Modular :=
    Fourier.lettering (-1) ω hneg hω first second
  refine ⟨L, ?_, Fourier.lettering_grades (-1) ω hneg hω first second⟩
  apply top_unique
  rw [← modular_generated, Subgroup.closure_le]
  have hU : modularU ∈ Set.range L.deg := ⟨e (.inl 1), by simp [L, e, Fourier.lettering, modularU, first]⟩
  have hS : modularS ∈ Set.range L.deg := ⟨e (.inr 1), by simp [L, e, Fourier.lettering, modularS, second]⟩
  intro g hg
  rcases hg with rfl | rfl
  · exact Subgroup.subset_closure hU
  · exact Subgroup.subset_closure hS

theorem three_involutions_occurs_holant :
    Occurs .holant 3 (Monoid.CoprodI fun _ : Fin 3 => Multiplicative (ZMod 2)) := by
  let G := Monoid.CoprodI fun _ : Fin 3 => Multiplicative (ZMod 2)
  let marker := Multiplicative.ofAdd (1 : ZMod 2)
  let deg (i : Fin 3) : G := Monoid.CoprodI.of (i := i) marker
  have squares (i : Fin 3) : deg i * deg i = 1 := by
    let f : Multiplicative (ZMod 2) →* G :=
      Monoid.CoprodI.of (M := fun _ : Fin 3 => Multiplicative (ZMod 2)) (i := i)
    change f marker * f marker = 1
    have square : marker * marker = 1 := by decide
    rw [← map_mul, square, map_one]
  refine ⟨Lettering.standard 3 deg, ?_, Lettering.standard_grades_holant deg squares⟩
  change Subgroup.closure (Set.range deg) = ⊤
  apply top_unique
  intro a _
  let H := Subgroup.closure (Set.range deg)
  refine Monoid.CoprodI.induction_on (motive := fun x => x ∈ H) a H.one_mem ?_ ?_
  · intro i x
    have hd : deg i ∈ H := Subgroup.subset_closure ⟨i, rfl⟩
    let f : Multiplicative (ZMod 2) →* G :=
      Monoid.CoprodI.of (M := fun _ : Fin 3 => Multiplicative (ZMod 2)) (i := i)
    change f x ∈ H
    rw [← zmod_generator 2 x, map_pow]
    exact H.pow_mem hd x.toAdd.val
  · exact fun _ _ => H.mul_mem

end Undec
