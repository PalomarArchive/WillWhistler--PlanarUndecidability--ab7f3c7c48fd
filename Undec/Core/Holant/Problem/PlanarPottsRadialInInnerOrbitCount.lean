module

public import Undec.Core.Holant.Problem.PlanarPottsRadialInOuterReturn
public import Undec.Core.Holant.Source.PermutationOrbitRestriction
public import Undec.Core.Holant.Source.PermutationOrbitLabel
public import Undec.Core.Holant.Source.PermutationSigmaOrbit

/-!
# The interior incoming radial return orbits

The four checked local transitions give a cyclic parametrization of
all interior slots by a band, position, and phase. Their orbit count
is `(k-1)²`; the remaining slots are counted separately.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source.Permutation
open scoped Classical

abbrev RadialInInnerMarker (k : ℕ) :=
  Fin (k - 1) × Fin (k - 1)

/-- The four successive slots of one interior incoming cycle. -/
def radialTileInInnerSlot
    (k : ℕ) (hk : 0 < k)
    (index : RadialInInnerMarker k × Fin 4) :
    RadialTileSlot k :=
  let a := index.1.1
  let b := index.1.2
  let phase := index.2
  if phase = 0 then
    (⟨a.val + 1, by have := a.isLt; omega⟩,
      (0, ⟨b.val + 1, by have := b.isLt; omega⟩))
  else if phase = 1 then
    (⟨a.val + 1, by have := a.isLt; omega⟩,
      (2, ⟨b.val + 1, by have := b.isLt; omega⟩))
  else if phase = 2 then
    (⟨a.val, by have := a.isLt; omega⟩,
      (1, ⟨b.val, by have := b.isLt; omega⟩))
  else
    (⟨a.val, by have := a.isLt; omega⟩,
      (3, ⟨b.val + 1, by have := b.isLt; omega⟩))

theorem radialTileInInnerSlot_injective
    (k : ℕ) (hk : 0 < k) :
    Function.Injective (radialTileInInnerSlot k hk) := by
  rintro ⟨⟨a,b⟩,phase⟩ ⟨⟨c,d⟩,other⟩ h
  fin_cases phase <;> fin_cases other <;>
    simp [radialTileInInnerSlot] at h ⊢
  all_goals exact ⟨Fin.ext h.1, Fin.ext h.2⟩

/-- Rotate only the four-slot phase, keeping its interior marker. -/
def radialTileInInnerPhaseRotate (k : ℕ) :
    Equiv.Perm (RadialInInnerMarker k × Fin 4) :=
  Equiv.prodCongr (Equiv.refl _) (finRotate 4)

theorem radialTileInInnerSlot_intertwines
    (k : ℕ) (hk : 0 < k)
    (index : RadialInInnerMarker k × Fin 4) :
    radialTileInInnerSlot k hk
        (radialTileInInnerPhaseRotate k index) =
      radialTileInBlueReturnSlot k hk
        (radialTileInInnerSlot k hk index) := by
  obtain ⟨⟨a,b⟩,phase⟩ := index
  fin_cases phase
  · simpa [radialTileInInnerPhaseRotate,
      radialTileInInnerSlot,
      show finRotate 4 (0 : Fin 4) = 1 by decide] using
        (radialTileInReturn_inner_rowZero k hk a b).symm
  · simpa [radialTileInInnerPhaseRotate,
      radialTileInInnerSlot,
      show finRotate 4 (1 : Fin 4) = 2 by decide] using
        (radialTileInReturn_inner_rowTwo k hk a b).symm
  · simpa [radialTileInInnerPhaseRotate,
      radialTileInInnerSlot,
      show finRotate 4 (2 : Fin 4) = 3 by decide] using
        (radialTileInReturn_inner_rowOne k hk a b).symm
  · simpa [radialTileInInnerPhaseRotate,
      radialTileInInnerSlot,
      show finRotate 4 (3 : Fin 4) = 0 by decide] using
        (radialTileInReturn_inner_rowThree k hk a b).symm

/-- The image of the explicit interior four-cycle chart. -/
def radialTileInInner
    (k : ℕ) (hk : 0 < k) (slot : RadialTileSlot k) : Prop :=
  ∃ index : RadialInInnerMarker k × Fin 4,
    radialTileInInnerSlot k hk index = slot

theorem radialTileInInner_invariant
    (k : ℕ) (hk : 0 < k) (slot : RadialTileSlot k) :
    radialTileInInner k hk
        (radialTileInBlueReturnSlot k hk slot) ↔
      radialTileInInner k hk slot := by
  apply permutation_predicate_invariant_of_forward
    (radialTileInBlueReturnSlot k hk) (radialTileInInner k hk)
  intro point hpoint
  obtain ⟨index, rfl⟩ := hpoint
  exact ⟨radialTileInInnerPhaseRotate k index,
    radialTileInInnerSlot_intertwines k hk index⟩

/-- The phase chart is a bijection onto the interior slots. -/
noncomputable def radialTileInInnerSlotEquiv
    (k : ℕ) (hk : 0 < k) :
    (RadialInInnerMarker k × Fin 4) ≃
      {slot : RadialTileSlot k // radialTileInInner k hk slot} :=
  Equiv.ofBijective
    (fun index =>
      ⟨radialTileInInnerSlot k hk index, ⟨index, rfl⟩⟩)
    (by
      constructor
      · intro first second heq
        apply radialTileInInnerSlot_injective k hk
        exact congrArg Subtype.val heq
      · rintro ⟨slot, index, hindex⟩
        exact ⟨index, Subtype.ext hindex⟩)

/-- Interior incoming return is conjugate to four-phase rotation. -/
theorem radialTileInInnerSlotEquiv_intertwines
    (k : ℕ) (hk : 0 < k)
    (index : RadialInInnerMarker k × Fin 4) :
    radialTileInInnerSlotEquiv k hk
        (radialTileInInnerPhaseRotate k index) =
      (radialTileInBlueReturnSlot k hk).subtypePerm
        (radialTileInInner_invariant k hk)
        (radialTileInInnerSlotEquiv k hk index) := by
  apply Subtype.ext
  exact radialTileInInnerSlot_intertwines k hk index

private def radialTileInInnerSigmaRotate (k : ℕ) :
    Equiv.Perm (Σ _ : RadialInInnerMarker k, Fin 4) :=
  Equiv.Perm.sigmaCongrRight (fun _ => finRotate 4)

private theorem radialTileInInnerSigmaRotate_intertwines
    (k : ℕ)
    (point : Σ _ : RadialInInnerMarker k, Fin 4) :
    (Equiv.sigmaEquivProd (RadialInInnerMarker k) (Fin 4))
        (radialTileInInnerSigmaRotate k point) =
      radialTileInInnerPhaseRotate k
        ((Equiv.sigmaEquivProd (RadialInInnerMarker k) (Fin 4)) point) := by
  rcases point with ⟨marker, phase⟩
  rfl

/-- A fibrewise rotation of interior phases has one orbit per
interior marker. -/
private noncomputable def radialTileInInnerSigmaOrbitEquiv
    (k : ℕ) :
    OrbitQuotient (radialTileInInnerSigmaRotate k) ≃
      RadialInInnerMarker k where
  toFun := Quotient.lift Sigma.fst
    (by
      intro first second hsame
      exact sigmaCongrRight_fst_eq_of_sameCycle
        (fun _ : RadialInInnerMarker k => finRotate 4)
        first second hsame)
  invFun marker := ⟦⟨marker, (0 : Fin 4)⟩⟧
  left_inv := by
    intro orbit
    refine Quotient.inductionOn orbit ?_
    rintro ⟨marker, phase⟩
    apply Quotient.sound
    exact sameCycle_sigmaCongrRight_of_sameFiber
      (fun _ : RadialInInnerMarker k => finRotate 4)
      marker 0 phase (finRotate_sameCycle 0 phase)
  right_inv := by
    intro marker
    rfl

theorem radialTileInInnerPhaseRotate_orbitCount
    (k : ℕ) :
    orbitCount (radialTileInInnerPhaseRotate k) =
      (k - 1) * (k - 1) := by
  have hconj := orbitCount_conj_equiv
    (Equiv.sigmaEquivProd (RadialInInnerMarker k) (Fin 4))
    (radialTileInInnerSigmaRotate_intertwines k)
  rw [← hconj, ← card_orbitQuotient]
  simpa using Nat.card_congr
    (radialTileInInnerSigmaOrbitEquiv k)

/-- All interior incoming four-cycles together contribute exactly
`(k-1)²` orbits. -/
theorem radialTileInInner_orbitCount
    (k : ℕ) (hk : 0 < k) :
    orbitCount ((radialTileInBlueReturnSlot k hk).subtypePerm
      (radialTileInInner_invariant k hk)) =
      (k - 1) * (k - 1) := by
  classical
  have hconj := orbitCount_conj_equiv
    (radialTileInInnerSlotEquiv k hk)
    (radialTileInInnerSlotEquiv_intertwines k hk)
  exact hconj.symm.trans
    (radialTileInInnerPhaseRotate_orbitCount k)

end Undec.Core.Holant.Problem
