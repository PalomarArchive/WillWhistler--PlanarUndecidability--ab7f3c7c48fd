module

public import Undec.Core.Holant.Problem.PlanarPottsRadialTypedFaceOrientation
public import Undec.Core.Holant.Source.PermutationFirstReturnEmbedding

/-!
# Blue-dart returns in the radial tile

Starting from an outgoing blue dart, one face step follows the blue
successor. If the successor's red dart was inserted on the outgoing
side, the face makes one additional red step before it next reaches
an outgoing blue dart. The return label is then the red mate of the
successor label.

These are local all-width statements. Counting the cycles of the
resulting return operation still requires a global orbit argument.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source.Permutation

private theorem radialTileFace_square_apply
    (k : ℕ) (hk : 0 < k) (dart : RadialTileDart k) :
    (radialTileFacePermutation k hk ^ 2) dart =
      radialTileFacePermutation k hk
        (radialTileFacePermutation k hk dart) := by
  simp [pow_succ', Equiv.Perm.mul_apply]

private theorem radialTileFace_cube_apply
    (k : ℕ) (hk : 0 < k) (dart : RadialTileDart k) :
    (radialTileFacePermutation k hk ^ 3) dart =
      radialTileFacePermutation k hk
        (radialTileFacePermutation k hk
          (radialTileFacePermutation k hk dart)) := by
  simp [pow_succ', Equiv.Perm.mul_apply]

/-- At a side-one successor, the outgoing face immediately continues
along the blue cycle. -/
theorem radialTileFace_blueOut_return_one
    (k : ℕ) (hk : 0 < k)
    (label : RadialTileVertexLabel k)
    (hside : radialTileRedSide
      (radialTileBlueNextLabel k hk label) = true) :
    radialTileFacePermutation k hk (.inl (label, 0)) =
      .inl (radialTileBlueNextLabel k hk label, 0) := by
  rw [radialTileFace_blueOut]
  simp [radialTileLocalRotate, hside]

/-- At a side-zero successor, the face crosses its internal red edge
and reaches the outgoing blue dart of the red-mate label in exactly
two face steps. Boundary ports have side one, so no leaf case arises. -/
theorem radialTileFace_blueOut_return_two
    (k : ℕ) (hk : 0 < k)
    (label : RadialTileVertexLabel k)
    (hside : radialTileRedSide
      (radialTileBlueNextLabel k hk label) = false) :
    (radialTileFacePermutation k hk ^ 2) (.inl (label, 0)) =
      .inl (radialTileVertexLabelFlip k
        (radialTileBlueNextLabel k hk label), 0) := by
  let next := radialTileBlueNextLabel k hk label
  have hnext : next = radialTileBlueNextLabel k hk label := rfl
  change (radialTileFacePermutation k hk ^ 2) (.inl (label, 0)) =
    .inl (radialTileVertexLabelFlip k next, 0)
  have hfirst : radialTileFacePermutation k hk (.inl (label, 0)) =
      .inl (next, 2) := by
    rw [radialTileFace_blueOut]
    simp [next, radialTileLocalRotate, hside]
  rw [radialTileFace_square_apply, hfirst]
  rcases next with port | ⟨site, endSide⟩
  · rw [← hnext] at hside
    have hbad : False := by
      have hside' : radialTileRedSide
          (.inl port : RadialTileVertexLabel k) = false := by
        exact hside
      simp [radialTileRedSide] at hside'
    exact hbad.elim
  · rw [← hnext] at hside
    cases endSide
    · have hmate : radialTileRedSide
          (.inr (site, true) : RadialTileVertexLabel k) = false := by
        rw [← radialTileRedSide_same_internal site]
        exact hside
      rw [radialTileFace_redNortheast]
      simp [radialTileVertexLabelFlip,
        radialTileLocalRotate, hmate]
    · have hmate : radialTileRedSide
          (.inr (site, false) : RadialTileVertexLabel k) = false := by
        rw [radialTileRedSide_same_internal site]
        exact hside
      rw [radialTileFace_redSouthwest]
      simp [radialTileVertexLabelFlip,
        radialTileLocalRotate, hmate]

/-- Red mates use the same insertion side. Boundary labels are fixed
by the red flip. -/
theorem radialTileRedSide_flip (k : ℕ)
    (label : RadialTileVertexLabel k) :
    radialTileRedSide (radialTileVertexLabelFlip k label) =
      radialTileRedSide label := by
  rcases label with port | ⟨site, side⟩
  · rfl
  · cases side <;>
      simp only [radialTileVertexLabelFlip]
    · exact (radialTileRedSide_same_internal site).symm
    · exact radialTileRedSide_same_internal site

/-- The red flip restricted to the side-zero vertices, fixing every
other vertex. This is an involution, because red mates have the same
insertion side. -/
def radialTileRedFlipOnZero (k : ℕ) :
    Equiv.Perm (RadialTileVertexLabel k) where
  toFun label :=
    if radialTileRedSide label = true then
      label else radialTileVertexLabelFlip k label
  invFun label :=
    if radialTileRedSide label = true then
      label else radialTileVertexLabelFlip k label
  left_inv := by
    intro label
    by_cases hside : radialTileRedSide label = true
    · simp [hside]
    · have hmate : radialTileRedSide
          (radialTileVertexLabelFlip k label) ≠ true := by
        rw [radialTileRedSide_flip]
        exact hside
      simpa only [ite_eq_right hside, ite_eq_right hmate] using
        radialTileVertexLabelFlip_involutive k label
  right_inv := by
    intro label
    by_cases hside : radialTileRedSide label = true
    · simp [hside]
    · have hmate : radialTileRedSide
          (radialTileVertexLabelFlip k label) ≠ true := by
        rw [radialTileRedSide_flip]
        exact hside
      simpa only [ite_eq_right hside, ite_eq_right hmate] using
        radialTileVertexLabelFlip_involutive k label

/-- The first-return permutation on outgoing blue darts, expressed
on their vertex labels: follow a blue edge, then cross the red edge
when the successor's red insertion lies on side zero. -/
noncomputable def radialTileOutBlueReturn (k : ℕ) (hk : 0 < k) :
    Equiv.Perm (RadialTileVertexLabel k) :=
  (radialTileBlueNextLabel k hk).trans
    (radialTileRedFlipOnZero k)

theorem radialTileOutBlueReturn_apply
    (k : ℕ) (hk : 0 < k)
    (label : RadialTileVertexLabel k) :
    radialTileOutBlueReturn k hk label =
      if radialTileRedSide
          (radialTileBlueNextLabel k hk label) = true then
        radialTileBlueNextLabel k hk label
      else radialTileVertexLabelFlip k
        (radialTileBlueNextLabel k hk label) := rfl

/-- One application of the outgoing return permutation stays on the
same full-tile face. Its physical walk uses one or two face steps,
according to the successor's insertion side. -/
theorem radialTileFace_blueOut_sameCycle_return
    (k : ℕ) (hk : 0 < k)
    (label : RadialTileVertexLabel k) :
    (radialTileFacePermutation k hk).SameCycle
      (.inl (label, 0))
      (.inl (radialTileOutBlueReturn k hk label, 0)) := by
  by_cases hside : radialTileRedSide
      (radialTileBlueNextLabel k hk label) = true
  · rw [radialTileOutBlueReturn_apply, ite_eq_left hside]
    have hnext := (Equiv.Perm.sameCycle_apply_right
      (f := radialTileFacePermutation k hk)
      (x := (Sum.inl (label, 0) : RadialTileDart k))
      (y := (Sum.inl (label, 0) : RadialTileDart k))).mpr
      (Equiv.Perm.SameCycle.refl _ _)
    rwa [radialTileFace_blueOut_return_one k hk label hside] at hnext
  · have hzero : radialTileRedSide
        (radialTileBlueNextLabel k hk label) = false := by
      cases hb : radialTileRedSide
          (radialTileBlueNextLabel k hk label) <;>
        simp_all
    rw [radialTileOutBlueReturn_apply, ite_eq_right hside]
    have hnext := (Equiv.Perm.sameCycle_pow_right
      (f := radialTileFacePermutation k hk)
      (x := (Sum.inl (label, 0) : RadialTileDart k))
      (y := (Sum.inl (label, 0) : RadialTileDart k))
      (n := 2)).mpr (Equiv.Perm.SameCycle.refl _ _)
    rwa [radialTileFace_blueOut_return_two k hk label hzero] at hnext

/-- On the incoming side, the red flip is taken at side-one
vertices. It is the full red flip after the side-zero flip. -/
def radialTileRedFlipOnOne (k : ℕ) :
    Equiv.Perm (RadialTileVertexLabel k) :=
  (radialTileRedFlipOnZero k).trans
    (radialTileVertexLabelFlip k)

theorem radialTileRedFlipOnOne_apply
    (k : ℕ) (label : RadialTileVertexLabel k) :
    radialTileRedFlipOnOne k label =
      if radialTileRedSide label = true then
        radialTileVertexLabelFlip k label else label := by
  by_cases hside : radialTileRedSide label = true
  · simp [radialTileRedFlipOnOne,
      radialTileRedFlipOnZero, hside]
  · simpa [radialTileRedFlipOnOne,
      radialTileRedFlipOnZero, hside] using
        radialTileVertexLabelFlip_involutive k label

/-- First-return permutation on incoming blue darts. The blue edge
is traversed against its chosen orientation, then a side-one red
edge is crossed if present. Boundary ports are fixed by the red flip;
their physical face walk takes a detour through the leaf. -/
noncomputable def radialTileInBlueReturn (k : ℕ) (hk : 0 < k) :
    Equiv.Perm (RadialTileVertexLabel k) :=
  (radialTileBlueNextLabel k hk).symm.trans
    (radialTileRedFlipOnOne k)

theorem radialTileInBlueReturn_apply
    (k : ℕ) (hk : 0 < k)
    (label : RadialTileVertexLabel k) :
    radialTileInBlueReturn k hk label =
      if radialTileRedSide
          ((radialTileBlueNextLabel k hk).symm label) = true then
        radialTileVertexLabelFlip k
          ((radialTileBlueNextLabel k hk).symm label)
      else (radialTileBlueNextLabel k hk).symm label := by
  exact radialTileRedFlipOnOne_apply k _

/-- One application of the incoming return permutation stays on the
same full-tile face. The physical walk has one, two, or three face
steps; the third case occurs at a boundary leaf. -/
theorem radialTileFace_blueIn_sameCycle_return
    (k : ℕ) (hk : 0 < k)
    (label : RadialTileVertexLabel k) :
    (radialTileFacePermutation k hk).SameCycle
      (.inl (label, 1))
      (.inl (radialTileInBlueReturn k hk label, 1)) := by
  let prev := (radialTileBlueNextLabel k hk).symm label
  have hprev : prev =
      (radialTileBlueNextLabel k hk).symm label := rfl
  by_cases hside : radialTileRedSide prev = true
  · rw [radialTileInBlueReturn_apply, ← hprev, ite_eq_left hside]
    have hfirst := radialTileFace_sameCycle_next k hk
      (.inl (label, 1))
    rw [radialTileFace_blueIn] at hfirst
    have hfirst' :
        (radialTileFacePermutation k hk).SameCycle
          (.inl (label, 1)) (.inl (prev, 2)) := by
      simpa [prev, radialTileLocalRotate, hside] using hfirst
    rcases prev with port | ⟨site, endSide⟩
    · have hred := radialTileFace_sameCycle_next k hk
        (.inl (.inl port, 2))
      have hleaf := radialTileFace_sameCycle_next k hk
        (.inr port)
      rw [radialTileFace_boundaryRed] at hred
      rw [radialTileFace_leaf] at hleaf
      simpa [radialTileVertexLabelFlip] using
        hfirst'.trans (hred.trans hleaf)
    · cases endSide
      · have hmate : radialTileRedSide
            (.inr (site, true) : RadialTileVertexLabel k) = true := by
          rw [← radialTileRedSide_same_internal site]
          exact hside
        have hred := radialTileFace_sameCycle_next k hk
          (.inl (.inr (site, false), 2))
        rw [radialTileFace_redNortheast] at hred
        have hred' :
            (radialTileFacePermutation k hk).SameCycle
              (.inl (.inr (site, false), 2))
              (.inl (.inr (site, true), 1)) := by
          simpa [radialTileLocalRotate, hmate] using hred
        simpa [radialTileVertexLabelFlip] using
          hfirst'.trans hred'
      · have hmate : radialTileRedSide
            (.inr (site, false) : RadialTileVertexLabel k) = true := by
          rw [radialTileRedSide_same_internal site]
          exact hside
        have hred := radialTileFace_sameCycle_next k hk
          (.inl (.inr (site, true), 2))
        rw [radialTileFace_redSouthwest] at hred
        have hred' :
            (radialTileFacePermutation k hk).SameCycle
              (.inl (.inr (site, true), 2))
              (.inl (.inr (site, false), 1)) := by
          simpa [radialTileLocalRotate, hmate] using hred
        simpa [radialTileVertexLabelFlip] using
          hfirst'.trans hred'
  · have hzero : radialTileRedSide prev = false := by
      cases hb : radialTileRedSide prev <;> simp_all
    rw [radialTileInBlueReturn_apply, ← hprev, ite_eq_right hside]
    have hfirst := radialTileFace_sameCycle_next k hk
      (.inl (label, 1))
    rw [radialTileFace_blueIn] at hfirst
    simpa [prev, radialTileLocalRotate, hzero] using hfirst

/-- The outgoing return is the first, not merely some later, visit
to an outgoing blue dart. Side-zero successors have one intervening
red dart; side-one successors have none. -/
theorem radialTileOutBlueReturn_firstReturn
    (k : ℕ) (hk : 0 < k) :
    FirstReturnOnEmbedding
      (radialTileFacePermutation k hk)
      (radialTileOutBlueReturn k hk)
      (fun label : RadialTileVertexLabel k =>
        (Sum.inl (label, 0) : RadialTileDart k)) := by
  intro label
  by_cases hside : radialTileRedSide
      (radialTileBlueNextLabel k hk label) = true
  · refine ⟨1, by decide, ?_, ?_⟩
    · rw [pow_one, radialTileOutBlueReturn_apply, ite_eq_left hside]
      exact radialTileFace_blueOut_return_one k hk label hside
    · intro step hpos hlt other
      omega
  · have hzero : radialTileRedSide
        (radialTileBlueNextLabel k hk label) = false := by
      cases hb : radialTileRedSide
          (radialTileBlueNextLabel k hk label) <;> simp_all
    refine ⟨2, by decide, ?_, ?_⟩
    · rw [radialTileOutBlueReturn_apply, ite_eq_right hside]
      exact radialTileFace_blueOut_return_two k hk label hzero
    · intro step hpos hlt other heq
      have hstep : step = 1 := by omega
      subst step
      rw [pow_one, radialTileFace_blueOut] at heq
      simp [radialTileLocalRotate, hzero] at heq

/-- Two outgoing blue darts lie on the same full-tile face exactly
when their vertex labels lie on the same outgoing return cycle. -/
theorem radialTileFace_blueOut_sameCycle_iff_return
    (k : ℕ) (hk : 0 < k)
    (first second : RadialTileVertexLabel k) :
    (radialTileFacePermutation k hk).SameCycle
      (.inl (first, 0)) (.inl (second, 0)) ↔
    (radialTileOutBlueReturn k hk).SameCycle first second := by
  exact FirstReturnOnEmbedding.sameCycle_iff
    (radialTileFacePermutation k hk)
    (radialTileOutBlueReturn k hk)
    (fun label : RadialTileVertexLabel k =>
      (Sum.inl (label, 0) : RadialTileDart k))
    (by intro first second heq; exact (Prod.mk.inj
      (Sum.inl.inj heq)).1)
    (radialTileOutBlueReturn_firstReturn k hk)
    first second

/-- The incoming return is the first visit to an incoming blue dart.
At a boundary port the intervening darts are its red attachment and
leaf, so the return takes three steps. -/
theorem radialTileInBlueReturn_firstReturn
    (k : ℕ) (hk : 0 < k) :
    FirstReturnOnEmbedding
      (radialTileFacePermutation k hk)
      (radialTileInBlueReturn k hk)
      (fun label : RadialTileVertexLabel k =>
        (Sum.inl (label, 1) : RadialTileDart k)) := by
  intro label
  let prev := (radialTileBlueNextLabel k hk).symm label
  have hprev : prev =
      (radialTileBlueNextLabel k hk).symm label := rfl
  by_cases hside : radialTileRedSide prev = true
  · have hfirst : radialTileFacePermutation k hk (.inl (label, 1)) =
        .inl (prev, 2) := by
      rw [radialTileFace_blueIn]
      simp [prev, radialTileLocalRotate, hside]
    rcases prev with port | ⟨site, endSide⟩
    · refine ⟨3, by decide, ?_, ?_⟩
      · rw [radialTileInBlueReturn_apply, ← hprev, ite_eq_left hside]
        rw [radialTileFace_cube_apply, hfirst,
          radialTileFace_boundaryRed, radialTileFace_leaf]
        rfl
      · intro step hpos hlt other heq
        have hcases : step = 1 ∨ step = 2 := by omega
        rcases hcases with hstep | hstep <;> subst step
        · rw [pow_one, hfirst] at heq
          cases heq
        · rw [radialTileFace_square_apply, hfirst,
            radialTileFace_boundaryRed] at heq
          cases heq
    · cases endSide
      · have hmate : radialTileRedSide
            (.inr (site, true) : RadialTileVertexLabel k) = true := by
          rw [← radialTileRedSide_same_internal site]
          exact hside
        have hsecond : radialTileFacePermutation k hk
            (.inl (.inr (site, false), 2)) =
            .inl (.inr (site, true), 1) := by
          rw [radialTileFace_redNortheast]
          simp [radialTileLocalRotate, hmate]
        refine ⟨2, by decide, ?_, ?_⟩
        · rw [radialTileInBlueReturn_apply, ← hprev, ite_eq_left hside]
          rw [radialTileFace_square_apply, hfirst, hsecond]
          rfl
        · intro step hpos hlt other heq
          have hstep : step = 1 := by omega
          subst step
          rw [pow_one, hfirst] at heq
          cases heq
      · have hmate : radialTileRedSide
            (.inr (site, false) : RadialTileVertexLabel k) = true := by
          rw [radialTileRedSide_same_internal site]
          exact hside
        have hsecond : radialTileFacePermutation k hk
            (.inl (.inr (site, true), 2)) =
            .inl (.inr (site, false), 1) := by
          rw [radialTileFace_redSouthwest]
          simp [radialTileLocalRotate, hmate]
        refine ⟨2, by decide, ?_, ?_⟩
        · rw [radialTileInBlueReturn_apply, ← hprev, ite_eq_left hside]
          rw [radialTileFace_square_apply, hfirst, hsecond]
          rfl
        · intro step hpos hlt other heq
          have hstep : step = 1 := by omega
          subst step
          rw [pow_one, hfirst] at heq
          cases heq
  · have hzero : radialTileRedSide prev = false := by
      cases hb : radialTileRedSide prev <;> simp_all
    refine ⟨1, by decide, ?_, ?_⟩
    · rw [pow_one, radialTileInBlueReturn_apply,
        ← hprev, ite_eq_right hside]
      rw [radialTileFace_blueIn]
      simp [prev, radialTileLocalRotate, hzero]
    · intro step hpos hlt other
      omega

/-- Two incoming blue darts lie on the same full-tile face exactly
when their vertex labels lie on the same incoming return cycle. -/
theorem radialTileFace_blueIn_sameCycle_iff_return
    (k : ℕ) (hk : 0 < k)
    (first second : RadialTileVertexLabel k) :
    (radialTileFacePermutation k hk).SameCycle
      (.inl (first, 1)) (.inl (second, 1)) ↔
    (radialTileInBlueReturn k hk).SameCycle first second := by
  exact FirstReturnOnEmbedding.sameCycle_iff
    (radialTileFacePermutation k hk)
    (radialTileInBlueReturn k hk)
    (fun label : RadialTileVertexLabel k =>
      (Sum.inl (label, 1) : RadialTileDart k))
    (by intro first second heq; exact (Prod.mk.inj
      (Sum.inl.inj heq)).1)
    (radialTileInBlueReturn_firstReturn k hk)
    first second

end Undec.Core.Holant.Problem
