module

public import Undec.Core.Holant.Problem.PlanarPottsRadialProofMapVertexCount
public import Undec.Core.Holant.Problem.PlanarPottsRadialFinalBlueConnected

/-!
# Connectivity of the full radial tile

The blue successor is one cycle on all main vertex labels. Local
rotation connects all three darts at a main vertex, and each boundary
leaf is paired to its main vertex. Red split edges add connections but
are not needed for this connectivity proof. The face count and outer
port order remain separate.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open Undec.Core.Holant.Source.Permutation

/-- One typed full-tile component step: local rotation or edge pairing. -/
def radialTileComponentStep (k : ℕ) (hk : 0 < k)
    (first second : RadialTileDart k) : Prop :=
  radialTileRotation k first = second ∨
    radialTilePairing k hk first = second

private theorem sameCycle_reachable
    {α : Type*} [Finite α] (permutation : Equiv.Perm α)
    (step : α → α → Prop)
    (hstep : ∀ x, step x (permutation x))
    {first second : α}
    (hsame : permutation.SameCycle first second) :
    Relation.EqvGen step first second := by
  obtain ⟨power, hpower⟩ := hsame.exists_nat_pow_eq
  have go : ∀ power : ℕ,
      Relation.EqvGen step first
        ((permutation ^ power) first) := by
    intro count
    induction count with
    | zero => exact Relation.EqvGen.refl first
    | succ count ih =>
        have hnext : Relation.EqvGen step
            ((permutation ^ count) first)
            (permutation ((permutation ^ count) first)) :=
          Relation.EqvGen.rel _ _ (hstep _)
        exact Relation.EqvGen.trans _ _ _ ih (by
          simpa [pow_succ', Equiv.Perm.mul_apply] using hnext)
  simpa only [hpower] using go power

/-- Every main dart is connected to its outgoing blue dart by local
rotation alone. -/
private theorem radialTileMainMode_connected
    (k : ℕ) (hk : 0 < k)
    (label : RadialTileVertexLabel k) (mode : Fin 3) :
    Relation.EqvGen (radialTileComponentStep k hk)
      (.inl (label, 0)) (.inl (label, mode)) := by
  exact sameCycle_reachable (radialTileRotation k)
    (radialTileComponentStep k hk)
    (fun _ => Or.inl rfl)
    (radialTileRotation_sameCycle_main k label mode)

/-- A blue edge and the following local rotation connect adjacent
main vertices in the typed map. -/
private theorem radialTileBlueNext_connected
    (k : ℕ) (hk : 0 < k)
    (label : RadialTileVertexLabel k) :
    Relation.EqvGen (radialTileComponentStep k hk)
      (.inl (label, 0))
      (.inl (radialTileBlueNextLabel k hk label, 0)) := by
  have hpair : radialTileComponentStep k hk
      (.inl (label, 0))
      (.inl (radialTileBlueNextLabel k hk label, 1)) := by
    right
    rfl
  exact Relation.EqvGen.trans _ _ _
    (Relation.EqvGen.rel _ _ hpair)
    (radialTileMainMode_connected k hk
      (radialTileBlueNextLabel k hk label) 1).symm

/-- The blue successor has one orbit on all full-tile main vertices. -/
private theorem radialTileBlueNext_sameCycle
    (k : ℕ) (hk : 0 < k)
    (first second : RadialTileVertexLabel k) :
    (radialTileBlueNextLabel k hk).SameCycle first second := by
  let e := radialTileVertexLabelEquiv k hk
  have hconj (label : RadialTileVertexLabel k) :
      e (radialTileBlueNextLabel k hk label) =
        radialTileFinalPerm k hk (e label) := by
    simp [e, radialTileBlueNextLabel]
  apply (sameCycle_congr e hconj first second).2
  exact sameCycle_of_orbitCount_one
    (radialTileFinalPerm k hk)
    (radialTileSwitchPrefix_orbitCount_one k hk)
    (e first) (e second)

/-- All outgoing blue darts are connected in the full tile. -/
private theorem radialTileMainLabels_connected
    (k : ℕ) (hk : 0 < k)
    (first second : RadialTileVertexLabel k) :
    Relation.EqvGen (radialTileComponentStep k hk)
      (.inl (first, 0)) (.inl (second, 0)) := by
  obtain ⟨power, hpower⟩ :=
    (radialTileBlueNext_sameCycle k hk first second).exists_nat_pow_eq
  have go : ∀ count : ℕ,
      Relation.EqvGen (radialTileComponentStep k hk)
        (.inl (first, 0))
        (.inl ((radialTileBlueNextLabel k hk ^ count) first, 0)) := by
    intro count
    induction count with
    | zero => exact Relation.EqvGen.refl _
    | succ count ih =>
        have hnext := radialTileBlueNext_connected k hk
          ((radialTileBlueNextLabel k hk ^ count) first)
        exact Relation.EqvGen.trans _ _ _ ih (by
          simpa [pow_succ', Equiv.Perm.mul_apply] using hnext)
  simpa only [hpower] using go power

/-- Every typed dart reaches the outgoing blue dart of its main
vertex. A boundary leaf first crosses its red attachment edge. -/
private theorem radialTileDart_to_main
    (k : ℕ) (hk : 0 < k) (dart : RadialTileDart k) :
    ∃ label : RadialTileVertexLabel k,
      Relation.EqvGen (radialTileComponentStep k hk)
        dart (.inl (label, 0)) := by
  rcases dart with ⟨label, mode⟩ | port
  · exact ⟨label,
      (radialTileMainMode_connected k hk label mode).symm⟩
  · refine ⟨.inl port, ?_⟩
    have hpair : radialTileComponentStep k hk
        (.inr port) (.inl (.inl port, 2)) := by
      right
      rfl
    exact Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.rel _ _ hpair)
      (radialTileMainMode_connected k hk (.inl port) 2).symm

/-- The full typed radial tile is connected for every positive width.
The proof uses only blue transitivity, local rotation, and leaf
attachments; red interior edges cannot disconnect it. -/
theorem radialTileTyped_connected
    (k : ℕ) (hk : 0 < k)
    (first second : RadialTileDart k) :
    Relation.EqvGen (radialTileComponentStep k hk)
      first second := by
  obtain ⟨firstLabel, hfirst⟩ :=
    radialTileDart_to_main k hk first
  obtain ⟨secondLabel, hsecond⟩ :=
    radialTileDart_to_main k hk second
  exact Relation.EqvGen.trans _ _ _ hfirst
    (Relation.EqvGen.trans _ _ _
      (radialTileMainLabels_connected k hk
        firstLabel secondLabel) hsecond.symm)

/-- The proof-side numeric full radial tile is connected. This is the
connectedness condition needed alongside the later face count for
its plane certificate. -/
theorem radialTileProofMapCode_connected
    (k : ℕ) (hk : 0 < k) :
    (radialTileProofMapCode k hk).Connected := by
  let code := radialTileProofMapCode k hk
  let e := radialTileDartEquivFin k
  have htransport {first second : RadialTileDart k}
      (hconnected : Relation.EqvGen
        (radialTileComponentStep k hk) first second) :
      Relation.EqvGen code.ComponentStep
        (e first) (e second) := by
    induction hconnected with
    | rel first second hstep =>
        apply Relation.EqvGen.rel
        rcases hstep with hrotation | hpairing
        · left
          rw [show code.rotation (e first) =
              e (radialTileRotation k first) from
            radialTileProofMapCode_rotation_encode k hk first]
          exact congrArg e hrotation
        · right
          rw [show code.pairing (e first) =
              e (radialTilePairing k hk first) from
            radialTileProofMapCode_pairing_encode k hk first]
          exact congrArg e hpairing
    | refl first => exact Relation.EqvGen.refl _
    | symm first second _ ih => exact ih.symm
    | trans first middle second _ _ ihfirst ihsecond =>
        exact Relation.EqvGen.trans _ _ _ ihfirst ihsecond
  intro first second
  apply (code.mem_reachableFrom_iff_eqvGen
    (radialTileProofMapCode_wellFormed k hk)
    first second).2
  have htyped := radialTileTyped_connected k hk
    (e.symm first) (e.symm second)
  have hnumbered := htransport htyped
  have hleft : e (e.symm first) = first := e.apply_symm_apply first
  have hright : e (e.symm second) = second := e.apply_symm_apply second
  rw [hleft, hright] at hnumbered
  exact hnumbered

/-- With the remaining all-width face-orbit count, the checked
pairing, vertex/edge counts and connectivity immediately certify the
full tile as a plane `MapCode`. -/
theorem radialTileProofMapCode_isPlane_of_faceCount
    (k : ℕ) (hk : 0 < k)
    (hfaces : (radialTileProofMapCode k hk).faceCount =
      2 * k * k - 2 * k + 2) :
    (radialTileProofMapCode k hk).IsPlane := by
  let code := radialTileProofMapCode k hk
  refine ⟨radialTileProofMapCode_wellFormed k hk, ?_,
    radialTileProofMapCode_connected k hk, ?_⟩
  · rw [radialTileProofMapCode_dartCount]
    nlinarith
  · have hbound : 2 * k ≤ 2 * k * k := by nlinarith
    have hfaceInt : (code.faceCount : ℤ) =
        2 * (k : ℤ) * (k : ℤ) - 2 * (k : ℤ) + 2 := by
      change ((radialTileProofMapCode k hk).faceCount : ℤ) = _
      rw [hfaces, Nat.cast_add, Nat.cast_sub hbound]
      push_cast
      ring
    rw [MapCode.eulerCharacteristic,
      radialTileProofMapCode_vertexCount,
      radialTileProofMapCode_edgeCount, hfaceInt]
    push_cast
    ring

end Undec.Core.Holant.Problem
