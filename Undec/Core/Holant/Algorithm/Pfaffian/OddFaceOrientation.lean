module

public import Undec.Core.Holant.Algorithm.Pfaffian.FaceRowParity
public import Undec.Core.Holant.Algorithm.Pfaffian.FiniteGraphComponentParity

/-!
# Odd face parities for a row-labelled rotation system

Choose flag zero as the initial direction of every graph edge. A flip
switches which face receives that edge's clockwise contribution. The
resulting face count is required to be odd. For a connected face graph,
this system is solvable exactly when the number of faces and edge rows
have the same parity. A planar graph with an even number of vertices
will meet that parity condition by Euler's formula; this module keeps
that numerical step explicit.

The odd-face property has not yet been connected to the sign of a
Pfaffian matching term.
-/

@[expose] public section

namespace Undec.Core.Holant.Algorithm.Pfaffian

open Undec.Core.Holant.Source
open scoped Classical

noncomputable section

variable {E : Type*} [Fintype E]
variable (system : PermutationSystem (E × Fin 2))

/-- Face count when every edge uses its flag-zero direction. -/
def baseFaceParity (face : FaceOrbit system) : ZMod 2 :=
  ∑ row : E, if rowFaceSource system row = face then 1 else 0

/-- Face count after toggling some edge-row directions. The flag-zero
side contributes `1 + flip`; the flag-one side contributes `flip`. -/
def orientedFaceParity (flip : E → ZMod 2)
    (face : FaceOrbit system) : ZMod 2 :=
  ∑ row : E, (
    (if rowFaceSource system row = face then 1 + flip row else 0) +
      (if rowFaceTarget system row = face then flip row else 0))

/-- Each edge initially contributes once to exactly one face, even if
both of its flags belong to that same face. -/
theorem sum_baseFaceParity :
    ∑ face : FaceOrbit system, baseFaceParity system face =
      (Fintype.card E : ZMod 2) := by
  unfold baseFaceParity
  rw [Finset.sum_comm]
  simp

/-- Flipping edge rows changes face parities by the face/row incidence
map over characteristic two. -/
theorem orientedFaceParity_eq_base_add_incidence
    (flip : E → ZMod 2) (face : FaceOrbit system) :
    orientedFaceParity system flip face =
      baseFaceParity system face +
        edgeParityMap
          (rowFaceSource system) (rowFaceTarget system)
          flip face := by
  change (∑ row : E, (
      (if rowFaceSource system row = face then 1 + flip row else 0) +
        (if rowFaceTarget system row = face then flip row else 0))) =
    (∑ row : E, if rowFaceSource system row = face then 1 else 0) +
      (∑ row : E,
        endpointIncidence (rowFaceSource system)
          (rowFaceTarget system) face row * flip row)
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro row _
  by_cases hsource : rowFaceSource system row = face <;>
    by_cases htarget : rowFaceTarget system row = face <;>
    (simp [endpointIncidence, hsource, htarget,
      CharTwo.add_self_eq_zero] <;>
      (ring_nf; simp [show (2 : ZMod 2) = 0 by decide]))

/-- The target toggle equation that makes every face odd. -/
def oddFaceTarget (face : FaceOrbit system) : ZMod 2 :=
  1 + baseFaceParity system face

/-- The total target parity is the parity of faces plus the parity of
edge rows. -/
theorem sum_oddFaceTarget :
    ∑ face : FaceOrbit system, oddFaceTarget system face =
      ((Fintype.card (FaceOrbit system) + Fintype.card E : ℕ) : ZMod 2) := by
  unfold oddFaceTarget
  rw [Finset.sum_add_distrib, sum_baseFaceParity]
  simp [Nat.cast_add]

/-- Equal parity of face and edge counts makes the odd-face target
compatible with the connected face-incidence equations. -/
theorem sum_oddFaceTarget_eq_zero
    (hparity : Even (Fintype.card (FaceOrbit system) +
      Fintype.card E)) :
    ∑ face : FaceOrbit system, oddFaceTarget system face = 0 := by
  rw [sum_oddFaceTarget]
  exact ZMod.natCast_eq_zero_iff_even.mpr hparity

/-- Under the exact numerical parity condition, a connected
row-labelled rotation system has a direction flip making every face
count odd. -/
theorem exists_oddFaceOrientation
    (hflag : ∀ row flag,
      system.right (row, flag) =
        (row, Equiv.swap 0 1 flag))
    (hconnected : ∀ first second : E × Fin 2,
      system.Connected first second)
    (hparity : Even (Fintype.card (FaceOrbit system) +
      Fintype.card E)) :
    ∃ flip : E → ZMod 2,
      ∀ face : FaceOrbit system,
        orientedFaceParity system flip face = 1 := by
  obtain ⟨flip, hflip⟩ := rowFaceParity_exists system hflag
    hconnected (oddFaceTarget system)
      (sum_oddFaceTarget_eq_zero system hparity)
  refine ⟨flip, ?_⟩
  intro face
  rw [orientedFaceParity_eq_base_add_incidence, hflip]
  change baseFaceParity system face +
    (1 + baseFaceParity system face) = 1
  rw [add_left_comm, CharTwo.add_self_eq_zero]
  simp

/-- On an arbitrary row-labelled rotation system, the odd-face
orientation equations are solvable exactly when their target has zero
sum on every component of the face-adjacency multigraph. This theorem
also covers disconnected systems and isolated face components. -/
theorem exists_oddFaceOrientation_iff_componentParity :
    (∃ flip : E → ZMod 2,
      ∀ face : FaceOrbit system,
        orientedFaceParity system flip face = 1) ↔
      ∀ component : EndpointComponent
        (rowFaceSource system) (rowFaceTarget system),
        ∑ face ∈ Finset.univ.filter (fun face =>
          endpointComponent (rowFaceSource system)
            (rowFaceTarget system) face = component),
          oddFaceTarget system face = 0 := by
  constructor
  · rintro ⟨flip, hflip⟩ component
    have htarget :
        edgeParityMap (rowFaceSource system) (rowFaceTarget system)
          flip = oddFaceTarget system := by
      funext face
      have hface := hflip face
      rw [orientedFaceParity_eq_base_add_incidence] at hface
      change baseFaceParity system face +
        edgeParityMap (rowFaceSource system) (rowFaceTarget system)
          flip face = 1 at hface
      change edgeParityMap (rowFaceSource system) (rowFaceTarget system)
          flip face = 1 + baseFaceParity system face
      have htwice : baseFaceParity system face +
          baseFaceParity system face = 0 := CharTwo.add_self_eq_zero _
      calc
        edgeParityMap (rowFaceSource system) (rowFaceTarget system)
            flip face =
          baseFaceParity system face +
            (baseFaceParity system face +
              edgeParityMap (rowFaceSource system) (rowFaceTarget system)
                flip face) := by
            rw [← add_assoc, htwice, zero_add]
        _ = (baseFaceParity system face +
              edgeParityMap (rowFaceSource system) (rowFaceTarget system)
                flip face) + baseFaceParity system face := by ac_rfl
        _ = 1 + baseFaceParity system face := by rw [hface]
    rw [← htarget]
    exact edgeParityMap_componentSum_eq_zero
      (rowFaceSource system) (rowFaceTarget system) flip component
  · intro hsum
    obtain ⟨flip, hflip⟩ :=
      edgeParityMap_surjective_of_componentZeroSum
        (rowFaceSource system) (rowFaceTarget system)
        (oddFaceTarget system) hsum
    refine ⟨flip, ?_⟩
    intro face
    rw [orientedFaceParity_eq_base_add_incidence, hflip]
    change baseFaceParity system face +
      (1 + baseFaceParity system face) = 1
    rw [add_left_comm, CharTwo.add_self_eq_zero]
    simp

end
end Undec.Core.Holant.Algorithm.Pfaffian
