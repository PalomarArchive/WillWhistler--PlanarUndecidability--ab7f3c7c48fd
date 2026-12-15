module

public import Undec.Core.Holant.Bridge.ChallengeOrbit
public import Undec.Core.Holant.Source.MapComponentReachability
/-!
# Component count comparison for challenge and integrated map codes

The challenge allows both rotation directions and the edge flip as one-step
moves. The integrated map uses forward rotation and pairing with bounded
reachability. A finite permutation makes reverse rotation reachable by
forward steps; the two component predicates and least-dart counts coincide.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge
open Undec.Core.Holant.Statement
open Undec.Core.Holant.Source

private theorem mapStep_dartEquiv (code : RawCode)
    (rotation : Equiv.Perm (Dart code)) (x y : Dart code) :
    (toMapCode code rotation).ComponentStep
      (dartEquiv code x) (dartEquiv code y) ↔
      rotation x = y ∨ flipDart x = y := by
  unfold MapCode.ComponentStep
  rw [toMapCode_rotation_dart, toMapCode_pairing_dart]
  constructor
  · rintro (hr | hf)
    · exact Or.inl ((dartEquiv code).injective hr)
    · exact Or.inr ((dartEquiv code).injective hf)
  · rintro (hr | hf)
    · exact Or.inl (congrArg (dartEquiv code) hr)
    · exact Or.inr (congrArg (dartEquiv code) hf)


private theorem sameComponent_mapReachable (code : RawCode)
    (rotation : Equiv.Perm (Dart code)) (x y : Dart code) :
    SameComponent code rotation x y ↔
      dartEquiv code y ∈
        (toMapCode code rotation).reachableFrom (dartEquiv code x) := by
  let m := toMapCode code rotation
  have hwell := toMapCode_wellFormed code rotation
  have hreach : dartEquiv code y ∈ m.reachableFrom (dartEquiv code x) ↔
      Relation.ReflTransGen m.ComponentStep (dartEquiv code x) (dartEquiv code y) :=
    m.mem_reachableFrom_iff_reflTransGen _ _
  have hforward : ∀ a b : Dart code,
      SameComponent code rotation a b →
      Relation.ReflTransGen m.ComponentStep
        (dartEquiv code a) (dartEquiv code b) := by
    intro a b h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail mid last _ hstep ih =>
      have hstepMap : Relation.ReflTransGen m.ComponentStep
          (dartEquiv code mid) (dartEquiv code last) := by
        rcases hstep with hrot | hrev | hflip
        · exact Relation.ReflTransGen.single
            ((mapStep_dartEquiv code rotation mid last).2
              (Or.inl hrot.symm))
        · have hback : m.ComponentStep
              (dartEquiv code last) (dartEquiv code mid) :=
            (mapStep_dartEquiv code rotation last mid).2
              (Or.inl (by simp [hrev]))
          exact m.reverse_componentStep_reflTransGen hwell hback
        · exact Relation.ReflTransGen.single
            ((mapStep_dartEquiv code rotation mid last).2
              (Or.inr hflip.symm))
      exact ih.trans hstepMap
  constructor
  · intro h
    exact hreach.mpr (hforward x y h)
  · intro h
    have hwalk : Relation.ReflTransGen m.ComponentStep
      (dartEquiv code x) (dartEquiv code y) := hreach.mp h
    have hclaim : ∀ a b : Fin m.dartCount,
        Relation.ReflTransGen m.ComponentStep a b →
        SameComponent code rotation
          ((dartEquiv code).symm a) ((dartEquiv code).symm b) := by
      intro a b hab
      induction hab with
      | refl => exact Relation.ReflTransGen.refl
      | @tail mid last _ hstep ih =>
        apply Relation.ReflTransGen.tail ih
        obtain ⟨u, rfl⟩ := (dartEquiv code).surjective mid
        obtain ⟨v, rfl⟩ := (dartEquiv code).surjective last
        rcases (mapStep_dartEquiv code rotation u v).1 hstep with hr | hf
        · simp only [Equiv.symm_apply_apply]
          exact Or.inl hr.symm
        · simp only [Equiv.symm_apply_apply]
          exact Or.inr (Or.inr hf.symm)
    simpa using hclaim _ _ hwalk

private theorem isComponentMinimum_dartEquiv (code : RawCode)
    (rotation : Equiv.Perm (Dart code)) (dart : Dart code) :
    (toMapCode code rotation).IsComponentMinimum (dartEquiv code dart) ↔
      ∀ target : Dart code,
        SameComponent code rotation dart target →
          dartRank dart ≤ dartRank target := by
  unfold MapCode.IsComponentMinimum
  constructor
  · intro h target hsame
    have hreach := (sameComponent_mapReachable code rotation dart target).1 hsame
    have hle := h (dartEquiv code target) hreach
    simpa only [Fin.le_def, dartEquiv_rank] using hle
  · intro h target hreach
    obtain ⟨y, rfl⟩ := (dartEquiv code).surjective target
    apply Fin.le_def.mpr
    rw [dartEquiv_rank, dartEquiv_rank]
    exact h y ((sameComponent_mapReachable code rotation dart y).2 hreach)

/-- The challenge's number of edge-containing components is the integrated
map's number of components, including the empty map. -/
theorem toMapCode_componentCount (code : RawCode)
    (rotation : Equiv.Perm (Dart code)) :
    (toMapCode code rotation).componentCount =
      componentCount code rotation := by
  classical
  unfold MapCode.componentCount componentCount
  symm
  apply Finset.card_bij (fun dart _ => dartEquiv code dart)
  · intro dart hdart
    apply (Finset.mem_filter
      (p := (toMapCode code rotation).IsComponentMinimum)
      (s := Finset.univ) (a := dartEquiv code dart)).2
    refine ⟨Finset.mem_univ _, ?_⟩
    apply (isComponentMinimum_dartEquiv code rotation dart).2
    exact (Finset.mem_filter.mp hdart).2
  · intro a _ b _ heq
    exact (dartEquiv code).injective heq
  · intro target htarget
    refine ⟨(dartEquiv code).symm target, ?_, ?_⟩
    · apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      apply (isComponentMinimum_dartEquiv code rotation _).1
      have htargetMin := ((Finset.mem_filter
        (p := (toMapCode code rotation).IsComponentMinimum)
        (s := Finset.univ) (a := target)).1 htarget).2
      simpa using htargetMin
    · simp

/-- The all-component Euler equation after the already-proved dart,
face, edge, and component translations. -/
theorem isPlane_iff_transportedEuler (code : RawCode) :
    code.IsPlane ↔
      ∃ rotation : Equiv.Perm (Dart code),
        RotationMatches code rotation ∧
        (activeVertexCount code : ℤ) -
          ((toMapCode code rotation).edgeCount : ℤ) +
          ((toMapCode code rotation).faceCount : ℤ) =
          2 * ((toMapCode code rotation).componentCount : ℤ) := by
  unfold RawCode.IsPlane
  simp only [toMapCode_edgeCount, toMapCode_faceCount,
    toMapCode_componentCount]

/-- Once rotation orbits are identified with nonempty input rows, the
challenge's all-instance plane predicate is exactly integrated map planarity. -/
theorem isPlane_iff_exists_mapIsPlanar_of_vertexCount
    (code : RawCode)
    (hvertex : ∀ rotation : Equiv.Perm (Dart code),
      RotationMatches code rotation →
      (toMapCode code rotation).vertexCount = activeVertexCount code) :
    code.IsPlane ↔
      ∃ rotation : Equiv.Perm (Dart code),
        RotationMatches code rotation ∧
        (toMapCode code rotation).IsPlanar := by
  rw [isPlane_iff_transportedEuler]
  constructor
  · rintro ⟨rotation, hrotation, heuler⟩
    refine ⟨rotation, hrotation, ?_⟩
    unfold MapCode.IsPlanar MapCode.HasTotalGenus
    refine ⟨toMapCode_wellFormed code rotation, ?_⟩
    unfold MapCode.eulerCharacteristic
    rw [hvertex rotation hrotation]
    omega
  · rintro ⟨rotation, hrotation, hplane⟩
    refine ⟨rotation, hrotation, ?_⟩
    rcases hplane with ⟨_, heuler⟩
    unfold MapCode.eulerCharacteristic at heuler
    rw [hvertex rotation hrotation] at heuler
    omega

private theorem rows0_inactive (rows : List (Row 0)) :
    rows.filter (fun row => !row.ports.isEmpty) = [] := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
      have hports : row.ports = [] := by
        cases h : row.ports with
        | nil => rfl
        | cons edge tail => exact Fin.elim0 edge
      simp [hports, ih]

/-- Isolated nullary vertices do not change planarity; a zero-edge input is plane. -/
theorem zeroEdge_isPlane (left right : List (Row 0)) :
    (RawCode.mk 0 left right).IsPlane := by
  refine ⟨Equiv.refl _, ?_, ?_⟩
  · constructor
    · intro row _ i
      exact Fin.elim0 (row.ports.get i)
    · intro row _ i
      exact Fin.elim0 (row.ports.get i)
  · simp [activeVertexCount, rows0_inactive, orbitCount, componentCount]

end Undec.Core.Holant.Bridge
