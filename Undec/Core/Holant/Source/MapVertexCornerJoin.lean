module

public import Undec.Core.Holant.Source.MapGeneratedComponents
public import Undec.Core.Holant.Source.PermutationSwapOrbit

/-!
# Join two vertex corners without adding a graph edge

The rotation target swap joins two old vertex cycles. When its two
targets are on one face, that face splits, so `V − E + F` is unchanged.
The pairing table and number of darts are literal unchanged. This is
the topological operation needed to identify a local gadget port with
an ambient variable vertex; any later colouring theorem must impose
the corresponding equality of vertex colours.
-/

@[expose] public section

namespace Undec.Core.Holant.Source

namespace MapCode

/-- Exchange the successors of two old darts in the vertex rotation.
No edge or dart is added. The planarity hypotheses are stated in later
theorems rather than built into this raw operation. -/
def joinVertexCorners (code : MapCode)
    (first second : Fin code.dartCount) : MapCode where
  dartCount := code.dartCount
  rotation := fun dart =>
    Equiv.swap (code.rotation first) (code.rotation second)
      (code.rotation dart)
  pairing := code.pairing

/-- A target swap preserves permutation rotation and the unchanged
fixed-point-free pairing. -/
theorem joinVertexCorners_wellFormed
    (code : MapCode) (hwell : code.WellFormed)
    (first second : Fin code.dartCount) :
    (code.joinVertexCorners first second).WellFormed := by
  refine ⟨?_, hwell.2.1, hwell.2.2⟩
  exact (Equiv.swap (code.rotation first)
    (code.rotation second)).bijective.comp hwell.1

@[simp] theorem joinVertexCorners_dartCount
    (code : MapCode) (first second : Fin code.dartCount) :
    (code.joinVertexCorners first second).dartCount =
      code.dartCount := rfl

@[simp] theorem joinVertexCorners_edgeCount
    (code : MapCode) (first second : Fin code.dartCount) :
    (code.joinVertexCorners first second).edgeCount =
      code.edgeCount := rfl

/-- The new vertex permutation is the old one followed by the
displayed transposition of its two successor darts. -/
theorem joinVertexCorners_rotationPermutation
    (code : MapCode) (hwell : code.WellFormed)
    (first second : Fin code.dartCount) :
    (code.joinVertexCorners first second).rotationPermutation
        (code.joinVertexCorners_wellFormed hwell first second) =
      Equiv.swap (code.rotation first) (code.rotation second) *
        code.rotationPermutation hwell := by
  ext dart
  rfl

/-- The same target transposition acts on the face permutation. -/
theorem joinVertexCorners_facePermutation
    (code : MapCode) (hwell : code.WellFormed)
    (first second : Fin code.dartCount) :
    (code.joinVertexCorners first second).facePermutation
        (code.joinVertexCorners_wellFormed hwell first second) =
      Equiv.swap (code.rotation first) (code.rotation second) *
        code.facePermutation hwell := by
  ext dart
  rfl

/-- The neutral component system sees exactly a left-generator target
swap and no change in the edge generator. -/
theorem joinVertexCorners_componentSystem
    (code : MapCode) (hwell : code.WellFormed)
    (first second : Fin code.dartCount) :
    (code.joinVertexCorners first second).componentPermutationSystem
        (code.joinVertexCorners_wellFormed hwell first second) =
      (code.componentPermutationSystem hwell).swapLeft
        (code.rotation first) (code.rotation second) := by
  ext dart <;> rfl

/-- Distinct old vertex cycles become one vertex cycle, decreasing
the vertex count by one. -/
theorem joinVertexCorners_vertexCount_add_one
    (code : MapCode) (hwell : code.WellFormed)
    (first second : Fin code.dartCount)
    (hseparate : ¬(code.rotationPermutation hwell).SameCycle
      first second) :
    (code.joinVertexCorners first second).vertexCount + 1 =
      code.vertexCount := by
  let rotation := code.rotationPermutation hwell
  have hfirst : rotation.SameCycle first (rotation first) :=
    (Equiv.Perm.sameCycle_apply_right).mpr
      (Equiv.Perm.SameCycle.refl rotation first)
  have hsecond : rotation.SameCycle second (rotation second) :=
    (Equiv.Perm.sameCycle_apply_right).mpr
      (Equiv.Perm.SameCycle.refl rotation second)
  have hseparateNext :
      ¬rotation.SameCycle (rotation first) (rotation second) := by
    intro hsame
    exact hseparate ((hfirst.trans hsame).trans hsecond.symm)
  rw [(code.joinVertexCorners first second).vertexCount_eq_orbitCount
    (code.joinVertexCorners_wellFormed hwell first second),
    code.vertexCount_eq_orbitCount hwell,
    code.joinVertexCorners_rotationPermutation hwell first second]
  exact Permutation.orbitCount_swap_mul_of_not_sameCycle
    hseparateNext

/-- Two distinct successor darts on one old face split it into two
faces, increasing the face count by one. -/
theorem joinVertexCorners_faceCount
    (code : MapCode) (hwell : code.WellFormed)
    (first second : Fin code.dartCount)
    (hdistinct : code.rotation first ≠ code.rotation second)
    (hsame : (code.facePermutation hwell).SameCycle
      (code.rotation first) (code.rotation second)) :
    (code.joinVertexCorners first second).faceCount =
      code.faceCount + 1 := by
  rw [(code.joinVertexCorners first second).faceCount_eq_orbitCount
    (code.joinVertexCorners_wellFormed hwell first second),
    code.faceCount_eq_orbitCount hwell,
    code.joinVertexCorners_facePermutation hwell first second]
  exact Permutation.orbitCount_swap_mul_of_sameCycle
    hdistinct hsame

/-- Under the distinct-vertex and same-face hypotheses, the exact
Euler characteristic is preserved. -/
theorem joinVertexCorners_eulerCharacteristic
    (code : MapCode) (hwell : code.WellFormed)
    (first second : Fin code.dartCount)
    (hseparate : ¬(code.rotationPermutation hwell).SameCycle
      first second)
    (hsame : (code.facePermutation hwell).SameCycle
      (code.rotation first) (code.rotation second)) :
    (code.joinVertexCorners first second).eulerCharacteristic =
      code.eulerCharacteristic := by
  have hdistinct : code.rotation first ≠ code.rotation second := by
    intro heq
    have hpoints : first = second := hwell.1.1 heq
    subst second
    exact hseparate (Equiv.Perm.SameCycle.refl _ first)
  have hv := code.joinVertexCorners_vertexCount_add_one
    hwell first second hseparate
  have hf := code.joinVertexCorners_faceCount
    hwell first second hdistinct hsame
  simp only [eulerCharacteristic, joinVertexCorners_edgeCount]
  omega

/-- Joining distinct old vertex cycles cannot disconnect a connected
map: the two changed successor darts are in one new rotation cycle,
and the bridge presentation transports every old component path. -/
theorem joinVertexCorners_connected
    (code : MapCode) (hwell : code.WellFormed)
    (hconnected : code.Connected)
    (first second : Fin code.dartCount)
    (hseparate : ¬(code.rotationPermutation hwell).SameCycle
      first second) :
    (code.joinVertexCorners first second).Connected := by
  let firstNext := code.rotation first
  let secondNext := code.rotation second
  let system := code.componentPermutationSystem hwell
  let joined := system.swapLeft firstNext secondNext
  have hfirst : system.left.SameCycle first firstNext :=
    (Equiv.Perm.sameCycle_apply_right).mpr
      (Equiv.Perm.SameCycle.refl system.left first)
  have hsecond : system.left.SameCycle second secondNext :=
    (Equiv.Perm.sameCycle_apply_right).mpr
      (Equiv.Perm.SameCycle.refl system.left second)
  have hseparateNext :
      ¬system.left.SameCycle firstNext secondNext := by
    intro hsame
    exact hseparate ((hfirst.trans hsame).trans hsecond.symm)
  have hjoined : joined.Connected firstNext secondNext :=
    joined.connected_of_left_sameCycle
      (Permutation.sameCycle_swap_mul_of_not_sameCycle
        hseparateNext)
  have holdSelected : system.Connected firstNext secondNext := by
    exact (code.mem_reachableFrom_iff_eqvGen hwell
      firstNext secondNext).1
        (hconnected firstNext secondNext)
  intro source target
  have holdPath : system.Connected source target := by
    exact (code.mem_reachableFrom_iff_eqvGen hwell
      source target).1 (hconnected source target)
  have hbridgeOld :=
    (FiniteRelation.eqvGen_bridge_iff_of_related
      system.Step firstNext secondNext holdSelected
      source target).2 holdPath
  have hbridgeNew :=
    (system.eqvGen_bridge_swapLeft_iff
      firstNext secondNext source target).1 hbridgeOld
  have hnewPath : joined.Connected source target :=
    (FiniteRelation.eqvGen_bridge_iff_of_related
      joined.Step firstNext secondNext hjoined
      source target).1 hbridgeNew
  apply ((code.joinVertexCorners first second).mem_reachableFrom_iff_eqvGen
    (code.joinVertexCorners_wellFormed hwell first second)
    source target).2
  change ((code.joinVertexCorners first second).componentPermutationSystem
    (code.joinVertexCorners_wellFormed hwell first second)).Connected
      source target
  rw [code.joinVertexCorners_componentSystem hwell
    first second]
  exact hnewPath

/-- Same-face identification of distinct vertices preserves the
certified connected plane-map property. -/
theorem joinVertexCorners_isPlane
    (code : MapCode) (hplane : code.IsPlane)
    (first second : Fin code.dartCount)
    (hseparate : ¬(code.rotationPermutation hplane.1).SameCycle
      first second)
    (hsame : (code.facePermutation hplane.1).SameCycle
      (code.rotation first) (code.rotation second)) :
    (code.joinVertexCorners first second).IsPlane := by
  refine ⟨code.joinVertexCorners_wellFormed hplane.1 first second,
    hplane.2.1,
    code.joinVertexCorners_connected hplane.1 hplane.2.2.1
      first second hseparate, ?_⟩
  rw [code.joinVertexCorners_eulerCharacteristic
    hplane.1 first second hseparate hsame]
  exact hplane.2.2.2

end MapCode

end Undec.Core.Holant.Source
