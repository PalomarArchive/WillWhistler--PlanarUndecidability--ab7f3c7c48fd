module

public import Undec.Core.Holant.Source.CanonicalMapPermutations
public import Undec.Core.Holant.Source.PairingParity
public import Undec.Core.Holant.Source.Substitution.RotationSplice
public import Undec.Core.Holant.Source.Substitution.Components
public import Undec.Core.Holant.Diagram.CodeGlue

/-!
# Euler counts under boundary pair gluing

Gluing two distinct boundary flags deletes exactly two flags. The canonical
map therefore loses one edge. Its vertex permutation is the old canonical
rotation with the selected flags bypassed; the exact orbit loss handles
boundary cycles of every size.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.ShapeCode

open Undec.Core.Holant.Diagram

/-- Closing a boundary pair reduces the canonical edge count by one. -/
theorem gluePair_edgeCount_add_one
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (first second : Fin code.boundaryCount)
    (hdistinct : first ≠ second) :
    (canonicalMap
      (code.gluePair hwellFormed first second hdistinct)
      (code.gluePair_wellFormed
        hwellFormed first second hdistinct)).edgeCount + 1 =
      (canonicalMap code hwellFormed).edgeCount := by
  obtain ⟨edgeCount, hflags⟩ := flagCount_even code hwellFormed
  have hflagDistinct :=
    code.selectedBoundaryFlags_ne hwellFormed first second hdistinct
  have hvalues :
      (code.boundaryFlag first).val ≠
        (code.boundaryFlag second).val := by
    intro heq
    exact hflagDistinct (Fin.ext heq)
  have hfirstBound := (code.boundaryFlag first).isLt
  have hsecondBound := (code.boundaryFlag second).isLt
  have hflagCount : 2 ≤ code.flagCount := by omega
  change (code.flagCount - 2) / 2 + 1 = code.flagCount / 2
  omega

/-- Canonical vertex cycles after gluing are exactly the old rotation
cycles with the selected boundary flags bypassed. -/
theorem gluePair_vertexCount_eq_erasedOrbitCount
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (first second : Fin code.boundaryCount)
    (hdistinct : first ≠ second) :
    (canonicalMap
      (code.gluePair hwellFormed first second hdistinct)
      (code.gluePair_wellFormed
        hwellFormed first second hdistinct)).vertexCount =
      Permutation.orbitCount
        (Permutation.erasePair
          (canonicalRotation code hwellFormed)
          (code.boundaryFlag first)
          (code.boundaryFlag second)
          (code.selectedBoundaryFlags_ne
            hwellFormed first second hdistinct)) := by
  rw [canonicalMap_vertexCount_eq_canonicalRotation_orbitCount]
  exact
    (Permutation.orbitCount_conj_equiv
      (code.survivingFlagEquiv hwellFormed
        first second hdistinct)
      (fun survivor =>
        (gluePair_rotation_intertwines_erasePair
          code hwellFormed first second
          hdistinct survivor).symm)).symm

/-- The exact canonical vertex-orbit loss is the sum of the two
sequential deletion losses. In particular, it also covers a boundary
cycle consisting of only the selected flags. -/
theorem gluePair_vertexCount_add_losses
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (first second : Fin code.boundaryCount)
    (hdistinct : first ≠ second) :
    (canonicalMap
      (code.gluePair hwellFormed first second hdistinct)
      (code.gluePair_wellFormed
        hwellFormed first second hdistinct)).vertexCount +
      Permutation.erasedOrbitLoss
        (Permutation.erasePoint
          (canonicalRotation code hwellFormed)
          (code.boundaryFlag first))
        (Permutation.secondAfterFirst
          (code.selectedBoundaryFlags_ne
            hwellFormed first second hdistinct)) +
      Permutation.erasedOrbitLoss
        (canonicalRotation code hwellFormed)
        (code.boundaryFlag first) =
      (canonicalMap code hwellFormed).vertexCount := by
  rw [gluePair_vertexCount_eq_erasedOrbitCount,
    canonicalMap_vertexCount_eq_canonicalRotation_orbitCount]
  exact Permutation.orbitCount_erasePair_add_losses
    (canonicalRotation code hwellFormed)
    (code.boundaryFlag first)
    (code.boundaryFlag second)
    (code.selectedBoundaryFlags_ne
      hwellFormed first second hdistinct)

/-- The number of canonical vertex orbits removed by bypassing the two
selected boundary flags. -/
noncomputable def gluePairVertexLoss
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (first second : Fin code.boundaryCount)
    (hdistinct : first ≠ second) : ℕ :=
  Permutation.erasedOrbitLoss
      (Permutation.erasePoint
        (canonicalRotation code hwellFormed)
        (code.boundaryFlag first))
      (Permutation.secondAfterFirst
        (code.selectedBoundaryFlags_ne
          hwellFormed first second hdistinct)) +
    Permutation.erasedOrbitLoss
      (canonicalRotation code hwellFormed)
      (code.boundaryFlag first)

/-- Exact Euler balance for arbitrary pair gluing. The component splice
delta records merges and splits; the face counts retain the part of the
topological calculation that depends on the port configuration. -/
theorem gluePair_componentEulerMeasure_face_balance
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (first second : Fin code.boundaryCount)
    (hdistinct : first ≠ second) :
    let original := canonicalMap code hwellFormed
    let glued := canonicalMap
      (code.gluePair hwellFormed first second hdistinct)
      (code.gluePair_wellFormed
        hwellFormed first second hdistinct)
    glued.componentEulerMeasure + (glued.faceCount : ℤ) + 5 =
      original.componentEulerMeasure + (original.faceCount : ℤ) +
        2 * componentSpliceDelta
          code hwellFormed first second +
        (gluePairVertexLoss
          code hwellFormed first second hdistinct : ℤ) := by
  let original := canonicalMap code hwellFormed
  let glued := canonicalMap
    (code.gluePair hwellFormed first second hdistinct)
    (code.gluePair_wellFormed
      hwellFormed first second hdistinct)
  have hcomponents :
      (glued.componentCount : ℤ) + 2 =
        (original.componentCount : ℤ) +
          componentSpliceDelta code hwellFormed first second :=
    gluePair_componentCount_add_two
      code hwellFormed first second hdistinct
  have hverticesNat :
      glued.vertexCount +
        gluePairVertexLoss code hwellFormed
          first second hdistinct = original.vertexCount := by
    simpa only [gluePairVertexLoss, Nat.add_assoc] using
      gluePair_vertexCount_add_losses
        code hwellFormed first second hdistinct
  have hvertices :
      (glued.vertexCount : ℤ) +
        (gluePairVertexLoss
          code hwellFormed first second hdistinct : ℤ) =
        (original.vertexCount : ℤ) := by
    exact_mod_cast hverticesNat
  have hedgesNat :
      glued.edgeCount + 1 = original.edgeCount :=
    gluePair_edgeCount_add_one
      code hwellFormed first second hdistinct
  have hedges :
      (glued.edgeCount : ℤ) + 1 =
        (original.edgeCount : ℤ) := by
    exact_mod_cast hedgesNat
  change
    glued.componentEulerMeasure + (glued.faceCount : ℤ) + 5 =
      original.componentEulerMeasure + (original.faceCount : ℤ) +
        2 * componentSpliceDelta
          code hwellFormed first second +
        (gluePairVertexLoss
          code hwellFormed first second hdistinct : ℤ)
  simp only [MapCode.componentEulerMeasure,
    MapCode.eulerCharacteristic]
  omega

/-- For a planar input, the exact face-count equation characterizes when
an arbitrary pair glue remains planar. This does not assert that the
equation holds for every choice of two ports. -/
theorem gluePair_hasTotalGenus_zero_iff_face_balance
    (code : ShapeCode) (hwellFormed : code.WellFormed)
    (first second : Fin code.boundaryCount)
    (hdistinct : first ≠ second)
    (hplane : (canonicalMap code hwellFormed).HasTotalGenus 0) :
    (canonicalMap
      (code.gluePair hwellFormed first second hdistinct)
      (code.gluePair_wellFormed
        hwellFormed first second hdistinct)).HasTotalGenus 0 ↔
      ((canonicalMap
        (code.gluePair hwellFormed first second hdistinct)
        (code.gluePair_wellFormed
          hwellFormed first second hdistinct)).faceCount : ℤ) + 5 =
        ((canonicalMap code hwellFormed).faceCount : ℤ) +
          2 * componentSpliceDelta
            code hwellFormed first second +
          (gluePairVertexLoss
            code hwellFormed first second hdistinct : ℤ) := by
  let original := canonicalMap code hwellFormed
  let glued := canonicalMap
    (code.gluePair hwellFormed first second hdistinct)
    (code.gluePair_wellFormed
      hwellFormed first second hdistinct)
  have hbalance :=
    gluePair_componentEulerMeasure_face_balance
      code hwellFormed first second hdistinct
  have hinputZero : original.componentEulerMeasure = 0 := by
    exact (MapCode.hasTotalGenus_iff_componentEulerMeasure
      original 0).mp hplane |>.2
  change glued.HasTotalGenus 0 ↔
    (glued.faceCount : ℤ) + 5 =
      (original.faceCount : ℤ) +
        2 * componentSpliceDelta
          code hwellFormed first second +
        (gluePairVertexLoss
          code hwellFormed first second hdistinct : ℤ)
  change glued.componentEulerMeasure + (glued.faceCount : ℤ) + 5 =
    original.componentEulerMeasure + (original.faceCount : ℤ) +
      2 * componentSpliceDelta
        code hwellFormed first second +
      (gluePairVertexLoss
        code hwellFormed first second hdistinct : ℤ) at hbalance
  constructor
  · intro hglued
    have hzero : glued.componentEulerMeasure = 0 := by
      exact (MapCode.hasTotalGenus_iff_componentEulerMeasure
        glued 0).mp hglued |>.2
    omega
  · intro hfaces
    apply (MapCode.hasTotalGenus_iff_componentEulerMeasure
      glued 0).mpr
    constructor
    · exact canonicalMap_wellFormed
        (code.gluePair hwellFormed first second hdistinct)
        (code.gluePair_wellFormed
          hwellFormed first second hdistinct)
    · change glued.componentEulerMeasure = 0
      omega

end Undec.Core.Holant.Source.ShapeCode
