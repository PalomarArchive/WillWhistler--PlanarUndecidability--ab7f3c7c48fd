module

public import Undec.Core.Holant.Bridge.ChallengeVertex
public import Undec.Core.Holant.Core.SuperKoszulPrefix
public import Undec.Core.Holant.Algorithm.Pfaffian.PermutationOrbitParity

/-!
# Prefix-parity potential on the darts of an even flow

Each well-formed side uses every edge exactly once. Thus a dart finds
one row and one port position, whose preceding selected-edge bits
define a potential. On an even edge flow, advancing the vertex
rotation changes this potential by the bit of the crossed edge.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement Undec.Core.Holant.Core
open Undec.Core.Holant.Source.Permutation
open Undec.Core.Holant.Algorithm.Pfaffian
open scoped Classical

/-- Prefix parity at the unique row-port position named by a dart. -/
def dartPrefixPotential (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1)
    (bits : Fin code.edgeCount → ZMod 2) :
    Dart code → ZMod 2
  | (edge, false) =>
      let position := (sidePortEquiv code.left hleft).symm edge
      rowPrefixParity (code.left.get position.1) bits position.2
  | (edge, true) =>
      let position := (sidePortEquiv code.right hright).symm edge
      rowPrefixParity (code.right.get position.1) bits position.2

/-- At a displayed left row-port, the dart potential is its literal
within-row prefix parity. -/
theorem dartPrefixPotential_left_port (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1)
    (bits : Fin code.edgeCount → ZMod 2)
    (row : Fin code.left.length)
    (port : Fin (code.left.get row).ports.length) :
    dartPrefixPotential code hleft hright bits
        ((code.left.get row).ports.get port, false) =
      rowPrefixParity (code.left.get row) bits port := by
  let position : RowPort code.left := ⟨row, port⟩
  have heq : (sidePortEquiv code.left hleft).symm
      ((code.left.get row).ports.get port) = position := by
    exact (sidePortEquiv code.left hleft).symm_apply_apply position
  change rowPrefixParity
    (code.left.get ((sidePortEquiv code.left hleft).symm
      ((code.left.get row).ports.get port)).1) bits
    ((sidePortEquiv code.left hleft).symm
      ((code.left.get row).ports.get port)).2 = _
  rw [heq]

/-- The analogous exact prefix identity on the right shore. -/
theorem dartPrefixPotential_right_port (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1)
    (bits : Fin code.edgeCount → ZMod 2)
    (row : Fin code.right.length)
    (port : Fin (code.right.get row).ports.length) :
    dartPrefixPotential code hleft hright bits
        ((code.right.get row).ports.get port, true) =
      rowPrefixParity (code.right.get row) bits port := by
  let position : RowPort code.right := ⟨row, port⟩
  have heq : (sidePortEquiv code.right hright).symm
      ((code.right.get row).ports.get port) = position := by
    exact (sidePortEquiv code.right hright).symm_apply_apply position
  change rowPrefixParity
    (code.right.get ((sidePortEquiv code.right hright).symm
      ((code.right.get row).ports.get port)).1) bits
    ((sidePortEquiv code.right hright).symm
      ((code.right.get row).ports.get port)).2 = _
  rw [heq]

/-- The vertex rotation is a coboundary for the prefix potential of
an even edge flow. This holds for any rotation matching the rows;
planarity is not used. -/
theorem dartPrefixPotential_rotation (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1)
    (rotation : Equiv.Perm (Dart code))
    (hrotation : RotationMatches code rotation)
    (bits : Fin code.edgeCount → ZMod 2)
    (heven : bits ∈ evenEdgeFlows code)
    (dart : Dart code) :
    dartPrefixPotential code hleft hright bits (rotation dart) =
      dartPrefixPotential code hleft hright bits dart +
        bits dart.1 := by
  rcases dart with ⟨edge, side⟩
  cases side with
  | false =>
      let position := (sidePortEquiv code.left hleft).symm edge
      have hedge :
          (code.left.get position.1).ports.get position.2 = edge := by
        exact (sidePortEquiv code.left hleft).apply_symm_apply edge
      have hrotate := hrotation.1
        (code.left.get position.1)
        (List.get_mem code.left position.1) position.2
      rw [hedge] at hrotate
      rw [hrotate]
      have hnext := dartPrefixPotential_left_port code hleft hright
        bits position.1
        (rowNextIndex (code.left.get position.1) position.2)
      have hcurrent := dartPrefixPotential_left_port code hleft hright
        bits position.1 position.2
      rw [hedge] at hcurrent
      rw [← rowNextIndex_edge, hnext, hcurrent]
      simpa only [hedge] using rowPrefixParity_next_of_evenRow
        (code.left.get position.1) bits position.2
        (heven.1 _ (List.get_mem code.left position.1))
  | true =>
      let position := (sidePortEquiv code.right hright).symm edge
      have hedge :
          (code.right.get position.1).ports.get position.2 = edge := by
        exact (sidePortEquiv code.right hright).apply_symm_apply edge
      have hrotate := hrotation.2
        (code.right.get position.1)
        (List.get_mem code.right position.1) position.2
      rw [hedge] at hrotate
      rw [hrotate]
      have hnext := dartPrefixPotential_right_port code hleft hright
        bits position.1
        (rowNextIndex (code.right.get position.1) position.2)
      have hcurrent := dartPrefixPotential_right_port code hleft hright
        bits position.1 position.2
      rw [hedge] at hcurrent
      rw [← rowNextIndex_edge, hnext, hcurrent]
      simpa only [hedge] using rowPrefixParity_next_of_evenRow
        (code.right.get position.1) bits position.2
        (heven.2 _ (List.get_mem code.right position.1))

/-- A face step crosses an edge and then turns at its opposite vertex.
The potential change at that turn is the edge bit. -/
theorem dartPrefixPotential_faceStep (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1)
    (rotation : Equiv.Perm (Dart code))
    (hrotation : RotationMatches code rotation)
    (bits : Fin code.edgeCount → ZMod 2)
    (heven : bits ∈ evenEdgeFlows code)
    (dart : Dart code) :
    dartPrefixPotential code hleft hright bits
        (facePerm code rotation dart) =
      dartPrefixPotential code hleft hright bits
        (flipDart dart) + bits dart.1 := by
  have h := dartPrefixPotential_rotation code hleft hright
    rotation hrotation bits heven (flipDart dart)
  simpa [facePerm, flipPerm, flipDart] using h

/-- The local expression `potential(d) + potential(flip d) + bit(d)`
has zero sum around each face orbit. This is a finite telescoping
theorem and does not require the face orbit to bound a disk. -/
theorem sum_dartPotentialDerivative_on_face_eq_zero
    (code : RawCode)
    (hleft : ∀ edge : Fin code.edgeCount,
      (sidePorts code.left).count edge = 1)
    (hright : ∀ edge : Fin code.edgeCount,
      (sidePorts code.right).count edge = 1)
    (rotation : Equiv.Perm (Dart code))
    (hrotation : RotationMatches code rotation)
    (bits : Fin code.edgeCount → ZMod 2)
    (heven : bits ∈ evenEdgeFlows code)
    (face : OrbitQuotient (facePerm code rotation)) :
    (∑ dart : Dart code,
      if (⟦dart⟧ : OrbitQuotient (facePerm code rotation)) = face then
        dartPrefixPotential code hleft hright bits dart +
          dartPrefixPotential code hleft hright bits
            (flipDart dart) + bits dart.1
      else 0) = 0 := by
  have hlocal (dart : Dart code) :
      dartPrefixPotential code hleft hright bits dart +
          dartPrefixPotential code hleft hright bits
            (flipDart dart) + bits dart.1 =
        dartPrefixPotential code hleft hright bits dart +
          dartPrefixPotential code hleft hright bits
            (facePerm code rotation dart) := by
    rw [dartPrefixPotential_faceStep code hleft hright
      rotation hrotation bits heven dart]
    ring
  simpa only [hlocal] using
    sum_successorDifference_on_orbit_eq_zero
      (facePerm code rotation) face
      (dartPrefixPotential code hleft hright bits)

end Undec.Core.Holant.Bridge
