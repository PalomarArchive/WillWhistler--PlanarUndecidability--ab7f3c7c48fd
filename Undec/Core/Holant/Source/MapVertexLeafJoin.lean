module

public import Undec.Core.Holant.Source.MapVertexCornerJoin

/-!
# Identifying two leaf vertices in a numbered map

A vertex join at two distinct rotation-fixed darts replaces their
fixed points by one rotation two-cycle. Every other rotation entry and
the entire edge pairing stay unchanged. This is the table operation
used when two boundary leaves of radial tiles are identified.
-/

@[expose] public section

namespace Undec.Core.Holant.Source

namespace MapCode

/-- Joining two distinct rotation-fixed leaf darts makes them one
degree-two vertex. -/
theorem joinVertexCorners_leaf_first
    (code : MapCode) (first second : Fin code.dartCount)
    (hfirst : code.rotation first = first)
    (hsecond : code.rotation second = second) :
    (code.joinVertexCorners first second).rotation first = second := by
  simp [joinVertexCorners, hfirst, hsecond]

theorem joinVertexCorners_leaf_second
    (code : MapCode) (first second : Fin code.dartCount)
    (hfirst : code.rotation first = first)
    (hsecond : code.rotation second = second) :
    (code.joinVertexCorners first second).rotation second = first := by
  simp [joinVertexCorners, hfirst, hsecond]

/-- Rotation entries at all other darts are literal unchanged. -/
theorem joinVertexCorners_leaf_other
    (code : MapCode) (hwell : code.WellFormed)
    (first second dart : Fin code.dartCount)
    (hfirst : code.rotation first = first)
    (hsecond : code.rotation second = second)
    (hdFirst : dart ≠ first) (hdSecond : dart ≠ second) :
    (code.joinVertexCorners first second).rotation dart =
      code.rotation dart := by
  have hrotationFirst : code.rotation dart ≠ first := by
    intro heq
    exact hdFirst (hwell.1.1 (heq.trans hfirst.symm))
  have hrotationSecond : code.rotation dart ≠ second := by
    intro heq
    exact hdSecond (hwell.1.1 (heq.trans hsecond.symm))
  simpa only [joinVertexCorners, hfirst, hsecond] using
    (Equiv.swap_apply_of_ne_of_ne hrotationFirst hrotationSecond)

/-- The entire joined rotation table is one fixed-point splice. -/
theorem joinVertexCorners_leaf_rotation
    (code : MapCode) (hwell : code.WellFormed)
    (first second dart : Fin code.dartCount)
    (hfirst : code.rotation first = first)
    (hsecond : code.rotation second = second) :
    (code.joinVertexCorners first second).rotation dart =
      if dart = first then second
      else if dart = second then first
      else code.rotation dart := by
  by_cases hfirstDart : dart = first
  · subst dart
    simp [joinVertexCorners_leaf_first code first second hfirst hsecond]
  · by_cases hsecondDart : dart = second
    · subst dart
      simp [joinVertexCorners_leaf_second code first second hfirst hsecond,
        hfirstDart]
    · simp [hfirstDart, hsecondDart,
        joinVertexCorners_leaf_other code hwell first second dart
          hfirst hsecond hfirstDart hsecondDart]

/-- Leaf identification changes no edge pairing entry. -/
theorem joinVertexCorners_leaf_pairing
    (code : MapCode) (first second dart : Fin code.dartCount) :
    (code.joinVertexCorners first second).pairing dart =
      code.pairing dart := rfl

end MapCode

end Undec.Core.Holant.Source
