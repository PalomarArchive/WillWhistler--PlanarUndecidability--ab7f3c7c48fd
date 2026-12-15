module

public import Undec.Core.Holant.Problem.PlanarPottsFacePortJoinCode
public import Undec.Core.Holant.Source.MapDisjointSum
public import Undec.Core.Holant.Source.MapVertexCornerJoin

/-!
# Transport of fixed-numbered map tables across code equality

A MapCode has a dependent dart carrier. Explicit count certificates
let a code equality transport rotation, face steps, and swaps without
rewriting inside dependent Fin types.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source

theorem fixedCode_rotation_eq
    {n : ℕ} (a b : MapCode) (h : a = b)
    (ha : a.dartCount = n) (hb : b.dartCount = n)
    (dart : Fin n) :
    (a.rotation (dart.cast ha.symm)).cast ha =
      (b.rotation (dart.cast hb.symm)).cast hb := by
  subst b
  have hh : ha = hb := Subsingleton.elim _ _
  cases hh
  rfl

theorem fixedCode_faceRotation_eq
    {n : ℕ} (a b : MapCode) (h : a = b)
    (ha : a.dartCount = n) (hb : b.dartCount = n)
    (dart : Fin n) :
    (a.faceRotation (dart.cast ha.symm)).cast ha =
      (b.faceRotation (dart.cast hb.symm)).cast hb := by
  subst b
  have hh : ha = hb := Subsingleton.elim _ _
  cases hh
  rfl

theorem fixedCode_faceRotation_iterate_eq
    {n : ℕ} (a b : MapCode) (h : a = b)
    (ha : a.dartCount = n) (hb : b.dartCount = n)
    (dart : Fin n) (steps : ℕ) :
    ((a.faceRotation^[steps]) (dart.cast ha.symm)).cast ha =
      ((b.faceRotation^[steps]) (dart.cast hb.symm)).cast hb := by
  subst b
  have hh : ha = hb := Subsingleton.elim _ _
  cases hh
  rfl

theorem fixedCode_swapTargets_congr
    {n : ℕ} (a b : MapCode) (h : a = b)
    (ha : a.dartCount = n) (hb : b.dartCount = n)
    (left right : Fin n) :
    a.swapRotationTargets (left.cast ha.symm) (right.cast ha.symm) =
      b.swapRotationTargets (left.cast hb.symm) (right.cast hb.symm) := by
  subst b
  have hh : ha = hb := Subsingleton.elim _ _
  cases hh
  rfl

theorem fixedCode_joinCorners_congr
    {n : ℕ} (a b : MapCode) (h : a = b)
    (ha : a.dartCount = n) (hb : b.dartCount = n)
    (first second : Fin n) :
    a.joinVertexCorners (first.cast ha.symm) (second.cast ha.symm) =
      b.joinVertexCorners (first.cast hb.symm) (second.cast hb.symm) := by
  subst b
  have hh : ha = hb := Subsingleton.elim _ _
  cases hh
  rfl

theorem fixedCode_disjointSum_congr
    (a b cell : MapCode) (h : a = b) :
    a.disjointSum cell = b.disjointSum cell := by
  cases h
  rfl

end Undec.Core.Holant.Problem
