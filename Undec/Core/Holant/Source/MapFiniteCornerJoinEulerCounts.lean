module

public import Undec.Core.Holant.Source.MapFiniteCornerJoinDistinctVertexConnectivity
public import Mathlib.Tactic

/-!
# Euler counts through a distinct-vertex corner-join schedule

Each join keeps the edge pairing fixed. When its current corners are
in distinct vertex cycles, it removes exactly one vertex orbit.
These count laws require no same-face or planarity assumption.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.FixedDartMap

/-- A fixed-carrier corner join never changes the edge count. -/
theorem joinFold_edgeCount
    {n : ℕ} (state : FixedDartMap n)
    (sites : List (Fin n × Fin n)) :
    (state.joinFold sites).val.edgeCount = state.val.edgeCount := by
  induction sites generalizing state with
  | nil => rfl
  | cons site rest ih =>
      change ((state.join site).joinFold rest).val.edgeCount = _
      rw [ih]
      rfl

/-- In a schedule that joins distinct current vertex cycles, the
final number of vertex orbits plus the number of joins is the
initial number of vertex orbits. -/
theorem joinFold_vertexCount_add_length
    {n : ℕ} (state : FixedDartMap n)
    (hwell : state.val.WellFormed)
    (sites : List (Fin n × Fin n))
    (hseparate : state.DistinctVertexJoinSchedule hwell sites) :
    (state.joinFold sites).val.vertexCount + sites.length =
      state.val.vertexCount := by
  induction sites generalizing state with
  | nil => rfl
  | cons site rest ih =>
      obtain ⟨hhead, htail⟩ := hseparate
      have hstep := state.val.joinVertexCorners_vertexCount_add_one
        hwell (Fin.cast state.property.symm site.1)
        (Fin.cast state.property.symm site.2) hhead
      change (state.join site).val.vertexCount + 1 =
        state.val.vertexCount at hstep
      have hrec := ih (state.join site)
        (state.join_wellFormed hwell site) htail
      change ((state.join site).joinFold rest).val.vertexCount +
        (site :: rest).length = state.val.vertexCount
      simp only [List.length_cons]
      omega

/-- A face lower bound meeting the Euler count forces a connected
corner-join output to be plane. The initial map need only be
componentwise planar; no intermediate join is assumed planar. -/
theorem joinFold_isPlane_of_faceLowerBound
    {n cells expected : ℕ} (state : FixedDartMap n)
    (hwell : state.val.WellFormed)
    (hinitial : state.val.IsPlanar)
    (hcomponents : state.val.componentCount = cells)
    (sites : List (Fin n × Fin n))
    (hseparate : state.DistinctVertexJoinSchedule hwell sites)
    (hconnected : (state.joinFold sites).val.Connected)
    (hnonempty : 0 < (state.joinFold sites).val.dartCount)
    (hfaces : state.val.faceCount + expected ≤
      (state.joinFold sites).val.faceCount + cells)
    (hcount : sites.length + 2 = cells + expected) :
    (state.joinFold sites).val.IsPlane := by
  let final := state.joinFold sites
  have hfinalWell : final.val.WellFormed :=
    state.joinFold_wellFormed hwell sites
  have hfinalComponents : final.val.componentCount = 1 :=
    final.val.componentCount_eq_one_of_connected hconnected hnonempty
  have hfinalEulerBound :=
    final.val.eulerCharacteristic_le_two_componentCount hfinalWell
  have hvertex :=
    state.joinFold_vertexCount_add_length hwell sites hseparate
  have hedge := state.joinFold_edgeCount sites
  have hinitialEuler : state.val.eulerCharacteristic =
      2 * (state.val.componentCount : ℤ) := by
    exact hinitial.2
  have hfinalEuler : final.val.eulerCharacteristic = 2 := by
    change final.val.vertexCount + sites.length =
      state.val.vertexCount at hvertex
    change final.val.edgeCount = state.val.edgeCount at hedge
    change state.val.faceCount + expected ≤
      final.val.faceCount + cells at hfaces
    unfold MapCode.eulerCharacteristic at hinitialEuler hfinalEulerBound ⊢
    omega
  exact ⟨hfinalWell, hnonempty, hconnected, hfinalEuler⟩

end Undec.Core.Holant.Source.FixedDartMap
