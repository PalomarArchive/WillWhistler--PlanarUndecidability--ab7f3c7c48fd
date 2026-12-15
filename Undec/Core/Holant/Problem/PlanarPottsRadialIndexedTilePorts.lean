module

public import Undec.Core.Holant.Problem.PlanarPottsRadialIndexedPorts
public import Undec.Core.Holant.Problem.PlanarPottsRadialBoundaryPorts
public import Undec.Core.Holant.Source.FinitePairing

/-!
# Indexed source ports as physical radial-tile boundary ports

The smaller dart of each paired source edge selects its tile. The
Boolean endpoint choice and the left/right port choice select one
of the tile's four physical sides:

* smaller left: `tl` (side 2), smaller right: `rt` (side 1);
* paired left: `hr` (side 0), paired right: `lh` (side 3).

The equivalence below also covers an empty dart carrier or width zero.
It is a combinatorial reindexing; no gluing or planarity claim occurs.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source

/-- One tile label for each paired source edge. -/
abbrev RadialEdgeRepresentative (code : MapCode) :=
  FinitePairing.LowerEndpoint code.pairing

/-- Convert the Boolean endpoint choice and source left/right side
to `hr`, `rt`, `tl`, `lh` in that order. -/
def radialPhysicalSide : Bool × Bool → Fin 4
  | (false, false) => 2
  | (false, true) => 1
  | (true, false) => 0
  | (true, true) => 3

/-- Recover the endpoint and left/right choices from a physical side. -/
def radialPhysicalSideInverse (side : Fin 4) : Bool × Bool :=
  if side = 0 then (true, false)
  else if side = 1 then (false, true)
  else if side = 2 then (false, false)
  else (true, true)

/-- The four physical tile sides encode the two Boolean choices. -/
def radialPhysicalSideEquiv : Bool × Bool ≃ Fin 4 where
  toFun := radialPhysicalSide
  invFun := radialPhysicalSideInverse
  left_inv := by
    rintro ⟨endpoint, side⟩
    cases endpoint <;> cases side <;>
      rfl
  right_inv := by
    intro side
    fin_cases side <;> rfl

/-- Reindex all typed left/right source-dart ports by the smaller
paired-dart tile and its physical boundary side. -/
def radialIndexedTilePortEquiv
    (code : MapCode) (hwell : code.WellFormed) (k : ℕ) :
    RadialIndexedPort code k ≃
      RadialEdgeRepresentative code × RadialBoundaryPort k where
  toFun port :=
    let endpoint :=
      (FinitePairing.boolProdLowerEndpointEquiv code.pairing
        hwell.2.1 hwell.2.2).symm port.1.1
    (endpoint.2, (radialPhysicalSideEquiv (endpoint.1, port.2), port.1.2))
  invFun tilePort :=
    let endpoint := radialPhysicalSideEquiv.symm tilePort.2.1
    (((FinitePairing.boolProdLowerEndpointEquiv code.pairing
      hwell.2.1 hwell.2.2) (endpoint.1, tilePort.1),
      tilePort.2.2), endpoint.2)
  left_inv := by
    rintro ⟨⟨dart, index⟩, side⟩
    simp
  right_inv := by
    rintro ⟨representative, ⟨side, index⟩⟩
    simp

/-- A port on the smaller dart belongs to the selected tile with
endpoint bit `false`. -/
theorem radialIndexedTilePortEquiv_smaller
    (code : MapCode) (hwell : code.WellFormed) (k : ℕ)
    (representative : RadialEdgeRepresentative code)
    (index : Fin k) (side : Bool) :
    radialIndexedTilePortEquiv code hwell k
        ((representative.val, index), side) =
      (representative,
        (radialPhysicalSideEquiv (false, side), index)) := by
  let e := FinitePairing.boolProdLowerEndpointEquiv
    code.pairing hwell.2.1 hwell.2.2
  have hsplit : e.symm representative.val =
      (false, representative) := by
    have hto : e (false, representative) = representative.val := rfl
    rw [← hto]
    exact e.symm_apply_apply (false, representative)
  simp [radialIndexedTilePortEquiv, e, hsplit]

/-- A port on the paired larger dart belongs to the same tile with
endpoint bit `true`. -/
theorem radialIndexedTilePortEquiv_paired
    (code : MapCode) (hwell : code.WellFormed) (k : ℕ)
    (representative : RadialEdgeRepresentative code)
    (index : Fin k) (side : Bool) :
    radialIndexedTilePortEquiv code hwell k
        ((code.pairing representative.val, index), side) =
      (representative,
        (radialPhysicalSideEquiv (true, side), index)) := by
  let e := FinitePairing.boolProdLowerEndpointEquiv
    code.pairing hwell.2.1 hwell.2.2
  have hsplit : e.symm (code.pairing representative.val) =
      (true, representative) := by
    have hto : e (true, representative) =
        code.pairing representative.val := rfl
    rw [← hto]
    exact e.symm_apply_apply (true, representative)
  simp [radialIndexedTilePortEquiv, e, hsplit]

@[simp] theorem radialIndexedTilePortEquiv_tl
    (code : MapCode) (hwell : code.WellFormed) (k : ℕ)
    (representative : RadialEdgeRepresentative code) (index : Fin k) :
    radialIndexedTilePortEquiv code hwell k
        ((representative.val, index), false) =
      (representative, ((2 : Fin 4), index)) := by
  simpa [radialPhysicalSideEquiv, radialPhysicalSide] using
    radialIndexedTilePortEquiv_smaller code hwell k
      representative index false

@[simp] theorem radialIndexedTilePortEquiv_rt
    (code : MapCode) (hwell : code.WellFormed) (k : ℕ)
    (representative : RadialEdgeRepresentative code) (index : Fin k) :
    radialIndexedTilePortEquiv code hwell k
        ((representative.val, index), true) =
      (representative, ((1 : Fin 4), index)) := by
  simpa [radialPhysicalSideEquiv, radialPhysicalSide] using
    radialIndexedTilePortEquiv_smaller code hwell k
      representative index true

@[simp] theorem radialIndexedTilePortEquiv_hr
    (code : MapCode) (hwell : code.WellFormed) (k : ℕ)
    (representative : RadialEdgeRepresentative code) (index : Fin k) :
    radialIndexedTilePortEquiv code hwell k
        ((code.pairing representative.val, index), false) =
      (representative, ((0 : Fin 4), index)) := by
  simpa [radialPhysicalSideEquiv, radialPhysicalSide] using
    radialIndexedTilePortEquiv_paired code hwell k
      representative index false

@[simp] theorem radialIndexedTilePortEquiv_lh
    (code : MapCode) (hwell : code.WellFormed) (k : ℕ)
    (representative : RadialEdgeRepresentative code) (index : Fin k) :
    radialIndexedTilePortEquiv code hwell k
        ((code.pairing representative.val, index), true) =
      (representative, ((3 : Fin 4), index)) := by
  simpa [radialPhysicalSideEquiv, radialPhysicalSide] using
    radialIndexedTilePortEquiv_paired code hwell k
      representative index true

/-- The existing source-rotation pairing, expressed on physical
tile boundary ports. -/
noncomputable def radialIndexedTilePortPairing
    (code : MapCode) (hwell : code.WellFormed) (k : ℕ) :
    Equiv.Perm
      (RadialEdgeRepresentative code × RadialBoundaryPort k) :=
  (radialIndexedTilePortEquiv code hwell k).symm |>.trans
    (radialIndexedPortPairing code hwell k) |>.trans
      (radialIndexedTilePortEquiv code hwell k)

/-- A left tile port is paired to the right tile port on the next
source dart in the vertex rotation. -/
theorem radialIndexedTilePortPairing_left
    (code : MapCode) (hwell : code.WellFormed) (k : ℕ)
    (dart : Fin code.dartCount) (index : Fin k) :
    radialIndexedTilePortPairing code hwell k
        (radialIndexedTilePortEquiv code hwell k
          ((dart, index), false)) =
      radialIndexedTilePortEquiv code hwell k
        ((code.rotation dart, index), true) := by
  unfold radialIndexedTilePortPairing
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
  change radialIndexedTilePortEquiv code hwell k
      (radialIndexedPortMate code hwell k ((dart, index), false)) = _
  rw [radialIndexedPortMate_left]

/-- The same tile-port pairing returns the right endpoint to the
left endpoint of the preceding dart. -/
theorem radialIndexedTilePortPairing_right
    (code : MapCode) (hwell : code.WellFormed) (k : ℕ)
    (dart : Fin code.dartCount) (index : Fin k) :
    radialIndexedTilePortPairing code hwell k
        (radialIndexedTilePortEquiv code hwell k
          ((code.rotation dart, index), true)) =
      radialIndexedTilePortEquiv code hwell k
        ((dart, index), false) := by
  unfold radialIndexedTilePortPairing
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
  change radialIndexedTilePortEquiv code hwell k
      (radialIndexedPortMate code hwell k
        ((code.rotation dart, index), true)) = _
  rw [radialIndexedPortMate_right]

/-- A `tl` port pairs with `rt` when vertex rotation reaches the
smaller dart of the target edge. -/
theorem radialIndexedTilePortPairing_tl_rt
    (code : MapCode) (hwell : code.WellFormed) (k : ℕ)
    (source target : RadialEdgeRepresentative code)
    (index : Fin k)
    (hrotation : code.rotation source.val = target.val) :
    radialIndexedTilePortPairing code hwell k
        (source, ((2 : Fin 4), index)) =
      (target, ((1 : Fin 4), index)) := by
  have h := radialIndexedTilePortPairing_left
    code hwell k source.val index
  rw [radialIndexedTilePortEquiv_tl,
    hrotation, radialIndexedTilePortEquiv_rt] at h
  exact h

/-- A `tl` port pairs with `lh` when vertex rotation reaches the
paired larger dart of the target edge. -/
theorem radialIndexedTilePortPairing_tl_lh
    (code : MapCode) (hwell : code.WellFormed) (k : ℕ)
    (source target : RadialEdgeRepresentative code)
    (index : Fin k)
    (hrotation : code.rotation source.val =
      code.pairing target.val) :
    radialIndexedTilePortPairing code hwell k
        (source, ((2 : Fin 4), index)) =
      (target, ((3 : Fin 4), index)) := by
  have h := radialIndexedTilePortPairing_left
    code hwell k source.val index
  rw [radialIndexedTilePortEquiv_tl,
    hrotation, radialIndexedTilePortEquiv_lh] at h
  exact h

/-- An `hr` port pairs with `rt` when vertex rotation reaches the
smaller dart of the target edge. -/
theorem radialIndexedTilePortPairing_hr_rt
    (code : MapCode) (hwell : code.WellFormed) (k : ℕ)
    (source target : RadialEdgeRepresentative code)
    (index : Fin k)
    (hrotation : code.rotation (code.pairing source.val) =
      target.val) :
    radialIndexedTilePortPairing code hwell k
        (source, ((0 : Fin 4), index)) =
      (target, ((1 : Fin 4), index)) := by
  have h := radialIndexedTilePortPairing_left
    code hwell k (code.pairing source.val) index
  rw [radialIndexedTilePortEquiv_hr,
    hrotation, radialIndexedTilePortEquiv_rt] at h
  exact h

/-- An `hr` port pairs with `lh` when vertex rotation reaches the
paired larger dart of the target edge. -/
theorem radialIndexedTilePortPairing_hr_lh
    (code : MapCode) (hwell : code.WellFormed) (k : ℕ)
    (source target : RadialEdgeRepresentative code)
    (index : Fin k)
    (hrotation : code.rotation (code.pairing source.val) =
      code.pairing target.val) :
    radialIndexedTilePortPairing code hwell k
        (source, ((0 : Fin 4), index)) =
      (target, ((3 : Fin 4), index)) := by
  have h := radialIndexedTilePortPairing_left
    code hwell k (code.pairing source.val) index
  rw [radialIndexedTilePortEquiv_hr,
    hrotation, radialIndexedTilePortEquiv_lh] at h
  exact h

end Undec.Core.Holant.Problem
