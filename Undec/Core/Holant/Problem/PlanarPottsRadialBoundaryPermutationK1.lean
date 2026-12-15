module

public import Undec.Core.Holant.Source.PermutationOrbitSum
public import Undec.Core.Holant.Problem.PlanarPottsRadialIndexedTilePorts
public import Undec.Core.Holant.Problem.PlanarPottsRadialBoundaryPortCycle

/-!
# One-layer radial boundary permutation

The left/right ports of each source dart form a four-port boundary
cycle around its paired edge. After the source-rotation matching is
applied, the right-port cycles are source faces and the left-port
cycles are source vertices. This permutation calculation does not
require that the source graph be loopless or bridgeless.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source.Permutation
open Equiv Equiv.Perm

/-- One left and one right boundary port per source dart. -/
abbrev RadialOneLayerPort (α : Type*) := α × Bool

/-- The tile boundary successor: left goes to right on the same dart,
and right goes to left on the paired source dart. -/
def radialOneLayerBoundary {α : Type*}
    (pairing : Equiv.Perm α)
    (hinvolutive : Function.Involutive pairing) :
    Equiv.Perm (RadialOneLayerPort α) where
  toFun
    | (dart, false) => (dart, true)
    | (dart, true) => (pairing dart, false)
  invFun
    | (dart, false) => (pairing dart, true)
    | (dart, true) => (dart, false)
  left_inv := by
    rintro ⟨dart, side⟩
    cases side <;> simp [hinvolutive dart]
  right_inv := by
    rintro ⟨dart, side⟩
    cases side <;> simp [hinvolutive dart]

/-- The port matching pairs each left port with the next source
rotation's right port. -/
def radialOneLayerMatching {α : Type*}
    (rotation : Equiv.Perm α) :
    Equiv.Perm (RadialOneLayerPort α) where
  toFun
    | (dart, false) => (rotation dart, true)
    | (dart, true) => (rotation.symm dart, false)
  invFun
    | (dart, false) => (rotation dart, true)
    | (dart, true) => (rotation.symm dart, false)
  left_inv := by
    rintro ⟨dart, side⟩
    cases side <;> simp
  right_inv := by
    rintro ⟨dart, side⟩
    cases side <;> simp

/-- Separate the left and right port copies. -/
def radialOneLayerPortEquiv {α : Type*} :
    RadialOneLayerPort α ≃ α ⊕ α where
  toFun
    | (dart, false) => .inl dart
    | (dart, true) => .inr dart
  invFun
    | .inl dart => (dart, false)
    | .inr dart => (dart, true)
  left_inv := by
    rintro ⟨dart, side⟩
    cases side <;> rfl
  right_inv := by
    intro port
    cases port <;> rfl

/-- The matched boundary permutation is conjugate to source vertex
rotation and source face rotation on disjoint port copies. -/
theorem radialOneLayer_boundaryMatching_conj
    {α : Type*} (rotation pairing : Equiv.Perm α)
    (hinvolutive : Function.Involutive pairing)
    (point : RadialOneLayerPort α) :
    radialOneLayerPortEquiv
        ((radialOneLayerMatching rotation *
          radialOneLayerBoundary pairing hinvolutive) point) =
      (Equiv.Perm.sumCongr rotation.symm (rotation * pairing))
        (radialOneLayerPortEquiv point) := by
  rcases point with ⟨dart, side⟩
  cases side <;>
    simp [radialOneLayerPortEquiv, radialOneLayerMatching,
      radialOneLayerBoundary, Equiv.Perm.mul_apply]

/-- The compact boundary cycle count is the sum of the source
vertex and face cycle counts. -/
theorem radialOneLayer_boundaryMatching_orbitCount
    {α : Type*} [Fintype α] [DecidableEq α]
    (rotation pairing : Equiv.Perm α)
    (hinvolutive : Function.Involutive pairing) :
    orbitCount (radialOneLayerMatching rotation *
      radialOneLayerBoundary pairing hinvolutive) =
      orbitCount rotation + orbitCount (rotation * pairing) := by
  rw [orbitCount_conj_equiv radialOneLayerPortEquiv
      (radialOneLayer_boundaryMatching_conj
        rotation pairing hinvolutive)]
  rw [orbitCount_sumCongr]
  simp only [show rotation.symm = rotation⁻¹ from rfl,
    orbitCount_inv]

/-- Carry the physical tile boundary successor to source-dart ports. -/
def radialIndexedBoundaryNext
    (code : Undec.Core.Holant.Source.MapCode)
    (hwell : code.WellFormed) (k : ℕ) :
    Equiv.Perm (RadialIndexedPort code k) :=
  let e := radialIndexedTilePortEquiv code hwell k
  e.trans (Equiv.prodCongr (Equiv.refl _) (radialBoundaryNext k))
    |>.trans e.symm

theorem radialBoundaryNext_k1_tl :
    radialBoundaryNext 1 ((2 : Fin 4), (0 : Fin 1)) =
      ((1 : Fin 4), (0 : Fin 1)) := by decide

theorem radialBoundaryNext_k1_rt :
    radialBoundaryNext 1 ((1 : Fin 4), (0 : Fin 1)) =
      ((0 : Fin 4), (0 : Fin 1)) := by decide

theorem radialBoundaryNext_k1_hr :
    radialBoundaryNext 1 ((0 : Fin 4), (0 : Fin 1)) =
      ((3 : Fin 4), (0 : Fin 1)) := by decide

theorem radialBoundaryNext_k1_lh :
    radialBoundaryNext 1 ((3 : Fin 4), (0 : Fin 1)) =
      ((2 : Fin 4), (0 : Fin 1)) := by decide

/-- At width one, the physical tile boundary goes from the smaller
dart's left port to its right port. -/
theorem radialIndexedBoundaryNext_k1_smaller_left
    (code : Undec.Core.Holant.Source.MapCode) (hwell : code.WellFormed)
    (edge : RadialEdgeRepresentative code) :
    radialIndexedBoundaryNext code hwell 1
      ((edge.val, 0), false) = ((edge.val, 0), true) := by
  apply (radialIndexedTilePortEquiv code hwell 1).injective
  simp only [radialIndexedBoundaryNext, Equiv.trans_apply,
    Equiv.apply_symm_apply, Equiv.prodCongr_apply, Prod.map_apply,
    radialIndexedTilePortEquiv_tl, radialIndexedTilePortEquiv_rt,
    radialBoundaryNext_k1_tl, Equiv.refl_apply]

/-- At width one, the smaller dart's right port precedes the
paired dart's left port on the same tile boundary. -/
theorem radialIndexedBoundaryNext_k1_smaller_right
    (code : Undec.Core.Holant.Source.MapCode) (hwell : code.WellFormed)
    (edge : RadialEdgeRepresentative code) :
    radialIndexedBoundaryNext code hwell 1
      ((edge.val, 0), true) =
        ((code.pairing edge.val, 0), false) := by
  apply (radialIndexedTilePortEquiv code hwell 1).injective
  simp only [radialIndexedBoundaryNext, Equiv.trans_apply,
    Equiv.apply_symm_apply, Equiv.prodCongr_apply, Prod.map_apply,
    radialIndexedTilePortEquiv_rt, radialIndexedTilePortEquiv_hr,
    radialBoundaryNext_k1_rt, Equiv.refl_apply]

/-- At width one, the paired dart's left port precedes its right
port on the same tile boundary. -/
theorem radialIndexedBoundaryNext_k1_paired_left
    (code : Undec.Core.Holant.Source.MapCode) (hwell : code.WellFormed)
    (edge : RadialEdgeRepresentative code) :
    radialIndexedBoundaryNext code hwell 1
      ((code.pairing edge.val, 0), false) =
        ((code.pairing edge.val, 0), true) := by
  apply (radialIndexedTilePortEquiv code hwell 1).injective
  simp only [radialIndexedBoundaryNext, Equiv.trans_apply,
    Equiv.apply_symm_apply, Equiv.prodCongr_apply, Prod.map_apply,
    radialIndexedTilePortEquiv_hr, radialIndexedTilePortEquiv_lh,
    radialBoundaryNext_k1_hr, Equiv.refl_apply]

/-- At width one, the paired dart's right port closes the tile
boundary cycle at the smaller dart's left port. -/
theorem radialIndexedBoundaryNext_k1_paired_right
    (code : Undec.Core.Holant.Source.MapCode) (hwell : code.WellFormed)
    (edge : RadialEdgeRepresentative code) :
    radialIndexedBoundaryNext code hwell 1
      ((code.pairing edge.val, 0), true) =
        ((edge.val, 0), false) := by
  apply (radialIndexedTilePortEquiv code hwell 1).injective
  simp only [radialIndexedBoundaryNext, Equiv.trans_apply,
    Equiv.apply_symm_apply, Equiv.prodCongr_apply, Prod.map_apply,
    radialIndexedTilePortEquiv_lh, radialIndexedTilePortEquiv_tl,
    radialBoundaryNext_k1_lh, Equiv.refl_apply]

private theorem radialDart_is_smaller_or_paired
    (code : Undec.Core.Holant.Source.MapCode) (hwell : code.WellFormed)
    (dart : Fin code.dartCount) :
    (∃ edge : RadialEdgeRepresentative code, dart = edge.val) ∨
      (∃ edge : RadialEdgeRepresentative code,
        dart = code.pairing edge.val) := by
  let e := Undec.Core.Holant.Source.FinitePairing.boolProdLowerEndpointEquiv
    code.pairing hwell.2.1 hwell.2.2
  obtain ⟨⟨side, edge⟩, h⟩ := e.surjective dart
  cases side with
  | false => exact Or.inl ⟨edge, h.symm⟩
  | true => exact Or.inr ⟨edge, h.symm⟩

/-- Every width-one left port is followed by its right port on the
same source dart. -/
theorem radialIndexedBoundaryNext_k1_left
    (code : Undec.Core.Holant.Source.MapCode) (hwell : code.WellFormed)
    (dart : Fin code.dartCount) :
    radialIndexedBoundaryNext code hwell 1 ((dart, 0), false) =
      ((dart, 0), true) := by
  rcases radialDart_is_smaller_or_paired code hwell dart with
    ⟨edge, rfl⟩ | ⟨edge, rfl⟩
  · exact radialIndexedBoundaryNext_k1_smaller_left code hwell edge
  · exact radialIndexedBoundaryNext_k1_paired_left code hwell edge

/-- Every width-one right port is followed by the left port of the
paired source dart. -/
theorem radialIndexedBoundaryNext_k1_right
    (code : Undec.Core.Holant.Source.MapCode) (hwell : code.WellFormed)
    (dart : Fin code.dartCount) :
    radialIndexedBoundaryNext code hwell 1 ((dart, 0), true) =
      ((code.pairing dart, 0), false) := by
  rcases radialDart_is_smaller_or_paired code hwell dart with
    ⟨edge, rfl⟩ | ⟨edge, rfl⟩
  · exact radialIndexedBoundaryNext_k1_smaller_right code hwell edge
  · simpa only [hwell.2.1 edge.val] using
      radialIndexedBoundaryNext_k1_paired_right code hwell edge

/-- Forget the unique width index on source-dart ports. -/
def radialIndexedPortK1Equiv
    (code : Undec.Core.Holant.Source.MapCode) :
    RadialIndexedPort code 1 ≃
      RadialOneLayerPort (Fin code.dartCount) where
  toFun port := (port.1.1, port.2)
  invFun port := ((port.1, 0), port.2)
  left_inv := by
    rintro ⟨⟨dart, index⟩, side⟩
    have hindex : index = 0 := Subsingleton.elim _ _
    cases hindex
    rfl
  right_inv := by
    rintro ⟨dart, side⟩
    rfl

/-- The actual width-one source-port construction agrees with the
one-layer matching and boundary successor model. -/
theorem radialIndexedK1_boundaryMatching_conj
    (code : Undec.Core.Holant.Source.MapCode) (hwell : code.WellFormed)
    (point : RadialIndexedPort code 1) :
    radialIndexedPortK1Equiv code
        ((radialIndexedPortPairing code hwell 1 *
          radialIndexedBoundaryNext code hwell 1) point) =
      (radialOneLayerMatching (code.rotationPermutation hwell) *
        radialOneLayerBoundary (code.pairingPermutation hwell)
          hwell.2.1)
        (radialIndexedPortK1Equiv code point) := by
  rcases point with ⟨⟨dart, index⟩, side⟩
  have hindex : index = 0 := Subsingleton.elim _ _
  cases hindex
  cases side
  · simp only [Equiv.Perm.mul_apply,
      radialIndexedBoundaryNext_k1_left,
      radialIndexedPortPairing]
    rfl
  · simp only [Equiv.Perm.mul_apply,
      radialIndexedBoundaryNext_k1_right,
      radialIndexedPortPairing]
    rfl

/-- The concrete width-one boundary matching has exactly the source
vertex-plus-face cycle count. -/
theorem radialIndexedK1_boundaryMatching_orbitCount
    (code : Undec.Core.Holant.Source.MapCode) (hwell : code.WellFormed) :
    orbitCount (radialIndexedPortPairing code hwell 1 *
      radialIndexedBoundaryNext code hwell 1) =
      code.vertexCount + code.faceCount := by
  have hconj := orbitCount_conj_equiv
    (radialIndexedPortK1Equiv code)
    (radialIndexedK1_boundaryMatching_conj code hwell)
  have habstract := radialOneLayer_boundaryMatching_orbitCount
    (code.rotationPermutation hwell) (code.pairingPermutation hwell)
    (by intro dart; exact hwell.2.1 dart)
  rw [code.vertexCount_eq_orbitCount hwell,
    code.faceCount_eq_orbitCount hwell]
  exact hconj.trans habstract

end Undec.Core.Holant.Problem
