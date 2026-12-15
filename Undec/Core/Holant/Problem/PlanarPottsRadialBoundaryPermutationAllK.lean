module

public import Undec.Core.Holant.Problem.PlanarPottsRadialBoundaryPermutationK1
public import Undec.Core.Holant.Problem.PlanarPottsRadialBoundaryPortSuccessor

/-!
# All-width radial boundary successor equations

The tile's proved four-block boundary order gives four corner steps
and four within-side steps. The reversed physical index on sides zero
and two is explicit in the decreasing-side equations.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

/-- The last port of side two wraps to the first port of side one. -/
theorem radialBoundaryNext_tl_zero
    (k : ℕ) (hk : 0 < k) :
    radialBoundaryNext k ((2 : Fin 4), (⟨0, hk⟩ : Fin k)) =
      ((1 : Fin 4), (⟨0, hk⟩ : Fin k)) := by
  have hk1 : k - 1 + 1 = k := by omega
  simpa [radialBoundaryBlockPortEquiv, Fin.rev, hk1] using
    radialBoundaryNext_block_wrap k hk

/-- The last port of side zero passes to the first port of side three. -/
theorem radialBoundaryNext_hr_zero
    (k : ℕ) (hk : 0 < k) :
    radialBoundaryNext k ((0 : Fin 4), (⟨0, hk⟩ : Fin k)) =
      ((3 : Fin 4), (⟨0, hk⟩ : Fin k)) := by
  have hk1 : k - 1 + 1 = k := by omega
  simpa [radialBoundaryBlockPortEquiv, Fin.rev, hk1] using
    radialBoundaryNext_block_corner k hk (1 : Fin 3)

/-- The last port of side one passes to side zero. -/
theorem radialBoundaryNext_rt_last
    (k : ℕ) (hk : 0 < k) :
    radialBoundaryNext k ((1 : Fin 4), (⟨k - 1, by omega⟩ : Fin k)) =
      ((0 : Fin 4), (⟨k - 1, by omega⟩ : Fin k)) := by
  have hk1 : k - 1 + 1 = k := by omega
  simpa [radialBoundaryBlockPortEquiv, Fin.rev, hk1] using
    radialBoundaryNext_block_corner k hk (0 : Fin 3)

/-- The last port of side three passes to side two. -/
theorem radialBoundaryNext_lh_last
    (k : ℕ) (hk : 0 < k) :
    radialBoundaryNext k ((3 : Fin 4), (⟨k - 1, by omega⟩ : Fin k)) =
      ((2 : Fin 4), (⟨k - 1, by omega⟩ : Fin k)) := by
  have hk1 : k - 1 + 1 = k := by omega
  simpa [radialBoundaryBlockPortEquiv, Fin.rev, hk1] using
    radialBoundaryNext_block_corner k hk (2 : Fin 3)

/-- Physical side one increases its width index. -/
theorem radialBoundaryNext_rt_step
    (k : ℕ) (hk : 0 < k) (index : Fin (k - 1)) :
    radialBoundaryNext k
        ((1 : Fin 4), (⟨index.val, by omega⟩ : Fin k)) =
      ((1 : Fin 4), (⟨index.val + 1, by omega⟩ : Fin k)) := by
  simpa [radialBoundaryBlockPortEquiv] using
    radialBoundaryNext_block_adjacent k hk (0 : Fin 4) index

/-- Physical side three increases its width index. -/
theorem radialBoundaryNext_lh_step
    (k : ℕ) (hk : 0 < k) (index : Fin (k - 1)) :
    radialBoundaryNext k
        ((3 : Fin 4), (⟨index.val, by omega⟩ : Fin k)) =
      ((3 : Fin 4), (⟨index.val + 1, by omega⟩ : Fin k)) := by
  simpa [radialBoundaryBlockPortEquiv] using
    radialBoundaryNext_block_adjacent k hk (2 : Fin 4) index

/-- Physical side two decreases its width index. -/
theorem radialBoundaryNext_tl_step
    (k : ℕ) (hk : 0 < k) (index : Fin (k - 1)) :
    radialBoundaryNext k
        ((2 : Fin 4), (⟨index.val + 1, by omega⟩ : Fin k)) =
      ((2 : Fin 4), (⟨index.val, by omega⟩ : Fin k)) := by
  have h := radialBoundaryNext_block_adjacent k hk
    (3 : Fin 4) index.rev
  convert h using 1 <;>
    simp [radialBoundaryBlockPortEquiv, Fin.rev] <;> omega

/-- Physical side zero decreases its width index. -/
theorem radialBoundaryNext_hr_step
    (k : ℕ) (hk : 0 < k) (index : Fin (k - 1)) :
    radialBoundaryNext k
        ((0 : Fin 4), (⟨index.val + 1, by omega⟩ : Fin k)) =
      ((0 : Fin 4), (⟨index.val, by omega⟩ : Fin k)) := by
  have h := radialBoundaryNext_block_adjacent k hk
    (1 : Fin 4) index.rev
  convert h using 1 <;>
    simp [radialBoundaryBlockPortEquiv, Fin.rev] <;> omega

/-- The left port at index zero of a smaller source dart turns to its
right port. -/
theorem radialIndexedBoundaryNext_smaller_left_zero
    (code : Undec.Core.Holant.Source.MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (edge : RadialEdgeRepresentative code) :
    radialIndexedBoundaryNext code hwell k
        ((edge.val, ⟨0, hk⟩), false) =
      ((edge.val, ⟨0, hk⟩), true) := by
  apply (radialIndexedTilePortEquiv code hwell k).injective
  simp only [radialIndexedBoundaryNext, Equiv.trans_apply,
    Equiv.apply_symm_apply, Equiv.prodCongr_apply, Prod.map_apply,
    radialIndexedTilePortEquiv_tl, radialIndexedTilePortEquiv_rt,
    radialBoundaryNext_tl_zero k hk, Equiv.refl_apply]

/-- The left port at index zero of a paired source dart turns to its
right port. -/
theorem radialIndexedBoundaryNext_paired_left_zero
    (code : Undec.Core.Holant.Source.MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (edge : RadialEdgeRepresentative code) :
    radialIndexedBoundaryNext code hwell k
        ((code.pairing edge.val, ⟨0, hk⟩), false) =
      ((code.pairing edge.val, ⟨0, hk⟩), true) := by
  apply (radialIndexedTilePortEquiv code hwell k).injective
  simp only [radialIndexedBoundaryNext, Equiv.trans_apply,
    Equiv.apply_symm_apply, Equiv.prodCongr_apply, Prod.map_apply,
    radialIndexedTilePortEquiv_hr, radialIndexedTilePortEquiv_lh,
    radialBoundaryNext_hr_zero k hk, Equiv.refl_apply]

/-- The smaller source dart's last right port turns to the paired
dart's last left port. -/
theorem radialIndexedBoundaryNext_smaller_right_last
    (code : Undec.Core.Holant.Source.MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (edge : RadialEdgeRepresentative code) :
    radialIndexedBoundaryNext code hwell k
        ((edge.val, ⟨k - 1, by omega⟩), true) =
      ((code.pairing edge.val, ⟨k - 1, by omega⟩), false) := by
  apply (radialIndexedTilePortEquiv code hwell k).injective
  simp only [radialIndexedBoundaryNext, Equiv.trans_apply,
    Equiv.apply_symm_apply, Equiv.prodCongr_apply, Prod.map_apply,
    radialIndexedTilePortEquiv_rt, radialIndexedTilePortEquiv_hr,
    radialBoundaryNext_rt_last k hk, Equiv.refl_apply]

/-- The paired source dart's last right port turns to the smaller
dart's last left port. -/
theorem radialIndexedBoundaryNext_paired_right_last
    (code : Undec.Core.Holant.Source.MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (edge : RadialEdgeRepresentative code) :
    radialIndexedBoundaryNext code hwell k
        ((code.pairing edge.val, ⟨k - 1, by omega⟩), true) =
      ((edge.val, ⟨k - 1, by omega⟩), false) := by
  apply (radialIndexedTilePortEquiv code hwell k).injective
  simp only [radialIndexedBoundaryNext, Equiv.trans_apply,
    Equiv.apply_symm_apply, Equiv.prodCongr_apply, Prod.map_apply,
    radialIndexedTilePortEquiv_lh, radialIndexedTilePortEquiv_tl,
    radialBoundaryNext_lh_last k hk, Equiv.refl_apply]

/-- The smaller source dart's right side increases its index. -/
theorem radialIndexedBoundaryNext_smaller_right_step
    (code : Undec.Core.Holant.Source.MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (edge : RadialEdgeRepresentative code) (index : Fin (k - 1)) :
    radialIndexedBoundaryNext code hwell k
        ((edge.val, ⟨index.val, by omega⟩), true) =
      ((edge.val, ⟨index.val + 1, by omega⟩), true) := by
  apply (radialIndexedTilePortEquiv code hwell k).injective
  simp only [radialIndexedBoundaryNext, Equiv.trans_apply,
    Equiv.apply_symm_apply, Equiv.prodCongr_apply, Prod.map_apply,
    radialIndexedTilePortEquiv_rt,
    radialBoundaryNext_rt_step k hk index, Equiv.refl_apply]

/-- The paired source dart's right side increases its index. -/
theorem radialIndexedBoundaryNext_paired_right_step
    (code : Undec.Core.Holant.Source.MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (edge : RadialEdgeRepresentative code) (index : Fin (k - 1)) :
    radialIndexedBoundaryNext code hwell k
        ((code.pairing edge.val, ⟨index.val, by omega⟩), true) =
      ((code.pairing edge.val, ⟨index.val + 1, by omega⟩), true) := by
  apply (radialIndexedTilePortEquiv code hwell k).injective
  simp only [radialIndexedBoundaryNext, Equiv.trans_apply,
    Equiv.apply_symm_apply, Equiv.prodCongr_apply, Prod.map_apply,
    radialIndexedTilePortEquiv_lh,
    radialBoundaryNext_lh_step k hk index, Equiv.refl_apply]

/-- The smaller source dart's left side decreases its index. -/
theorem radialIndexedBoundaryNext_smaller_left_step
    (code : Undec.Core.Holant.Source.MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (edge : RadialEdgeRepresentative code) (index : Fin (k - 1)) :
    radialIndexedBoundaryNext code hwell k
        ((edge.val, ⟨index.val + 1, by omega⟩), false) =
      ((edge.val, ⟨index.val, by omega⟩), false) := by
  apply (radialIndexedTilePortEquiv code hwell k).injective
  simp only [radialIndexedBoundaryNext, Equiv.trans_apply,
    Equiv.apply_symm_apply, Equiv.prodCongr_apply, Prod.map_apply,
    radialIndexedTilePortEquiv_tl,
    radialBoundaryNext_tl_step k hk index, Equiv.refl_apply]

/-- The paired source dart's left side decreases its index. -/
theorem radialIndexedBoundaryNext_paired_left_step
    (code : Undec.Core.Holant.Source.MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (edge : RadialEdgeRepresentative code) (index : Fin (k - 1)) :
    radialIndexedBoundaryNext code hwell k
        ((code.pairing edge.val, ⟨index.val + 1, by omega⟩), false) =
      ((code.pairing edge.val, ⟨index.val, by omega⟩), false) := by
  apply (radialIndexedTilePortEquiv code hwell k).injective
  simp only [radialIndexedBoundaryNext, Equiv.trans_apply,
    Equiv.apply_symm_apply, Equiv.prodCongr_apply, Prod.map_apply,
    radialIndexedTilePortEquiv_hr,
    radialBoundaryNext_hr_step k hk index, Equiv.refl_apply]

private theorem radialAllK_dart_is_smaller_or_paired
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

/-- At index zero, every left source-dart port turns to its right port. -/
theorem radialIndexedBoundaryNext_left_zero
    (code : Undec.Core.Holant.Source.MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k) (dart : Fin code.dartCount) :
    radialIndexedBoundaryNext code hwell k
        ((dart, ⟨0, hk⟩), false) =
      ((dart, ⟨0, hk⟩), true) := by
  rcases radialAllK_dart_is_smaller_or_paired code hwell dart with
    ⟨edge, rfl⟩ | ⟨edge, rfl⟩
  · exact radialIndexedBoundaryNext_smaller_left_zero
      code hwell k hk edge
  · exact radialIndexedBoundaryNext_paired_left_zero
      code hwell k hk edge

/-- At the last index, every right source-dart port turns to the
paired dart's left port. -/
theorem radialIndexedBoundaryNext_right_last
    (code : Undec.Core.Holant.Source.MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k) (dart : Fin code.dartCount) :
    radialIndexedBoundaryNext code hwell k
        ((dart, ⟨k - 1, by omega⟩), true) =
      ((code.pairing dart, ⟨k - 1, by omega⟩), false) := by
  rcases radialAllK_dart_is_smaller_or_paired code hwell dart with
    ⟨edge, rfl⟩ | ⟨edge, rfl⟩
  · exact radialIndexedBoundaryNext_smaller_right_last
      code hwell k hk edge
  · simpa only [hwell.2.1 edge.val] using
      radialIndexedBoundaryNext_paired_right_last
        code hwell k hk edge

/-- Below the last index, every right source-dart port advances one
width position. -/
theorem radialIndexedBoundaryNext_right_step
    (code : Undec.Core.Holant.Source.MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (dart : Fin code.dartCount) (index : Fin (k - 1)) :
    radialIndexedBoundaryNext code hwell k
        ((dart, ⟨index.val, by omega⟩), true) =
      ((dart, ⟨index.val + 1, by omega⟩), true) := by
  rcases radialAllK_dart_is_smaller_or_paired code hwell dart with
    ⟨edge, rfl⟩ | ⟨edge, rfl⟩
  · exact radialIndexedBoundaryNext_smaller_right_step
      code hwell k hk edge index
  · exact radialIndexedBoundaryNext_paired_right_step
      code hwell k hk edge index

/-- Above index zero, every left source-dart port retreats one width
position. -/
theorem radialIndexedBoundaryNext_left_step
    (code : Undec.Core.Holant.Source.MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (dart : Fin code.dartCount) (index : Fin (k - 1)) :
    radialIndexedBoundaryNext code hwell k
        ((dart, ⟨index.val + 1, by omega⟩), false) =
      ((dart, ⟨index.val, by omega⟩), false) := by
  rcases radialAllK_dart_is_smaller_or_paired code hwell dart with
    ⟨edge, rfl⟩ | ⟨edge, rfl⟩
  · exact radialIndexedBoundaryNext_smaller_left_step
      code hwell k hk edge index
  · exact radialIndexedBoundaryNext_paired_left_step
      code hwell k hk edge index

/-- The completed boundary permutation acts by inverse source vertex
rotation on bottom left ports. -/
theorem radialIndexedMatchedBoundary_bottom_left
    (code : Undec.Core.Holant.Source.MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k) (dart : Fin code.dartCount) :
    (radialIndexedPortPairing code hwell k *
        radialIndexedBoundaryNext code hwell k)
        ((dart, ⟨0, hk⟩), false) =
      (((code.rotationPermutation hwell).symm dart,
        ⟨0, hk⟩), false) := by
  simp only [Equiv.Perm.mul_apply,
    radialIndexedBoundaryNext_left_zero code hwell k hk dart]
  rfl

/-- The completed boundary permutation acts by source face rotation
on top right ports. -/
theorem radialIndexedMatchedBoundary_top_right
    (code : Undec.Core.Holant.Source.MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k) (dart : Fin code.dartCount) :
    (radialIndexedPortPairing code hwell k *
        radialIndexedBoundaryNext code hwell k)
        ((dart, ⟨k - 1, by omega⟩), true) =
      (((code.rotationPermutation hwell *
          code.pairingPermutation hwell) dart,
        ⟨k - 1, by omega⟩), true) := by
  simp only [Equiv.Perm.mul_apply,
    radialIndexedBoundaryNext_right_last code hwell k hk dart]
  rfl

/-- An interior right port goes to the next layer's left port at the
inverse-rotated source dart. -/
theorem radialIndexedMatchedBoundary_right_interior
    (code : Undec.Core.Holant.Source.MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (dart : Fin code.dartCount) (index : Fin (k - 1)) :
    (radialIndexedPortPairing code hwell k *
        radialIndexedBoundaryNext code hwell k)
        ((dart, ⟨index.val, by omega⟩), true) =
      (((code.rotationPermutation hwell).symm dart,
        ⟨index.val + 1, by omega⟩), false) := by
  simp only [Equiv.Perm.mul_apply,
    radialIndexedBoundaryNext_right_step code hwell k hk dart index]
  rfl

/-- An interior left port returns to the preceding layer's right
port at the rotated source dart. -/
theorem radialIndexedMatchedBoundary_left_interior
    (code : Undec.Core.Holant.Source.MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k)
    (dart : Fin code.dartCount) (index : Fin (k - 1)) :
    (radialIndexedPortPairing code hwell k *
        radialIndexedBoundaryNext code hwell k)
        ((dart, ⟨index.val + 1, by omega⟩), false) =
      ((code.rotation dart, ⟨index.val, by omega⟩), true) := by
  simp only [Equiv.Perm.mul_apply,
    radialIndexedBoundaryNext_left_step code hwell k hk dart index]
  rfl

end Undec.Core.Holant.Problem
