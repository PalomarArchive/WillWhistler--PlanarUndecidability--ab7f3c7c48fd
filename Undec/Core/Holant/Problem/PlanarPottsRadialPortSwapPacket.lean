module

public import Undec.Core.Holant.Problem.PlanarPottsRadialRepeatedBoundaryIndex
public import Undec.Core.Holant.Source.PermutationFreshSwapFold
public import Mathlib.Tactic

/-!
# Source-rotation packet on radial boundary ports

Each source dart and width index supplies one left-to-right port pair.
The packet uses every typed port exactly once, so its output-swap fold
is the source-indexed perfect matching.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source
open Undec.Core.Holant.Source.Permutation
open Equiv Equiv.Perm

/-- One source rotation pair on typed compact ports. -/
def radialIndexedPortPair
    (code : MapCode) (k : ℕ)
    (site : Fin code.dartCount × Fin k) :
    RadialIndexedPort code k × RadialIndexedPort code k :=
  ((site, false), ((code.rotation site.1, site.2), true))

/-- Enumerate the compact source rotation pairs in the same order as
the actual physical leaf joins. -/
def radialIndexedPortPairs
    (code : MapCode) (k : ℕ) :
    List (RadialIndexedPort code k × RadialIndexedPort code k) :=
  List.ofFn (fun number : Fin (code.dartCount * k) =>
    radialIndexedPortPair code k (finProdFinEquiv.symm number))

/-- Distinct entries of the compact packet have disjoint endpoints. -/
theorem radialIndexedPortPairs_pairwise
    (code : MapCode) (hwell : code.WellFormed) (k : ℕ) :
    (radialIndexedPortPairs code k).Pairwise FreshPair := by
  rw [radialIndexedPortPairs, List.pairwise_ofFn]
  intro first second hlt
  let e := finProdFinEquiv (m := code.dartCount) (n := k)
  let a := e.symm first
  let b := e.symm second
  have hne : first ≠ second := ne_of_lt hlt
  have hab : a ≠ b := by
    intro heq
    exact hne (e.symm.injective heq)
  change FreshPair (radialIndexedPortPair code k a)
    (radialIndexedPortPair code k b)
  dsimp [FreshPair, radialIndexedPortPair]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro heq
    exact hab (congrArg Prod.fst heq).symm
  · intro heq
    cases congrArg Prod.snd heq
  · intro heq
    cases congrArg Prod.snd heq
  · intro heq
    have hp := congrArg Prod.fst heq
    apply hab
    apply Prod.ext
    · exact hwell.1.1 (congrArg Prod.fst hp).symm
    · exact (congrArg Prod.snd hp).symm

/-- Each listed compact pair is an actual physical leaf pair after
applying the source-indexed leaf embedding. -/
theorem radialIndexedPortPairs_map_leaf
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k) :
    (radialIndexedPortPairs code k).map (fun pair =>
      (radialSourceIndexedLeaf code hwell k hk pair.1,
       radialSourceIndexedLeaf code hwell k hk pair.2)) =
      radialIndexedLeafPairs code hwell k hk := by
  simp [radialIndexedPortPairs, radialIndexedLeafPairs,
    radialIndexedPortPair, radialIndexedLeafPair, List.map_ofFn]
  rfl

/-- The output-swap packet is exactly the perfect matching of all
source-indexed radial ports. -/
theorem radialIndexedPortPairs_swapFold_eq_pairing
    (code : MapCode) (hwell : code.WellFormed) (k : ℕ) :
    swapFoldFrom (1 : Equiv.Perm (RadialIndexedPort code k))
      (radialIndexedPortPairs code k) =
        radialIndexedPortPairing code hwell k := by
  have hfresh := radialIndexedPortPairs_pairwise code hwell k
  apply Equiv.ext
  intro port
  rcases port with ⟨⟨dart, index⟩, side⟩
  cases side
  · let site : Fin code.dartCount × Fin k := (dart, index)
    have hmem : radialIndexedPortPair code k site ∈
        radialIndexedPortPairs code k := by
      apply List.mem_ofFn.mpr
      exact ⟨finProdFinEquiv site, by simp [radialIndexedPortPair]⟩
    have h := swapFoldFrom_apply_of_selected
      (1 : Equiv.Perm (RadialIndexedPort code k))
      (radialIndexedPortPairs code k) hfresh
      (radialIndexedPortPair code k site) hmem
      ((dart, index), false) rfl
    calc
      swapFoldFrom (1 : Equiv.Perm (RadialIndexedPort code k))
          (radialIndexedPortPairs code k) ((dart, index), false) =
        ((code.rotation dart, index), true) := by
          simpa [radialIndexedPortPair, site] using h
      _ = radialIndexedPortPairing code hwell k
          ((dart, index), false) := rfl
  · let site : Fin code.dartCount × Fin k :=
      ((code.rotationPermutation hwell).symm dart, index)
    have hmem : radialIndexedPortPair code k site ∈
        radialIndexedPortPairs code k := by
      apply List.mem_ofFn.mpr
      exact ⟨finProdFinEquiv site, by simp [radialIndexedPortPair]⟩
    have hrot : code.rotation
        ((code.rotationPermutation hwell).symm dart) = dart := by
      simpa only [code.rotationPermutation_apply] using
        (code.rotationPermutation hwell).apply_symm_apply dart
    have htarget : ((dart, index), true) =
        (radialIndexedPortPair code k site).2 := by
      simp [radialIndexedPortPair, site, hrot]
    have h := swapFoldFrom_apply_of_selected_second
      (1 : Equiv.Perm (RadialIndexedPort code k))
      (radialIndexedPortPairs code k) hfresh
      (radialIndexedPortPair code k site) hmem
      ((dart, index), true) (by simpa using htarget)
    calc
      swapFoldFrom (1 : Equiv.Perm (RadialIndexedPort code k))
          (radialIndexedPortPairs code k) ((dart, index), true) =
        (((code.rotationPermutation hwell).symm dart, index), false) := by
          simpa [radialIndexedPortPair, site] using h
      _ = radialIndexedPortPairing code hwell k
          ((dart, index), true) := rfl

/-- Applying the packet to the compact boundary successor gives the
matched boundary permutation counted by the all-width theorem. -/
theorem radialIndexedPortPairs_boundarySwapFold
    (code : MapCode) (hwell : code.WellFormed) (k : ℕ) :
    swapFoldFrom (radialIndexedBoundaryNext code hwell k)
      (radialIndexedPortPairs code k) =
      radialIndexedPortPairing code hwell k *
        radialIndexedBoundaryNext code hwell k := by
  calc
    swapFoldFrom (radialIndexedBoundaryNext code hwell k)
        (radialIndexedPortPairs code k) =
      swapFoldFrom (1 * radialIndexedBoundaryNext code hwell k)
        (radialIndexedPortPairs code k) := by rw [one_mul]
    _ = swapFoldFrom (1 : Equiv.Perm (RadialIndexedPort code k))
          (radialIndexedPortPairs code k) *
            radialIndexedBoundaryNext code hwell k :=
      swapFoldFrom_mul_right _ _ _
    _ = radialIndexedPortPairing code hwell k *
          radialIndexedBoundaryNext code hwell k := by
      rw [radialIndexedPortPairs_swapFold_eq_pairing]

end Undec.Core.Holant.Problem
