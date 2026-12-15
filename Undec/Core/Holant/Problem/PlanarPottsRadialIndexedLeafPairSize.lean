module

public import Undec.Core.Holant.Problem.PlanarPottsRadialIndexedLeafPairs

/-!
# Public size of the indexed radial leaf-pair list

Each source dart and width index contributes one numeric pair. Both
entries lie in the repeated tile base's numbered dart interval.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

open Undec.Core.Holant.Source

local notation "N" => natBitEncoding
local notation "Sites" => prodBitEncoding N N

/-- Numeric endpoint row consumed by the costed corner-list machine. -/
noncomputable def radialIndexedLeafPairNumbers
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k) : List (ℕ × ℕ) :=
  (radialIndexedLeafPairs code hwell k hk).map fun pair =>
    (pair.1.val, pair.2.val)

@[simp] theorem radialIndexedLeafPairNumbers_length
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k) :
    (radialIndexedLeafPairNumbers code hwell k hk).length =
      code.dartCount * k := by
  simp [radialIndexedLeafPairNumbers,
    radialIndexedLeafPairs_length]

/-- The complete framed pair list has a quadratic bound in its dart
interval and linear bound in its source-paid number of pairs. -/
theorem radialIndexedLeafPairNumbers_size_le
    (code : MapCode) (hwell : code.WellFormed)
    (k : ℕ) (hk : 0 < k) :
    (listBitEncoding Sites).size
      (radialIndexedLeafPairNumbers code hwell k hk) ≤
      2 * ((code.dartCount * k) *
        (3 * (code.edgeCount * RadialTileDartCount k) + 2) + 1) := by
  let D := code.edgeCount * RadialTileDartCount k
  have hbound : ∀ value ∈
      radialIndexedLeafPairNumbers code hwell k hk,
      (Sites).size value ≤ 3 * D + 1 := by
    intro value hvalue
    obtain ⟨pair, _, rfl⟩ := List.mem_map.mp hvalue
    have hfirst : pair.1.val < D := by
      simpa only [D, repeatedRadialTileMapCode_dartCount] using
        pair.1.isLt
    have hsecond : pair.2.val < D := by
      simpa only [D, repeatedRadialTileMapCode_dartCount] using
        pair.2.isLt
    simp only [prodBitEncoding_size]
    rw [natBitEncoding_size_eq_natSize,
      natBitEncoding_size_eq_natSize]
    have ha := natSize_le_self pair.1.val
    have hb := natSize_le_self pair.2.val
    omega
  have h := listBitEncoding_size_le Sites
    (radialIndexedLeafPairNumbers code hwell k hk)
    (3 * D + 1) hbound
  simpa only [radialIndexedLeafPairNumbers_length,
    D] using h

end Undec.Core.Holant.Problem
