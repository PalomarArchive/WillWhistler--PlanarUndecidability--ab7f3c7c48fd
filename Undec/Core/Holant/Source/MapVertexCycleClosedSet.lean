module

public import Undec.Core.Holant.Source.MapVertexCornerJoin

/-!
# Small closed-set certificates for distinct map vertices

A short explicit rotation cycle is enough to separate two darts. This
avoids deciding an orbit relation across the entire carrier of a large
physical map.
-/

@[expose] public section

namespace Undec.Core.Holant.Source

namespace MapCode

/-- If a finite dart set contains the first site, is closed under the
vertex rotation, and excludes the second site, the sites are on
different vertices. -/
theorem not_sameVertex_of_closedFinset
    (code : MapCode) (hwell : code.WellFormed)
    (first second : Fin code.dartCount)
    (darts : Finset (Fin code.dartCount))
    (hfirst : first ∈ darts)
    (hclosed : ∀ dart ∈ darts, code.rotation dart ∈ darts)
    (hsecond : second ∉ darts) :
    ¬(code.rotationPermutation hwell).SameCycle first second := by
  intro hsame
  obtain ⟨count, hpower⟩ := hsame.exists_nat_pow_eq
  have hmem : ∀ count : ℕ,
      ((code.rotationPermutation hwell) ^ count) first ∈ darts := by
    intro count
    induction count with
    | zero => simpa using hfirst
    | succ count ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact hclosed _ ih
  exact hsecond (hpower ▸ hmem count)

end MapCode

end Undec.Core.Holant.Source
