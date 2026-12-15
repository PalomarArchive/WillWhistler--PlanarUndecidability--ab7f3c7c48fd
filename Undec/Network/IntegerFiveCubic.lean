module

public import Undec.Statement.Defs

/-! The real ternary constraint used for the hard side of Theorem 9.20. -/

@[expose] public section

namespace Undec.IntegerFiveValues

open scoped BigOperators

/-- The signed difference of the two cubic characters on the three-value block. -/
def cubicEntry (x : Fin 3 → Fin 5) : ℤ :=
  if ∀ i, 2 ≤ (x i).val then
    if (∑ i, (x i).val) % 3 = 1 then 1
    else if (∑ i, (x i).val) % 3 = 2 then -1 else 0
  else 0

/-- The cubic has integer entries, interpreted in the coefficient field. -/
def cubicTensor (K : Type) [Ring K] : Signature K 5 :=
  ⟨3, fun x => (cubicEntry x : K)⟩

end Undec.IntegerFiveValues
