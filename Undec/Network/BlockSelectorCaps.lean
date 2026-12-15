module

public import Undec.Network.BlockSelector
public import Undec.Network.EqualityLoopHard

/-! Closing the two selecting pairs of a block selector by binary equalities. -/

@[expose] public section

namespace Undec.Network.BlockSelector

open EqualitySelectorClosure (payload)
open scoped BigOperators

variable {q : ℕ} {K : Type} [CommSemiring K]

/-- The indicated two equality vertices expose the loop with the product of the two block sizes. -/
theorem complete {p : Palette K q} {c : Code} (first second : Finset (Fin q)) (scalar : K)
    (realizes : c.Realizes p (fun a => scalar * (selector K first second).table a))
    (j : Fin p.right.length) (binary : p.right.get j = equality K q 2) :
    ((c.closeBoundaryTail 6 j.val).closeBoundaryTail 4 j.val).Realizes p
      (fun a => (scalar * ((first.card : K) * second.card)) * (payload K q).table a) := by
  let firstClose := realizes.closeEquality (n := 6) j binary
  let secondClose := firstClose.closeEquality (n := 4) j binary
  apply secondClose.congr
  intro a
  change Fin 4 → Fin q at a
  have append_pairs (x y : Fin q) :
      Fin.append (m := 6) (n := 2) (Fin.append (m := 4) (n := 2) a (fun _ => x)) (fun _ => y) =
        Fin.append a ![x, x, y, y] := by
    funext i
    fin_cases i <;> rfl
  simp only [← Finset.mul_sum, append_pairs, mul_assoc]
  simpa only [mul_assoc] using congrArg (scalar * ·) (selector_joined_pairs K first second a)

end Undec.Network.BlockSelector
