module

public import Undec.Core.Holant.Problem.PlanarPottsFlowTransform
public import Mathlib.Tactic

/-!
# Edge count and selected degree of the stretched radial construction

Each of the `2k(k+1)N` red edges becomes a path of length `4k²N`.
The `4k²N` blue edges retain length one.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem

/-- Length assigned to each original red edge. -/
def pottsE5RedPathLength (k sourceEdges : ℕ) : ℕ :=
  4 * k ^ 2 * sourceEdges

/-- Number of edges after every red edge is stretched. -/
def pottsE5StretchedEdgeCount (k sourceEdges : ℕ) : ℕ :=
  4 * k ^ 2 * sourceEdges +
    2 * k * (k + 1) * sourceEdges *
      pottsE5RedPathLength k sourceEdges

theorem pottsE5RedPathLength_pos
    (k sourceEdges : ℕ) (hk : 0 < k)
    (hsource : 0 < sourceEdges) :
    0 < pottsE5RedPathLength k sourceEdges := by
  unfold pottsE5RedPathLength
  positivity

/-- Subdividing every compact red edge `m-1` times gives the
stretched edge count. -/
theorem pottsE5StretchedEdgeCount_from_compact
    (k sourceEdges : ℕ) (hk : 0 < k)
    (hsource : 0 < sourceEdges) :
    sourceEdges * (6 * k * k + 2 * k) +
      (2 * k * (k + 1) * sourceEdges) *
        (pottsE5RedPathLength k sourceEdges - 1) =
      pottsE5StretchedEdgeCount k sourceEdges := by
  let m := pottsE5RedPathLength k sourceEdges
  have hm : 1 ≤ m :=
    pottsE5RedPathLength_pos k sourceEdges hk hsource
  have hsub : m - 1 + 1 = m := Nat.sub_add_cancel hm
  have hmul :
      (2 * k * (k + 1) * sourceEdges) +
        (2 * k * (k + 1) * sourceEdges) * (m - 1) =
      (2 * k * (k + 1) * sourceEdges) * m := by
    calc
      _ = (2 * k * (k + 1) * sourceEdges) *
          ((m - 1) + 1) := by ring
      _ = (2 * k * (k + 1) * sourceEdges) * m := by rw [hsub]
  change sourceEdges * (6 * k * k + 2 * k) +
      (2 * k * (k + 1) * sourceEdges) * (m - 1) =
    4 * k ^ 2 * sourceEdges +
      2 * k * (k + 1) * sourceEdges * m
  nlinarith [hmul]

/-- The selected coefficient is below the stretched map's edge
degree by exactly half the blue edge count. -/
theorem pottsE5FlowTargetDegree_add_blueHalf
    (k sourceEdges : ℕ) :
    pottsE5FlowTargetDegree k sourceEdges +
      2 * k ^ 2 * sourceEdges =
      pottsE5StretchedEdgeCount k sourceEdges := by
  unfold pottsE5FlowTargetDegree pottsE5StretchedEdgeCount
    pottsE5RedPathLength
  ring

theorem pottsE5FlowTargetDegree_lt_stretchedEdges
    (k sourceEdges : ℕ) (hk : 0 < k)
    (hsource : 0 < sourceEdges) :
    pottsE5FlowTargetDegree k sourceEdges <
      pottsE5StretchedEdgeCount k sourceEdges := by
  have hpositive : 0 < 2 * k ^ 2 * sourceEdges := by positivity
  have hsum := pottsE5FlowTargetDegree_add_blueHalf
    k sourceEdges
  omega

end Undec.Core.Holant.Problem
