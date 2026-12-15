module

public import Undec.Core.Holant.Source.MapFiniteCornerJoinSafeWalk
public import Undec.Core.Holant.Source.MapVertexJoinConnectivity

/-!
# Connectivity preserved by a fixed-carrier vertex join

The selected vertices are distinct, so a corner join merges them and
cannot disconnect two darts that were already connected.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.FixedDartMap

theorem join_connected_of_connected
    {n : ℕ} (state : FixedDartMap n)
    (hwell : state.val.WellFormed)
    (site : Fin n × Fin n) (left right : Fin n)
    (hseparate :
      ¬(state.val.rotationPermutation hwell).SameCycle
        (Fin.cast state.property.symm site.1)
        (Fin.cast state.property.symm site.2))
    (hconnected :
      (state.val.componentPermutationSystem hwell).Connected
        (Fin.cast state.property.symm left)
        (Fin.cast state.property.symm right)) :
    ((state.join site).val.componentPermutationSystem
      (state.join_wellFormed hwell site)).Connected
        (Fin.cast (state.join site).property.symm left)
        (Fin.cast (state.join site).property.symm right) := by
  rcases state with ⟨code, hcount⟩
  cases hcount
  exact code.componentConnected_joinVertexCorners_of_connected
    hwell site.1 site.2 left right hseparate hconnected

end Undec.Core.Holant.Source.FixedDartMap
