module

public import Undec.Core.Holant.Statement.LagrangeRecoveryVectorProgram
public import Undec.Core.Holant.Core.FiniteLagrangePowerRecovery
public import Undec.Core.Holant.Bridge.ChallengeReduction

/-!
# Semantic finite-query reduction for a supplied moment pencil

The nodes are a physically ordered list in one fixed presented field.
The query at exponent `k` returns the `k`th power moment of unknown
class counts. Lagrange coefficient rows recover those counts in the
same node order. A postprocessor specifies the desired natural answer.
This file assumes the planar queries and their moment equation; it
does not claim that a pencil or any query gadget is available.
-/

@[expose] public section

namespace Undec.Core.Holant.Reduction.Exact

open Undec.Core.Holant.Statement

variable {d : ℕ} (P : Presentation d)

/-- The already compiled fixed-field Lagrange machine inverts every
injective power-moment system in the supplied physical node order. -/
theorem Presentation.lagrangeRecoveryVector_exactMoments
    (nodes : List P.K) (hnodup : nodes.Nodup)
    (coefficients : Fin nodes.length → P.K) :
    P.lagrangeRecoveryVectorProgram.run
        (nodes, List.ofFn fun k : Fin nodes.length =>
          ∑ i : Fin nodes.length,
            coefficients i * (nodes.get i) ^ k.val) =
      List.ofFn coefficients := by
  let moment : Fin nodes.length → P.K :=
    fun k => ∑ i : Fin nodes.length,
      coefficients i * (nodes.get i) ^ k.val
  rw [P.lagrangeRecoveryVectorProgram_run_ofFn nodes moment]
  apply List.ofFn_inj.mpr
  funext i
  have hinjective : Function.Injective nodes.get :=
    List.nodup_iff_injective_get.mp hnodup
  have hlagrange := Undec.Core.Holant.lagrangePowerRecovery_eq_vandermondeInverse
    nodes.get hinjective moment
  have hrecover := Undec.Core.Holant.recover_coefficients_of_injectivePowerMoments
    nodes.get hinjective coefficients
  exact congrFun (hlagrange.trans hrecover) i

/-- A semantic reduction through an explicitly supplied planar moment
pencil. Query count is the length of the physical node list, and the
postprocessor sees the recovered class-count vector. -/
noncomputable def fixedFieldMomentPencilFiniteQuery
    (source : List Bool → ℕ)
    (nodes : List Bool → List P.K)
    (query : List Bool → ℕ → PlaneInput P)
    (coefficients : ∀ input : List Bool,
      Fin (nodes input).length → P.K)
    (post : List Bool → List P.K → ℕ)
    (hnodup : ∀ input, (nodes input).Nodup)
    (hquery : ∀ input (k : Fin (nodes input).length),
      Undec.Core.Holant.Bridge.planarHolantTarget P
          (query input k.val) =
        ∑ i : Fin (nodes input).length,
          coefficients input i *
            ((nodes input).get i) ^ k.val)
    (hpost : ∀ input,
      post input (List.ofFn (coefficients input)) =
        source input) :
    FiniteQuery source
      (Undec.Core.Holant.Bridge.planarHolantTarget P) where
  queries input := (List.range (nodes input).length).map
    (query input)
  recover input answers :=
    post input
      (P.lagrangeRecoveryVectorProgram.run (nodes input, answers))
  correct input := by
    let moments : Fin (nodes input).length → P.K :=
      fun k => ∑ i : Fin (nodes input).length,
        coefficients input i *
          ((nodes input).get i) ^ k.val
    have hanswers :
        ((List.range (nodes input).length).map
          (query input)).map
            (Undec.Core.Holant.Bridge.planarHolantTarget P) =
          List.ofFn moments := by
      apply List.ext_getElem
      · simp
      · intro index hfirst hsecond
        have hindex : index < (nodes input).length := by
          simpa using hfirst
        simpa [moments] using hquery input ⟨index, hindex⟩
    change post input
      (P.lagrangeRecoveryVectorProgram.run
        (nodes input,
          ((List.range (nodes input).length).map
            (query input)).map
              (Undec.Core.Holant.Bridge.planarHolantTarget P))) =
        source input
    rw [hanswers]
    rw [Presentation.lagrangeRecoveryVector_exactMoments
      P (nodes input) (hnodup input) (coefficients input)]
    exact hpost input

end Undec.Core.Holant.Reduction.Exact
