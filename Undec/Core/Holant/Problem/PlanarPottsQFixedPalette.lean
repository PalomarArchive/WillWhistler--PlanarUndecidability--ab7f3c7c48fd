module

public import Undec.Core.Holant.Problem.PlanarPottsDartExpansionGeometry
public import Undec.Core.Holant.Problem.PlanarPottsDartExpansionIncidence

/-!
# The fixed q-state bipartite Potts palette

The existing public dart expansion is geometric and independent of
the spin domain. For any fixed finite q and exact edge weight v, its
left ternary vertices copy a q-state spin, its right binary identity
vertices pass spins along rotation steps, and its right interaction
vertices carry the Potts matrix. The palette has four signatures,
independent of the input map size and vertex degrees.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.Potts

open Undec.Core.Holant.Statement
open scoped Classical

def QUniform {q arity : ℕ} (colours : Fin arity → Fin q) : Prop :=
  ∀ first second, colours first = colours second

/-- Equality on every ordered port of a q-state tensor, including
the vacuous nullary case. -/
noncomputable def qEqualitySignature
    {K : Type} [CommSemiring K] (q arity : ℕ) :
    Statement.Signature K q where
  arity := arity
  table colours :=
    if QUniform colours then 1 else 0

/-- The q-state Potts edge interaction at one fixed exact weight. -/
noncomputable def qInteractionSignature
    {K : Type} [CommSemiring K] (q : ℕ) (v : K) :
    Statement.Signature K q where
  arity := 2
  table colours :=
    if colours 0 = colours 1 then 1 + v else 1

/-- One fixed bipartite palette for all public planar-map inputs.
Left labels are unary and ternary equality; right labels are the
Potts interaction and binary equality. -/
noncomputable def qFixedPalette
    {K : Type} [CommSemiring K] (q : ℕ) (v : K) :
    Palette K q where
  left := [qEqualitySignature q 1, qEqualitySignature q 3]
  right := [qInteractionSignature q v, qEqualitySignature q 2]

theorem dartExpansionCode_qWellFormed
    {K : Type} [CommSemiring K]
    (q : ℕ) (v : K) (input : PlanarPottsInput) :
    (dartExpansionCode input).WellFormed
      (qFixedPalette q v) := by
  refine ⟨?_, ?_, dartExpansionCode_left_count_one input,
    dartExpansionCode_right_count_one input⟩
  · intro row hrow
    change row ∈ List.ofFn (dartLeftRow input) at hrow
    obtain ⟨dart, rfl⟩ := List.mem_ofFn.mp hrow
    refine ⟨by simp [dartLeftRow, qFixedPalette], ?_⟩
    rfl
  · intro row hrow
    change row ∈ List.ofFn (rotationIdentityRow input.val) ++
      (edgeRepresentatives input.val).map
        (pairedInteractionRow input.val) at hrow
    rcases List.mem_append.mp hrow with hidentity | hinteraction
    · obtain ⟨dart, rfl⟩ := List.mem_ofFn.mp hidentity
      refine ⟨by simp [rotationIdentityRow, qFixedPalette], ?_⟩
      rfl
    · obtain ⟨dart, _, rfl⟩ := List.mem_map.mp hinteraction
      refine ⟨by simp [pairedInteractionRow, qFixedPalette], ?_⟩
      rfl

/-- A supplied exact presentation whose palette is this fixed q-state
palette accepts the same certified plane code. -/
noncomputable def qDartExpansionPlaneInput
    {q : ℕ} (P : Presentation q) (v : P.K)
    (hpalette : P.palette = qFixedPalette q v)
    (input : PlanarPottsInput) : PlaneInput P :=
  ⟨dartExpansionCode input,
    ⟨by
      rw [hpalette]
      exact dartExpansionCode_qWellFormed q v input,
     dartExpansionCode_isPlane input⟩⟩

@[simp] theorem qDartExpansionPlaneInput_code
    {q : ℕ} (P : Presentation q) (v : P.K)
    (hpalette : P.palette = qFixedPalette q v)
    (input : PlanarPottsInput) :
    (qDartExpansionPlaneInput P v hpalette input).val =
      dartExpansionCode input := rfl

end Undec.Core.Holant.Problem.Potts
