module

public import Undec.Core.Holant.Problem.CountingTM2CanonicalBitIndex
public import Undec.Core.Holant.Problem.CountingTM2TransitionRelationCircuit
public import Undec.Core.Holant.Problem.CountingTM2InitialRelationCircuit
public import Undec.Core.Holant.Problem.CountingTM2TargetRowCircuit

/-!
# Semantic comparison with canonical tableau wires

The old local verifier formulas can be transported through the proved
row permutation. This proves their exact semantic meaning on canonical
row vectors and the bijection of input assignments. It is a semantic
bridge only: a physical source printer must generate formulas directly
from canonical coordinates rather than ask a TM2 to compute the old
width-dependent `Classical.choice` permutation.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.TM2CanonicalFormulaComparison

open Undec.Core.Holant.Problem.TM2CanonicalBitIndex
open Undec.Core.Holant.Problem.TM2FiniteBitCoding
open Undec.Core.Holant.Problem.TM2FiniteControlCircuit
open Undec.Core.Holant.Problem.TM2TransitionRelationCircuit
open Undec.Core.Holant.Problem.BooleanExpression

/-- The abstract old wire becomes the explicit canonical wire after
the row permutation. -/
theorem oldToCanonical_wire
    (tm : Turing.FinTM2)
    (palette : Palette tm) (width : ℕ)
    (bit : BitIndex tm width) :
    palette.oldToCanonical width (wire tm width bit) =
      palette.wire width bit := by
  letI : Fintype (BitIndex tm width) :=
    bitIndexFintype tm width
  simp [Palette.oldToCanonical, Palette.wire, wire]

/-- Reindex any old one-row expression into canonical row order. -/
noncomputable def canonicalRowFormula
    (tm : Turing.FinTM2)
    (palette : Palette tm) (width : ℕ)
    (expr : BooleanExpression (rowBits tm width)) :
    BooleanExpression (palette.dimension width) :=
  expr.reindex (palette.oldToCanonical width)

/-- Reindexing is exact on every Boolean row assignment. -/
theorem canonicalRowFormula_eval
    (tm : Turing.FinTM2)
    (palette : Palette tm) (width : ℕ)
    (expr : BooleanExpression (rowBits tm width))
    (old : Fin (rowBits tm width) → Bool) :
    (canonicalRowFormula tm palette width expr).eval
        (palette.toCanonical width old) =
      expr.eval old := by
  rw [canonicalRowFormula, reindex_eval]
  congr 1
  funext index
  simp [Palette.toCanonical]

/-- In particular, the transported formula sees exactly the same
actual bounded TM2 configuration. -/
theorem canonicalRowFormula_eval_vector
    (tm : Turing.FinTM2)
    (palette : Palette tm) (width : ℕ)
    (expr : BooleanExpression (rowBits tm width))
    (cfg : BoundedCfg tm width) :
    (canonicalRowFormula tm palette width expr).eval
        (palette.vector width cfg) =
      expr.eval (bitVector tm width cfg) := by
  rw [palette.vector_eq_toCanonical]
  exact canonicalRowFormula_eval tm palette width expr _

/-- Apply the old-to-canonical row permutation independently to both
halves of an adjacent-row input. -/
noncomputable def canonicalPairMap
    (tm : Turing.FinTM2)
    (palette : Palette tm) (width : ℕ) :
    Fin (rowBits tm width + rowBits tm width) →
      Fin (palette.dimension width +
        palette.dimension width) :=
  Fin.addCases
    (fun index => Fin.castAdd (palette.dimension width)
      (palette.oldToCanonical width index))
    (fun index => Fin.natAdd (palette.dimension width)
      (palette.oldToCanonical width index))

theorem canonicalPairMap_input
    (tm : Turing.FinTM2)
    (palette : Palette tm) (width : ℕ)
    (first second : Fin (rowBits tm width) → Bool) :
    Fin.append (palette.toCanonical width first)
        (palette.toCanonical width second) ∘
          canonicalPairMap tm palette width =
      Fin.append first second := by
  funext index
  refine Fin.addCases (motive := fun index =>
    (Fin.append (palette.toCanonical width first)
        (palette.toCanonical width second) ∘
          canonicalPairMap tm palette width) index =
      Fin.append first second index) ?_ ?_ index
  · intro wire
    simp [canonicalPairMap,
      Palette.toCanonical]
  · intro wire
    simp only [canonicalPairMap, Function.comp_apply,
      Fin.addCases_right, Fin.append_right,
      Palette.toCanonical, Equiv.symm_apply_apply]

/-- The existing adjacent-row relation, reindexed to canonical
coordinates, has identical truth value on every pair of row words. -/
theorem canonicalTransition_eval
    (tm : Turing.FinTM2)
    (palette : Palette tm) (width : ℕ)
    (first second : Fin (rowBits tm width) → Bool) :
    ((transitionFormula tm width).reindex
        (canonicalPairMap tm palette width)).eval
      (Fin.append (palette.toCanonical width first)
        (palette.toCanonical width second)) =
      (transitionFormula tm width).eval
        (Fin.append first second) := by
  rw [reindex_eval, canonicalPairMap_input]

/-- The canonical adjacent-row relation inherits the old local
transition theorem for genuine width-bounded configurations. -/
theorem canonicalTransition_correct
    (tm : Turing.FinTM2)
    (palette : Palette tm) (width : ℕ)
    (cfg next : BoundedCfg tm width)
    (hnext : next.val =
      Undec.Core.Holant.Problem.TM2DeterministicTableau.totalStep
        tm.step cfg.val) :
    ((transitionFormula tm width).reindex
        (canonicalPairMap tm palette width)).eval
      (Fin.append (palette.vector width cfg)
        (palette.vector width next)) = true := by
  rw [palette.vector_eq_toCanonical,
    palette.vector_eq_toCanonical,
    canonicalTransition_eval]
  exact transitionFormula_correct tm width cfg next hnext

end Undec.Core.Holant.Problem.TM2CanonicalFormulaComparison
