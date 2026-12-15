module

public import Undec.Core.Holant.Bridge.CertifiedFiniteProduct

/-!
# Costed product of gadget correction factors

The complete substitution fold emits factors from a finite vocabulary
but its public state stores them as ordinary field values. The proof of
membership restores those certificates without changing any encoded
factor word. The generic finite-vocabulary product TM2 then multiplies
the list and returns the exact projective correction scalar.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Encoding

variable {d : ℕ} (P : Presentation d)
variable (newLeft newRight : List (Statement.Signature P.K d))
variable (family : FixedPaletteSubstitution P newLeft newRight)

/-- Give each semantically produced factor its fixed-vocabulary proof. -/
noncomputable def positiveFactorWeights
    (input : PositiveClosedPaletteHost P newLeft newRight) :
    List (FiniteWeight P
      (guardedFactorVocabulary P newLeft newRight family)) := by
  classical
  let factors := (positiveFactorFoldOutput
    P newLeft newRight family input).2
  exact factors.pmap
    (fun factor hfactor =>
      (⟨factor, hfactor⟩ : FiniteWeight P
        (guardedFactorVocabulary P newLeft newRight family)))
    (by
      intro factor hfactor
      rcases positiveFactorFoldOutput_factors_mem
        P newLeft newRight family input factor hfactor with
        hone | htable
      · subst factor
        simp [guardedFactorVocabulary]
      · simp [guardedFactorVocabulary, htable])

/-- Proof restoration retains the exact ordered list of values. -/
theorem positiveFactorWeights_values
    (input : PositiveClosedPaletteHost P newLeft newRight) :
    (positiveFactorWeights P newLeft newRight
      family input).map Subtype.val =
      (positiveFactorFoldOutput
        P newLeft newRight family input).2 := by
  classical
  unfold positiveFactorWeights
  rw [List.map_pmap]
  simp [List.pmap_eq_map]

/-- Restore finite-vocabulary proofs with the same framed factor bytes. -/
noncomputable def positiveFactorWeightsProgram :
    Program
      (PositiveClosedPaletteHost P newLeft newRight)
      (List (FiniteWeight P
        (guardedFactorVocabulary P newLeft newRight family)))
      (positiveClosedPaletteHostBitEncoding P newLeft newRight)
      (listBitEncoding
        (finiteWeightEncoding P
          (guardedFactorVocabulary P newLeft newRight family))) := by
  let W := guardedFactorVocabulary P newLeft newRight family
  let V := valueBitEncoding P
  let L := listBitEncoding V
  let A := prodBitEncoding
    (positiveClosedPaletteHostBitEncoding P newLeft newRight)
    (closedPalettePlaneCodeBitEncoding
      (P.palette.extend newLeft newRight))
  let raw : Program
      (PositiveClosedPaletteHost P newLeft newRight)
      (List P.K)
      (positiveClosedPaletteHostBitEncoding P newLeft newRight)
      L :=
    (projectSecond A L).comp
      (positiveFactorFoldProgram P newLeft newRight family)
  let function := positiveFactorWeights P newLeft newRight family
  have houtput (input : PositiveClosedPaletteHost
      P newLeft newRight) :
      L.encode (raw.run input) =
        (listBitEncoding (finiteWeightEncoding P W)).encode
          (function input) := by
    have hrun := positiveFactorFoldProgram_run
      P newLeft newRight family input
    have hwords := listBitEncoding_encode_map_of_encode_eq
      (finiteWeightEncoding P W) V Subtype.val
      (fun _ => rfl) (function input)
    rw [positiveFactorWeights_values] at hwords
    change L.encode
        ((positiveFactorFoldProgram
          P newLeft newRight family).run input).2 = _
    rw [hrun]
    exact hwords
  refine {
    run := function
    outputSize := ?_
    polytime := ?_
  }
  · exact PolynomialOutputSize.transport_encoding
      id function (fun _ => rfl) houtput raw.outputSize
  · exact PolytimeComputable.transport_encoding
      id function (fun _ => rfl) houtput raw.polytime

/-- A standard polynomial-time TM2 multiplies every inverse scalar
recorded by the completed substitution fold. -/
noncomputable def positiveFactorProductProgram :
    Program
      (PositiveClosedPaletteHost P newLeft newRight) P.K
      (positiveClosedPaletteHostBitEncoding P newLeft newRight)
      (valueBitEncoding P) :=
  (certifiedFiniteListProductProgram P
    (guardedFactorVocabulary P newLeft newRight family)).comp
      (positiveFactorWeightsProgram P newLeft newRight family)

@[simp]
theorem positiveFactorProductProgram_run
    (input : PositiveClosedPaletteHost P newLeft newRight) :
    (positiveFactorProductProgram
      P newLeft newRight family).run input =
      (positiveFactorFoldOutput
        P newLeft newRight family input).2.prod := by
  simp only [positiveFactorProductProgram, Program.comp_run,
    certifiedFiniteListProductProgram_run]
  change ((positiveFactorWeights
    P newLeft newRight family input).map Subtype.val).prod = _
  rw [positiveFactorWeights_values]

end Undec.Core.Holant.Bridge
