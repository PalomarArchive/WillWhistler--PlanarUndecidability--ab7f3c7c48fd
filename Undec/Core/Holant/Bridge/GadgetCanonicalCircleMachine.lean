module

public import Undec.Core.Holant.Bridge.GadgetCircleBudgetMachine

/-!
# Input-paid circle markers for a canonical positive challenge query

The canonical closed code starts with zero free circles. A fixed block of
physical markers for each original foreign vertex is therefore long enough
to pay for every final circle. The standard framed-list prefix machine
reads the final binary circle count and returns exactly that many frames.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Encoding

variable {d : ℕ} (P : Presentation d)
variable (newLeft newRight : List (Statement.Signature P.K d))

/-- Canonical extended-palette challenge inputs containing at least one
adjoined signature. -/
abbrev PositiveCanonicalInput :=
  {input : PlaneInput (P.extend newLeft newRight) //
    0 < foreignVertexCount P.palette
      (canonicalExtendedHost P newLeft newRight input).code}

noncomputable def positiveCanonicalInputBitEncoding :
    BitEncoding (PositiveCanonicalInput P newLeft newRight) :=
  (planeInputBitEncoding (P.extend newLeft newRight)).restrict
    (fun input => 0 < foreignVertexCount P.palette
      (canonicalExtendedHost P newLeft newRight input).code)

/-- Forget the positivity proof after constructing the canonical host. -/
def positiveCanonicalHost
    (input : PositiveCanonicalInput P newLeft newRight) :
    PositiveClosedPaletteHost P newLeft newRight :=
  ⟨canonicalExtendedHost P newLeft newRight input.val,
    input.property⟩

/-- Construct that positive host in polynomial time with no added bytes. -/
noncomputable def positiveCanonicalHostProgram :
    Program
      (PositiveCanonicalInput P newLeft newRight)
      (PositiveClosedPaletteHost P newLeft newRight)
      (positiveCanonicalInputBitEncoding P newLeft newRight)
      (positiveClosedPaletteHostBitEncoding P newLeft newRight) := by
  let raw := canonicalExtendedHostProgram P newLeft newRight
  let function := positiveCanonicalHost P newLeft newRight
  refine {
    run := function
    outputSize := ?_
    polytime := ?_
  }
  · exact PolynomialOutputSize.transport_encoding
      Subtype.val function (fun _ => rfl) (fun _ => rfl)
      raw.outputSize
  · exact PolytimeComputable.transport_encoding
      Subtype.val function (fun _ => rfl) (fun _ => rfl)
      raw.polytime

/-- The final binary circle count from a canonical positive query. -/
noncomputable def positiveCanonicalFinalCirclesProgram
    (family : FixedPaletteSubstitution P newLeft newRight) :
    Program (PositiveCanonicalInput P newLeft newRight) ℕ
      (positiveCanonicalInputBitEncoding P newLeft newRight)
      natBitEncoding :=
  (positiveFactorFinalCirclesProgram
    P newLeft newRight family).comp
      (positiveCanonicalHostProgram P newLeft newRight)

/-- Physical budget of `bound` frames per original foreign vertex. -/
noncomputable def positiveCanonicalCircleBudgetProgram
    (bound : ℕ) :
    Program (PositiveCanonicalInput P newLeft newRight)
      (List Unit)
      (positiveCanonicalInputBitEncoding P newLeft newRight)
      (listBitEncoding unitBitEncoding) :=
  (positiveHostCircleBudgetProgram
    P newLeft newRight bound).comp
      (positiveCanonicalHostProgram P newLeft newRight)

/-- Select exactly the final count from that input-paid physical budget. -/
noncomputable def positiveCanonicalCircleMarkersProgram
    (family : FixedPaletteSubstitution P newLeft newRight)
    (bound : ℕ) :
    Program (PositiveCanonicalInput P newLeft newRight)
      (List Unit)
      (positiveCanonicalInputBitEncoding P newLeft newRight)
      (listBitEncoding unitBitEncoding) :=
  (takeFramedList unitBitEncoding).comp
    ((positiveCanonicalFinalCirclesProgram
      P newLeft newRight family).fanout
        (positiveCanonicalCircleBudgetProgram
          P newLeft newRight bound))

/-- The selected marker list has exactly one frame per final circle. -/
theorem positiveCanonicalCircleMarkersProgram_length
    (family : FixedPaletteSubstitution P newLeft newRight)
    (bound : ℕ)
    (hbound : family.StructuralBound P newLeft newRight bound)
    (input : PositiveCanonicalInput P newLeft newRight) :
    ((positiveCanonicalCircleMarkersProgram
      P newLeft newRight family bound).run input).length =
        (positiveFactorFoldFinal P newLeft newRight family
          (positiveCanonicalHost P newLeft newRight input)).code.shape.circles := by
  let host := positiveCanonicalHost P newLeft newRight input
  let budget := (positiveCanonicalCircleBudgetProgram
    P newLeft newRight bound).run input
  let circles := (positiveCanonicalFinalCirclesProgram
    P newLeft newRight family).run input
  have hcircle := positiveFactorFoldOutput_circles_le
    P newLeft newRight family bound hbound host
  have hzero := canonicalExtendedHost_circles
    P newLeft newRight input.val
  have hbudget := positiveHostCircleBudgetProgram_length
    P newLeft newRight bound host
  have hle : circles ≤ budget.length := by
    change (positiveFactorFoldFinal P newLeft newRight
      family host).code.shape.circles ≤
        ((positiveHostCircleBudgetProgram
          P newLeft newRight bound).run host).length
    rw [hbudget]
    change (positiveFactorFoldOutput P newLeft newRight
      family host).1.2.code.shape.circles ≤
        bound * foreignVertexCount P.palette host.val.code
    change (positiveFactorFoldOutput P newLeft newRight
      family host).1.2.code.shape.circles ≤
        host.val.code.shape.circles +
          bound * foreignVertexCount P.palette host.val.code at hcircle
    change host.val.code.shape.circles = 0 at hzero
    omega
  change (budget.take circles).length = _
  rw [List.length_take, Nat.min_eq_left hle]
  rfl

end Undec.Core.Holant.Bridge
