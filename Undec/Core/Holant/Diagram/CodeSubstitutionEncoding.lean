module

public import Undec.Core.Holant.Diagram.CodeEncoding
public import Undec.Core.Holant.Diagram.CodeOrientedSubstitution
public import Undec.Core.Holant.Diagram.CodeBoundaryRelabelDenotation
public import Undec.Core.Holant.Diagram.CodeGlueFoldSize
public import Undec.Core.Holant.Diagram.CodeWellFormedCounts

/-!
# Encoded size of vertex substitution

The substitution code is an excision, disjoint union and complete interface
fold. Its output bit length is bounded directly from structural counts, so
the polynomial degree does not compound across those implementation steps.
This is a representation-size result, not a machine-time certificate.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.ShapeCode

/-- The selected vertex's arity is among the host's stored port slots. -/
private theorem arity_le_portCount
    (host : ShapeCode) (removed : Fin host.vertexCount) :
    host.arity removed ≤ host.portCount := by
  unfold portCount
  exact Finset.single_le_sum
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ removed)

private theorem bitEncoding_size_substitute_le_of_tableBudgets
    (host : ShapeCode) (hhost : host.WellFormed)
    (removed : Fin host.vertexCount)
    (gadget : ShapeCode) (hgadget : gadget.WellFormed)
    (hinterface : gadget.boundaryCount = host.arity removed)
    (hostBudget gadgetBudget : ℕ)
    (hhostSize : host.flagCount + host.vertexCount +
      host.boundaryCount + host.portCount +
      natBitEncoding.size host.circles ≤ hostBudget)
    (hgadgetSize : gadget.flagCount + gadget.vertexCount +
      gadget.boundaryCount + gadget.portCount +
      natBitEncoding.size gadget.circles ≤ gadgetBudget) :
    bitEncoding.size
        (host.substitute hhost removed gadget hgadget hinterface) ≤
      27000 * (hostBudget + gadgetBudget + 1) ^ 3 := by
  let result := host.substitute hhost removed gadget hgadget hinterface
  let s := hostBudget + gadgetBudget
  have harity := arity_le_portCount host removed
  have hports : result.portCount ≤ result.flagCount :=
    portCount_le_flagCount result
      (substitute_wellFormed host hhost removed gadget hgadget hinterface)
  have hcircles0 := InterfaceCode.glueInterface_circles_le
    (prepareSubstitution host hhost removed gadget hgadget hinterface)
  have hcircles :
      result.circles ≤
        host.circles + gadget.circles + host.arity removed := by
    change result.circles ≤
      ((host.exciseVertex hhost removed).disjointUnion gadget).circles +
        host.arity removed at hcircles0
    simpa only [disjointUnion_circles, exciseVertex_circles,
      HalfEdge.exciseVertex_circles, structuralDiagram, denote_circles]
      using hcircles0
  have hcircleBits :
      natBitEncoding.size result.circles ≤
        natBitEncoding.size host.circles +
        natBitEncoding.size gadget.circles + host.portCount + 2 := by
    calc
      natBitEncoding.size result.circles ≤
          natBitEncoding.size
            (host.circles + gadget.circles + host.arity removed) :=
        natBitEncoding_size_mono hcircles
      _ ≤ natBitEncoding.size (host.circles + gadget.circles) +
            natBitEncoding.size (host.arity removed) + 1 :=
        natBitEncoding_size_add_le _ _
      _ ≤ natBitEncoding.size host.circles +
            natBitEncoding.size gadget.circles +
            natBitEncoding.size (host.arity removed) + 2 := by
        have h := natBitEncoding_size_add_le host.circles gadget.circles
        omega
      _ ≤ natBitEncoding.size host.circles +
            natBitEncoding.size gadget.circles + host.portCount + 2 := by
        have hsize : natBitEncoding.size (host.arity removed) ≤
            host.arity removed := by
          rw [natBitEncoding_size_eq_natSize]
          exact natSize_le_self _
        omega
  have hbudget :
      result.flagCount + result.vertexCount +
        result.boundaryCount + result.portCount +
        natBitEncoding.size result.circles + 1 ≤ 2 * s + 3 := by
    have hflag : result.flagCount =
        host.flagCount + gadget.flagCount - 2 * host.arity removed :=
      substitute_flagCount host hhost removed gadget hgadget hinterface
    have hvertex : result.vertexCount =
        (host.vertexCount - 1) + gadget.vertexCount :=
      substitute_vertexCount host hhost removed gadget hgadget hinterface
    have hboundary : result.boundaryCount = host.boundaryCount :=
      substitute_boundaryCount host hhost removed gadget hgadget hinterface
    simp only [s]
    omega
  have hlinear : 2 * s + 3 ≤ 3 * (s + 1) := by omega
  calc
    bitEncoding.size result ≤
        1000 * (result.flagCount + result.vertexCount +
          result.boundaryCount + result.portCount +
          natBitEncoding.size result.circles + 1) ^ 3 :=
      bitEncoding_size_le_cubic_tableBits result
    _ ≤ 1000 * (2 * s + 3) ^ 3 :=
      Nat.mul_le_mul_left 1000 (Nat.pow_le_pow_left hbudget 3)
    _ ≤ 1000 * (3 * (s + 1)) ^ 3 :=
      Nat.mul_le_mul_left 1000 (Nat.pow_le_pow_left hlinear 3)
    _ = 27000 * (hostBudget + gadgetBudget + 1) ^ 3 := by
      simp only [s]
      ring

/-- A complete substitution has cubic bit length in the sum of its two
encoded input shapes. -/
theorem bitEncoding_size_substitute_le
    (host : ShapeCode) (hhost : host.WellFormed)
    (removed : Fin host.vertexCount)
    (gadget : ShapeCode) (hgadget : gadget.WellFormed)
    (hinterface : gadget.boundaryCount = host.arity removed) :
    bitEncoding.size
        (host.substitute hhost removed gadget hgadget hinterface) ≤
      27000 * (bitEncoding.size host + bitEncoding.size gadget + 1) ^ 3 :=
  bitEncoding_size_substitute_le_of_tableBudgets
    host hhost removed gadget hgadget hinterface
    (bitEncoding.size host) (bitEncoding.size gadget)
    (tableItemCount_add_circleBits_le_bitEncoding_size host)
    (tableItemCount_add_circleBits_le_bitEncoding_size gadget)

/-- Reversing the gadget's boundary before insertion has the same cubic
bound in the original two encoded shapes. -/
theorem bitEncoding_size_substituteReversedBoundary_le
    (host : ShapeCode) (hhost : host.WellFormed)
    (removed : Fin host.vertexCount)
    (gadget : ShapeCode) (hgadget : gadget.WellFormed)
    (hinterface : gadget.boundaryCount = host.arity removed) :
    bitEncoding.size
        (host.substituteReversedBoundary hhost removed
          gadget hgadget hinterface) ≤
      27000 * (bitEncoding.size host + bitEncoding.size gadget + 1) ^ 3 := by
  have hreverseBudget :
      gadget.reverseBoundary.flagCount +
        gadget.reverseBoundary.vertexCount +
        gadget.reverseBoundary.boundaryCount +
        gadget.reverseBoundary.portCount +
        natBitEncoding.size gadget.reverseBoundary.circles ≤
          bitEncoding.size gadget := by
    simpa only [reverseBoundary, relabelBoundary_flagCount,
      relabelBoundary_vertexCount, relabelBoundary_boundaryCount,
      relabelBoundary_portCount, relabelBoundary_circles]
      using tableItemCount_add_circleBits_le_bitEncoding_size gadget
  have hinterfaceReverse :
      gadget.reverseBoundary.boundaryCount = host.arity removed := by
    simpa only [reverseBoundary, relabelBoundary_boundaryCount]
      using hinterface
  exact bitEncoding_size_substitute_le_of_tableBudgets
    host hhost removed gadget.reverseBoundary
    (gadget.reverseBoundary_wellFormed hgadget) hinterfaceReverse
    (bitEncoding.size host) (bitEncoding.size gadget)
    (tableItemCount_add_circleBits_le_bitEncoding_size host)
    hreverseBudget

end Undec.Core.Holant.Diagram.ShapeCode
