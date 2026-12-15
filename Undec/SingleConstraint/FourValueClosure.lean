module

public import Undec.SingleConstraint.EncirclingSpan
public import Undec.SingleConstraint.TraceWiring

/-! Convert a nonzero encircled trace into a public planar #CSP network. -/

@[expose] public section

namespace Undec.SingleConstraint

set_option allowUnsafeReducibility true in
attribute [local reducible] encircled kleinTensor

set_option maxRecDepth 1500 in
/-- A trace of (k) copies of the encircled tensor gives a network containing
at most (2k) copies of the original constraint. -/
theorem hasNetwork_of_encircledTrace (F : Signature Qbar 4) (positive : 1 ≤ F.arity) {k : ℕ}
    (kpos : 1 ≤ k) (σ : Equiv.Perm (Fin (k * (encircled F).arity)))
    (nonzero : TraceInvariants.groupedTrace (n := 2) Qbar σ (fun _ => flatTensor (encircled F)) ≠ 0) :
    HasNetwork F (2 * k) := by
  let E := encircled F
  have trace : TraceInvariants.groupedTrace (n := 2) Qbar (σ⁻¹)⁻¹ (fun _ => flatTensor E) ≠ 0 := by
    rw [inv_inv]
    exact nonzero
  have span : (vertexCorolla E).evaluate ∈
      Submodule.span Qbar (pairedGadgetValues F E.arity) := encircled_mem_span F positive
  obtain ⟨sink, plane, equality, wire, wired, value⟩ :=
    exists_traceWiring E (encircled_balanced F) (k := k) σ⁻¹ trace
  exact hasNetwork_of_span_substitution F (fun _ : Fin k => E) (fun _ => span)
    sink plane equality wire wired value kpos

end Undec.SingleConstraint
