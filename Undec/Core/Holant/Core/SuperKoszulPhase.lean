module

public import Undec.Core.Holant.Core.SuperEvenFlow

/-!
# Binary Koszul phase of an ordered bipartite code

The odd inversion parity depends only on the binary parity bit of each
edge assignment. Its restriction to even edge flows is the precise
phase whose additivity must be proved using the planar embedding. An
additive phase is represented by one binary mask coefficient per edge.
-/

@[expose] public section

namespace Undec.Core.Holant.Core

open Undec.Core.Holant.Statement

/-- Odd inversion count with parity bits supplied directly on edges. -/
def oddInversionCountBits (code : RawCode)
    (bits : Fin code.edgeCount → Bool) : ℕ :=
  (Finset.univ.filter (fun ij : Fin (orderedDarts code).length ×
      Fin (orderedDarts code).length =>
    ij.1 < ij.2 ∧
    bits ((orderedDarts code).get ij.1).1 ∧
    bits ((orderedDarts code).get ij.2).1 ∧
    pairedRank ((orderedDarts code).get ij.1) >
      pairedRank ((orderedDarts code).get ij.2))).card

@[simp] theorem oddInversionCountBits_assignment
    {d : ℕ} (Γ : Grading d) (code : RawCode)
    (assignment : Fin code.edgeCount → Fin d) :
    oddInversionCountBits code
        (fun edge => Γ.odd (assignment edge)) =
      oddInversionCount Γ code assignment := rfl

/-- Read a binary-field element as a Boolean oddness bit. -/
def binaryOdd (value : ZMod 2) : Bool :=
  decide (value = 1)

@[simp] theorem binaryOdd_assignmentOddBits
    {d e : ℕ} (Γ : Grading d)
    (assignment : Fin e → Fin d) (edge : Fin e) :
    binaryOdd (assignmentOddBits Γ assignment edge) =
      Γ.odd (assignment edge) := by
  cases h : Γ.odd (assignment edge) <;>
    simp [binaryOdd, assignmentOddBits, h]

/-- The parity of the literal odd inversion count, now a function on
all binary edge assignments. -/
def koszulBinaryPhase (code : RawCode)
    (bits : Fin code.edgeCount → ZMod 2) : ZMod 2 :=
  (oddInversionCountBits code (binaryOdd ∘ bits) : ℕ)

theorem koszulBinaryPhase_assignment
    {d : ℕ} (Γ : Grading d) (code : RawCode)
    (assignment : Fin code.edgeCount → Fin d) :
    koszulBinaryPhase code
        (assignmentOddBits Γ assignment) =
      (oddInversionCount Γ code assignment : ZMod 2) := by
  unfold koszulBinaryPhase
  have hbits :
      (binaryOdd ∘ assignmentOddBits Γ assignment) =
        (fun edge => Γ.odd (assignment edge)) := by
    funext edge
    exact binaryOdd_assignmentOddBits Γ assignment edge
  rw [hbits, oddInversionCountBits_assignment]

/-- The exact linearity obligation for the planar Koszul phase. This
predicate does not follow from the graph code alone: the plane
embedding is used to establish it. -/
def KoszulAdditiveOnEvenFlows (code : RawCode) : Prop :=
  ∀ first second : evenEdgeFlows code,
    koszulBinaryPhase code (first + second).val =
      koszulBinaryPhase code first.val +
        koszulBinaryPhase code second.val

/-- Once additivity on even flows is available, finite-dimensional
binary linear algebra produces one phase coefficient per edge. -/
theorem exists_koszulEdgeMask_of_additive
    (code : RawCode)
    (hadd : KoszulAdditiveOnEvenFlows code) :
    ∃ mask : Fin code.edgeCount → ZMod 2,
      ∀ bits ∈ evenEdgeFlows code,
        koszulBinaryPhase code bits =
          ∑ edge : Fin code.edgeCount,
            mask edge * bits edge := by
  obtain ⟨mask, hmask⟩ := exists_binary_edgeMask
    (evenEdgeFlows code)
    (fun bits => koszulBinaryPhase code bits.val)
    hadd
  refine ⟨mask, ?_⟩
  intro bits hbits
  exact hmask ⟨bits, hbits⟩

end Undec.Core.Holant.Core
