module

public import Undec.SingleConstraint.BinaryMatchingNonvanishing
public import Undec.SingleConstraint.PlanarClosure
public import Undec.SingleConstraint.RankOneClosureWitness

/-! Exact entry-power evaluations for unary and binary planar networks. -/

@[expose] public section

namespace Undec.SingleConstraint

open Undec.Core.Holant.Diagram
open Undec.Core.Holant.Diagram.OrderedGadget
open RankOneClosure
open scoped Classical BigOperators

variable {q k : ℕ}

private theorem sum_over_uniform (pos : 0 < k) (f : (Fin k → Fin q) → Qbar) :
    (∑ s, (if ∀ i j, s i = s j then 1 else 0) * f s) = ∑ x : Fin q, f (fun _ => x) := by
  simp_rw [ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
  let e : Fin q ≃ {s : Fin k → Fin q // ∀ i j, s i = s j} :=
    ⟨fun x => ⟨fun _ => x, fun _ _ => rfl⟩, fun s => s.val ⟨0, pos⟩,
      fun _ => rfl, fun s => Subtype.ext (funext fun i => s.property ⟨0, pos⟩ i)⟩
  exact (Equiv.sum_comp e (fun s => f s.val)).symm

private theorem evaluate_equality_corolla (s : Fin k → Fin q) :
    (vertexCorolla (equality Qbar q k)).evaluate s =
      if ∀ i j, s i = s j then 1 else 0 := by
  rw [show (vertexCorolla (equality Qbar q k)).evaluate s =
    (equality Qbar q k).table (s ∘ Fin.revPerm) from evaluate_vertexCorolla _ _]
  change (if ∀ i j, s (Fin.rev i) = s (Fin.rev j) then 1 else 0) = _
  have equiv : (∀ i j : Fin k, s i.rev = s j.rev) ↔ (∀ i j, s i = s j) := by
    refine ⟨fun h i j => ?_, fun h i j => h i.rev j.rev⟩
    simpa using h i.rev j.rev
  simp only [equiv]

private theorem rectangular_fromEmpty (s : Fin k → Fin q) :
    rectangularOperatorAssignment 0 k s Fin.elim0 ∘ Fin.cast (Nat.zero_add k).symm =
      s ∘ Fin.revPerm := by
  funext i
  change rectangularOperatorAssignment 0 k s Fin.elim0 (i.cast (Nat.zero_add k).symm) = s i.rev
  rw [show i.cast (Nat.zero_add k).symm = Fin.natAdd 0 (Fin.revPerm i.rev) from
    Fin.ext (by simp), rectangularOperatorAssignment_row]

private theorem rectangular_toEmpty (s : Fin k → Fin q) :
    rectangularOperatorAssignment k 0 Fin.elim0 s = s := by
  funext i
  exact rectangularOperatorAssignment_column k 0 Fin.elim0 s i

private theorem rectangular_empty :
    rectangularOperatorAssignment (domainCardinality := q) 0 0 Fin.elim0 Fin.elim0 = Fin.elim0 := by
  funext i
  exact Fin.elim0 i

set_option backward.isDefEq.respectTransparency false in
private theorem evaluate_equality_source (s : Fin k → Fin q) :
    ((vertexCorolla (equality Qbar q k)).castPortCount (Nat.zero_add k).symm).evaluate
      (rectangularOperatorAssignment 0 k s Fin.elim0) =
      if ∀ i j, s i = s j then 1 else 0 := by
  rw [show ((vertexCorolla (equality Qbar q k)).castPortCount (Nat.zero_add k).symm).evaluate
      (rectangularOperatorAssignment 0 k s Fin.elim0) =
      (vertexCorolla (equality Qbar q k)).evaluate
        (rectangularOperatorAssignment 0 k s Fin.elim0 ∘ Fin.cast (Nat.zero_add k).symm) from
      evaluate_castPortCount _ _ _,
    rectangular_fromEmpty, evaluate_equality_corolla]
  congr 1
  refine propext ⟨fun h i j => ?_, fun h i j => h _ _⟩
  simpa [Function.comp_apply] using h i.rev j.rev

private theorem unaryStrip_value (f : (Fin 1 → Fin q) → Qbar) (x : Fin q) :
    (corollaStrip (fun _ : Fin k => (⟨1, f⟩ : Signature Qbar q))).evaluate (fun _ => x) =
      f (fun _ => x) ^ k := by
  rw [evaluate_corollaStrip]
  simp

set_option backward.isDefEq.respectTransparency false in
/-- A unary power sum is the value of a closed planar network in which
all copies of the constraint meet a single equality. -/
theorem closed_unary_power (f : (Fin 1 → Fin q) → Qbar) (pos : 0 < k)
    (nonzero : (∑ x : Fin q, f (fun _ => x) ^ k) ≠ 0) :
    Closed (⟨1, f⟩ : Signature Qbar q) k := by
  let F : Signature Qbar q := ⟨1, f⟩
  let w := totalArity (fun _ : Fin k => F)
  let source := corollaStrip (fun _ : Fin k => F)
  let first := source.castPortCount (Nat.zero_add w).symm
  let sink : OrderedGadget Qbar q (w + 0) := vertexCorolla (equality Qbar q w)
  let g := rectangularVerticalCompose (a := 0) (b := w) (c := 0) first sink
  have wpos : 0 < w := by simpa [w, F] using pos
  have plane : g.IsComponentwiseOuterPlane :=
    rectangularVerticalCompose_isComponentwiseOuterPlane _ _
      (castPortCount_isComponentwiseOuterPlane _ _ (corollaStrip_planar _)) (vertexCorolla_planar _)
  have sourceCopies : HasCopies source F k :=
    ⟨[], by simp [source, corollaStrip_contents, List.ofFn_const], by simp⟩
  refine ⟨g, plane, Nat.add_zero k ▸ (sourceCopies.cast _).rectangular (HasCopies.equalityCorolla F w), ?_⟩
  change g.evaluate _ ≠ 0
  have value : g.evaluate Fin.elim0 = ∑ x : Fin q, f (fun _ => x) ^ k := by
    dsimp only [g]
    rw [← rectangular_empty, evaluate_rectangularVerticalCompose_operator]
    simp only [first, evaluate_castPortCount, rectangular_fromEmpty, rectangular_toEmpty,
      sink, evaluate_equality_corolla]
    simp_rw [mul_comm (source.evaluate _)]
    rw [sum_over_uniform wpos]
    exact Finset.sum_congr rfl fun x _ => unaryStrip_value f x
  exact value.symm ▸ nonzero

private def binaryRow (f : (Fin 2 → Fin q) → Qbar) :
    (k : ℕ) → OrderedGadget Qbar q (k + k)
  | 0 => OrderedGadget.empty Qbar q
  | k + 1 => horizontalJuxtapose (firstWidth := k) (secondWidth := 1) (binaryRow f k)
      (vertexCorolla (⟨2, f⟩ : Signature Qbar q))

private theorem binaryRow_planar (f : (Fin 2 → Fin q) → Qbar) (k : ℕ) :
    (binaryRow f k).IsComponentwiseOuterPlane := by
  induction k with
  | zero => exact empty_isComponentwiseOuterPlane _ _
  | succ k ih =>
      exact horizontalJuxtapose_isComponentwiseOuterPlane _ _ ih (vertexCorolla_planar _)

private theorem binaryRow_contents (f : (Fin 2 → Fin q) → Qbar) (k : ℕ) :
    vertexContents (binaryRow f k) = List.replicate k (⟨2, f⟩ : Signature Qbar q) := by
  induction k with
  | zero => simp [binaryRow]
  | succ k ih =>
      rw [binaryRow, horizontalJuxtapose, vertexContents_cast, vertexContents_rotate,
        vertexContents_juxtapose, vertexContents_rotate, vertexContents_corolla, ih,
        List.replicate_succ']

private theorem binaryCorolla_entry (f : (Fin 2 → Fin q) → Qbar) (x y : Fin q) :
    (vertexCorolla (⟨2, f⟩ : Signature Qbar q)).operatorMatrix (width := 1)
      (fun _ => x) (fun _ => y) = f ![x, y] := by
  rw [operatorMatrix_apply, evaluate_vertexCorolla]
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem binaryRow_entry (f : (Fin 2 → Fin q) → Qbar) (k : ℕ) (x y : Fin q) :
    (binaryRow f k).operatorMatrix (fun _ => x) (fun _ => y) = f ![x, y] ^ k := by
  induction k with
  | zero => simp [binaryRow, operatorMatrix_apply, evaluate_empty]
  | succ k ih =>
      rw [binaryRow, operatorMatrix_horizontalJuxtapose]
      exact congrArg₂ (· * ·) ih (binaryCorolla_entry f x y) |>.trans (pow_succ _ _).symm

set_option backward.isDefEq.respectTransparency false in
/-- A binary power sum is the value of a closed planar network with a
row of identical two-legged constraints and one equality on either side. -/
theorem closed_binary_power (f : (Fin 2 → Fin q) → Qbar) (pos : 0 < k)
    (nonzero : (∑ s, f s ^ k) ≠ 0) : Closed (⟨2, f⟩ : Signature Qbar q) k := by
  let F : Signature Qbar q := ⟨2, f⟩
  let first := (vertexCorolla (equality Qbar q k)).castPortCount (Nat.zero_add k).symm
  let middle := binaryRow f k
  let last : OrderedGadget Qbar q (k + 0) := vertexCorolla (equality Qbar q k)
  let extended := rectangularVerticalCompose (a := 0) (b := k) (c := k) first middle
  let g := rectangularVerticalCompose (a := 0) (b := k) (c := 0) extended last
  have plane : g.IsComponentwiseOuterPlane :=
    rectangularVerticalCompose_isComponentwiseOuterPlane _ _
      (rectangularVerticalCompose_isComponentwiseOuterPlane _ _
        (castPortCount_isComponentwiseOuterPlane _ _ (vertexCorolla_planar _))
        (binaryRow_planar _ _)) (vertexCorolla_planar _)
  have rowCopies : HasCopies middle F k := ⟨[], by simp [middle, F, binaryRow_contents], by simp⟩
  have copies : HasCopies extended F (0 + k) :=
    HasCopies.rectangular (a := 0) (b := k) (c := k)
      ((HasCopies.equalityCorolla F k).cast (Nat.zero_add k).symm) rowCopies
  have endCopies : HasCopies last F 0 := HasCopies.equalityCorolla F k
  have allCopies : HasCopies g F k := by
    simpa only [Nat.zero_add, Nat.add_zero] using
      HasCopies.rectangular (a := 0) (b := k) (c := 0) copies endCopies
  refine ⟨g, plane, allCopies, ?_⟩
  have value : g.evaluate Fin.elim0 = ∑ s, f s ^ k := by
    dsimp only [g]
    rw [← rectangular_empty, evaluate_rectangularVerticalCompose_operator]
    have stage (s : Fin k → Fin q) : extended.evaluate (rectangularOperatorAssignment 0 k s Fin.elim0) =
        ∑ x : Fin q, middle.operatorMatrix s (fun _ => x) := by
      dsimp only [extended]
      rw [evaluate_rectangularVerticalCompose_operator]
      dsimp only [first]
      simp_rw [evaluate_equality_source]
      exact sum_over_uniform pos (fun z => middle.operatorMatrix s z)
    simp_rw [stage, rectangular_toEmpty, last, evaluate_equality_corolla]
    simp_rw [mul_comm (∑ _x : Fin q, _)]
    rw [sum_over_uniform pos]
    simp_rw [middle, binaryRow_entry]
    let e : Fin q × Fin q ≃ (Fin 2 → Fin q) :=
      ⟨fun p => ![p.1, p.2], fun s => (s 0, s 1), fun _ => rfl,
        fun s => by funext i; fin_cases i <;> rfl⟩
    rw [← Equiv.sum_comp e (fun s => f s ^ k), Fintype.sum_prod_type]
    rfl
  exact value.symm ▸ nonzero

/-- On any domain, a nonzero tensor of positive arity at most two has a
nonzero closed planar network with at most as many copies as entries. -/
theorem hasNetwork_of_arity_le_two (F : Signature Qbar q) (positive : 0 < F.arity)
    (arity : F.arity ≤ 2) (nonzero : F.table ≠ 0) : HasNetwork F (q ^ F.arity) := by
  obtain ⟨n, f⟩ := F
  have arityCases : n = 1 ∨ n = 2 := by change 0 < n at positive; change n ≤ 2 at arity; omega
  have bound {b : ℕ} (h : HasNetwork (⟨n, f⟩ : Signature Qbar q) b) (enough : b ≤ q ^ n) :
      HasNetwork (⟨n, f⟩ : Signature Qbar q) (q ^ n) := by
    obtain ⟨c, network, pos, size, value⟩ := h
    exact ⟨c, network, pos, size.trans enough, value⟩
  have entry : ∃ s, f s ≠ 0 := Function.ne_iff.mp nonzero
  rcases arityCases with rfl | rfl
  · obtain ⟨s, hs⟩ := entry
    have eq : (fun _ : Fin 1 => s 0) = s := by funext i; fin_cases i; rfl
    obtain ⟨k, pos, size, value⟩ := exists_nonzero_powerSum
      (fun x : Fin q => f (fun _ => x)) ⟨s 0, eq.symm ▸ hs⟩
    exact bound ((closed_unary_power f pos value).hasNetwork pos) (by simpa using size)
  · obtain ⟨k, pos, size, value⟩ := exists_nonzero_powerSum f entry
    exact bound ((closed_binary_power f pos value).hasNetwork pos) (by simpa using size)

end Undec.SingleConstraint
