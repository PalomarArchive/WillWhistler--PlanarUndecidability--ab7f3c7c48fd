module

public import Undec.SingleConstraint.TraceInvariants
public import Undec.SingleConstraint.TraceInvariantsPolarization
public import Mathlib.RingTheory.Adjoin.Polynomial.Basic

/-! Polynomial invariants of tuples of matrices under simultaneous conjugation. -/

@[expose] public section

open scoped Matrix TensorProduct Polynomial
open PiTensorProduct

namespace Undec.TraceInvariants

variable {K V ι : Type*} [Field K] [CharZero K] [AddCommMonoid V] [Module K V]

private theorem eval_homogeneous_smul (b : Module.Basis ι K V) (P : MvPolynomial ι K)
    {k : ℕ} (homogeneous : P.IsHomogeneous k) (t : K) (x : V) :
    MvPolynomial.eval (b.repr (t • x)) P = t ^ k * MvPolynomial.eval (b.repr x) P := by
  rw [← polynomialPolarization_diagonal b P homogeneous, ← polynomialPolarization_diagonal b P homogeneous,
    (polynomialPolarization b P homogeneous).map_smul_univ (fun _ => t) (fun _ => x)]
  simp

private theorem homogeneousComponent_invariant (b : Module.Basis ι K V) (P : MvPolynomial ι K)
    (g : V →ₗ[K] V) (invariant : ∀ x, MvPolynomial.eval (b.repr (g x)) P = MvPolynomial.eval (b.repr x) P)
    (k : ℕ) (x : V) : MvPolynomial.eval (b.repr (g x)) (MvPolynomial.homogeneousComponent k P) =
      MvPolynomial.eval (b.repr x) (MvPolynomial.homogeneousComponent k P) := by
  by_cases range : k < P.totalDegree + 1
  · let degrees := Finset.range (P.totalDegree + 1)
    let line (y : V) : K[X] := ∑ i ∈ degrees, Polynomial.monomial i
      (MvPolynomial.eval (b.repr y) (MvPolynomial.homogeneousComponent i P))
    have evaluate (t : K) (y : V) : (line y).eval t = MvPolynomial.eval (b.repr (t • y)) P := by
      calc
        _ = ∑ i ∈ degrees, MvPolynomial.eval (b.repr (t • y)) (MvPolynomial.homogeneousComponent i P) := by
          simp only [line, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
          apply Finset.sum_congr rfl
          intro i _
          rw [eval_homogeneous_smul b _ (MvPolynomial.homogeneousComponent_isHomogeneous _ _), mul_comm]
        _ = _ := by rw [← map_sum (MvPolynomial.eval (b.repr (t • y))), MvPolynomial.sum_homogeneousComponent]
    have same : line (g x) = line x := by
      apply Polynomial.eq_of_infinite_eval_eq
      have values (t : K) : (line (g x)).eval t = (line x).eval t := by
        rw [evaluate, evaluate, ← map_smul, invariant]
      rw [Set.eq_univ_of_forall values]
      exact Set.infinite_univ
    have coefficient (y : V) : (line y).coeff k =
        MvPolynomial.eval (b.repr y) (MvPolynomial.homogeneousComponent k P) := by
      simp only [line, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ different
        simp [different]
      · exact fun outside => (outside (Finset.mem_range.mpr range)).elim
    simpa only [coefficient] using congrArg (fun p : K[X] => p.coeff k) same
  · rw [MvPolynomial.homogeneousComponent_eq_zero k P (by omega), map_zero, map_zero]

section Matrices

variable (K : Type*) [Field K] [CharZero K] {n m : ℕ}

local notation "End" => Module.End K (Fin n → K)

/-- The trace of the product selected by a word of matrix indices. -/
noncomputable def wordTrace (word : List (Fin m)) (A : Fin m → End) : K :=
  LinearMap.trace K (Fin n → K) (word.map A).prod

private def conjugateFamily (g : GL (Fin n) K) : (Fin m → End) →ₗ[K] (Fin m → End) :=
  LinearMap.pi fun i => (conjugate K g).comp (LinearMap.proj i)

omit [CharZero K] in
private theorem permutationTrace_mem_adjoin {k : ℕ} (labels : Fin k → Fin m) (σ : Equiv.Perm (Fin k)) :
    (fun A : Fin m → End => permutationTrace K σ (tprod K (fun j => A (labels j)))) ∈
      Algebra.adjoin K (Set.range (wordTrace (n := n) (m := m) K)) := by
  classical
  let Cycles := MulAction.orbitRel.Quotient (Subgroup.zpowers σ) (Fin k)
  let word (ω : Cycles) := List.ofFn fun t : Fin (Function.minimalPeriod (σ • ·) ω.out) =>
    labels ((σ⁻¹ ^ t.val) ω.out)
  have formula : (fun A : Fin m → End => permutationTrace K σ (tprod K (fun j => A (labels j)))) =
      ∏ ω : Cycles, wordTrace K (word ω) := by
    funext A
    rw [Finset.prod_apply, permutationTrace_cycles]
    simp only [wordTrace, word, List.map_ofFn, Function.comp_def]
    exact Finset.prod_congr (Finset.ext fun c => iff_of_true (Finset.mem_univ c) (Finset.mem_univ c))
      fun _ _ => rfl
  rw [formula]
  exact Subalgebra.prod_mem _ fun ω _ => Algebra.subset_adjoin ⟨word ω, rfl⟩

private theorem homogeneousInvariant_mem_traceAdjoin (b : Module.Basis ι K (Fin m → End))
    (P : MvPolynomial ι K) {k : ℕ} (homogeneous : P.IsHomogeneous k)
    (invariant : ∀ (g : GL (Fin n) K) (A : Fin m → End),
      MvPolynomial.eval (b.repr (fun i => conjugate K g (A i))) P = MvPolynomial.eval (b.repr A) P) :
    (fun A : Fin m → End => MvPolynomial.eval (b.repr A) P) ∈
      Algebra.adjoin K (Set.range (wordTrace (n := n) (m := m) K)) := by
  classical
  let S := Algebra.adjoin K (Set.range (wordTrace (n := n) (m := m) K))
  let polar := polynomialPolarization b P homogeneous
  let insertAt (j : Fin m) : End →ₗ[K] (Fin m → End) := LinearMap.single K (fun _ => End) j
  have inserts (A : Fin m → End) : (∑ j, insertAt j (A j)) = A := by
    funext j
    simp [insertAt, LinearMap.single_apply, Pi.single_apply, Finset.sum_apply]
  have commute (g : GL (Fin n) K) (j : Fin m) (X : End) :
      insertAt j (conjugate K g X) = conjugateFamily K g (insertAt j X) := by
    funext i
    simp only [insertAt, conjugateFamily, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      LinearMap.single_apply, Pi.single_apply]
    split <;> simp_all
  have separate (labels : Fin k → Fin m) :
      (fun A : Fin m → End => polar (fun j => insertAt (labels j) (A (labels j)))) ∈ S := by
    let form := polar.compLinearMap fun j => insertAt (labels j)
    have fixed (g : GL (Fin n) K) (X : Fin k → End) :
        form (fun j => conjugate K g (X j)) = form X := by
      change polar (fun j => insertAt (labels j) (conjugate K g (X j))) = polar (fun j => insertAt (labels j) (X j))
      simp only [commute]
      exact polynomialPolarization_invariant b P homogeneous (conjugateFamily K g) (invariant g) _
    obtain ⟨coeff, expansion⟩ := multilinearInvariant_eq_sum_permutationTrace K form fixed
    have formula : (fun A : Fin m → End => polar (fun j => insertAt (labels j) (A (labels j)))) =
        ∑ σ, algebraMap K ((Fin m → End) → K) (coeff σ) *
          (fun A : Fin m → End => permutationTrace K σ (tprod K (fun j => A (labels j)))) := by
      funext A
      simpa only [form, MultilinearMap.compLinearMap_apply, Finset.sum_apply, Pi.mul_apply,
        Pi.algebraMap_apply, Algebra.algebraMap_self_apply]
        using expansion (fun j => A (labels j))
    rw [formula]
    exact S.sum_mem fun σ _ => S.mul_mem (S.algebraMap_mem _) (permutationTrace_mem_adjoin K labels σ)
  have formula : (fun A : Fin m → End => MvPolynomial.eval (b.repr A) P) =
      ∑ labels : Fin k → Fin m, fun A => polar (fun j => insertAt (labels j) (A (labels j))) := by
    funext A
    simp only [Finset.sum_apply, ← polynomialPolarization_diagonal b P homogeneous A]
    exact (congrArg polar (funext fun _ => (inserts A).symm)).trans (polar.map_sum _)
  rw [formula]
  exact S.sum_mem fun labels _ => separate labels

/-- Procesi's generation theorem. Every invariant polynomial on a finite
tuple of square matrices belongs to the algebra generated by word traces. -/
theorem polynomialInvariant_mem_traceAdjoin (b : Module.Basis ι K (Fin m → End))
    (P : MvPolynomial ι K) (invariant : ∀ (g : GL (Fin n) K) (A : Fin m → End),
      MvPolynomial.eval (b.repr (fun i => conjugate K g (A i))) P = MvPolynomial.eval (b.repr A) P) :
    (fun A : Fin m → End => MvPolynomial.eval (b.repr A) P) ∈
      Algebra.adjoin K (Set.range (wordTrace (n := n) (m := m) K)) := by
  let S := Algebra.adjoin K (Set.range (wordTrace (n := n) (m := m) K))
  have formula : (fun A : Fin m → End => MvPolynomial.eval (b.repr A) P) =
      ∑ i ∈ Finset.range (P.totalDegree + 1), fun A =>
        MvPolynomial.eval (b.repr A) (MvPolynomial.homogeneousComponent i P) := by
    funext A
    simp only [Finset.sum_apply, ← map_sum (MvPolynomial.eval (b.repr A)), MvPolynomial.sum_homogeneousComponent]
  rw [formula]
  exact S.sum_mem fun i _ => homogeneousInvariant_mem_traceAdjoin K b _
    (MvPolynomial.homogeneousComponent_isHomogeneous _ _) fun g =>
      homogeneousComponent_invariant b P (conjugateFamily K g) (invariant g) i

/-- The invariant is the evaluation of one polynomial whose variables are
trace words. Its finite support chooses finitely many words for every input. -/
theorem polynomialInvariant_eq_tracePolynomial (b : Module.Basis ι K (Fin m → End))
    (P : MvPolynomial ι K) (invariant : ∀ (g : GL (Fin n) K) (A : Fin m → End),
      MvPolynomial.eval (b.repr (fun i => conjugate K g (A i))) P = MvPolynomial.eval (b.repr A) P) :
    ∃ Q : MvPolynomial (List (Fin m)) K, ∀ A : Fin m → End,
      Q.eval (fun w => wordTrace K w A) = P.eval (b.repr A) := by
  obtain ⟨Q, value⟩ := Algebra.exists_mvPolynomial_aeval_eq_of_mem_adjoin (f := wordTrace K)
    Set.Subset.rfl (polynomialInvariant_mem_traceAdjoin K b P invariant)
  refine ⟨Q, fun A => ?_⟩
  let atA := Pi.evalAlgHom K (fun _ : Fin m → End => K) A
  exact (MvPolynomial.comp_aeval_apply (f := wordTrace K) atA Q).symm.trans (congrArg atA value)

local notation "Mat" => Matrix (Fin n) (Fin n) K

/-- The generation theorem in matrix coordinates, with ordinary matrix multiplication and trace. -/
theorem matrixInvariant_eq_tracePolynomial (b : Module.Basis ι K (Fin m → Mat))
    (P : MvPolynomial ι K) (invariant : ∀ (g : GL (Fin n) K) (A : Fin m → Mat),
      P.eval (b.repr (fun i => (g : Mat) * A i * (g⁻¹ : GL (Fin n) K).val)) = P.eval (b.repr A)) :
    ∃ Q : MvPolynomial (List (Fin m)) K, ∀ A : Fin m → Mat,
      Q.eval (fun w => Matrix.trace (w.map A).prod) = P.eval (b.repr A) := by
  let E : (Fin m → Mat) ≃ₗ[K] (Fin m → End) :=
    LinearEquiv.piCongrRight fun _ => Matrix.toLinAlgEquiv'.toLinearEquiv
  have coordinate (A : Fin m → Mat) : (b.map E).repr (E A) = b.repr A := by
    change b.repr (E.symm (E A)) = b.repr A
    rw [E.symm_apply_apply]
  have action (g : GL (Fin n) K) (A : Fin m → Mat) :
      (fun i => conjugate K g (E A i)) = E (fun i => (g : Mat) * A i * (g⁻¹ : GL (Fin n) K).val) := by
    funext i
    change conjugate K g (Matrix.toLinAlgEquiv' (A i)) =
      Matrix.toLinAlgEquiv' ((g : Mat) * A i * (g⁻¹ : GL (Fin n) K).val)
    simp only [conjugate, sandwich_apply, map_mul, TauCeti.stdRep_apply]
    rfl
  obtain ⟨Q, value⟩ := polynomialInvariant_eq_tracePolynomial K (b.map E) P (fun g X => by
    obtain ⟨A, rfl⟩ := E.surjective X
    simpa only [action, coordinate] using invariant g A)
  refine ⟨Q, fun A => ?_⟩
  have traces (w : List (Fin m)) : wordTrace K w (E A) = Matrix.trace (w.map A).prod := by
    change LinearMap.trace K (Fin n → K) (w.map (fun i => Matrix.toLinAlgEquiv' (A i))).prod = _
    rw [show w.map (fun i => Matrix.toLinAlgEquiv' (A i)) = (w.map A).map Matrix.toLinAlgEquiv' from
      List.map_map.symm, ← map_list_prod]
    exact Matrix.trace_toLin'_eq _
  simpa only [coordinate, traces] using value (E A)

end Matrices

end Undec.TraceInvariants
