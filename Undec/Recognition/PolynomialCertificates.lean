module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Computability.RE
public import Mathlib.Data.List.GetD
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.PrimitiveElement

/-! Certificates for finite polynomial systems over an algebraic closure.
A certificate gives a monic polynomial for a common primitive element and
a polynomial representative for each unknown. Divisibility of the equations
is checked by giving the quotients and comparing at finitely many points. -/

@[expose] public section

namespace Undec.Recognition.PolynomialCertificates

open Polynomial

/-- A sum of terms, each given by a coefficient and a list of variables. -/
abbrev Equation (R : Type) := List (R × List ℕ)

abbrev System (R : Type) := List (Equation R)

def value {R S : Type} [Semiring R] [CommSemiring S] (coeff : R →+* S)
    (v : ℕ → S) (eq : Equation R) : S :=
  (eq.map fun term => coeff term.1 * (term.2.map v).prod).sum

/-- The equations admit a common zero over the given extension. -/
def Solvable {R S : Type} [Semiring R] [CommSemiring S] (coeff : R →+* S) (system : System R) : Prop :=
  ∃ v : List S, ∀ eq ∈ system, value coeff (v.getD · 0) eq = 0

/-- Coefficients below the leading one, unknowns, and equation quotients. -/
abbrev Certificate (R : Type) := List R × List (List R) × List (List R)

private noncomputable def poly {R : Type} [Semiring R] : List R → R[X]
  | [] => 0
  | a :: tail => C a + X * poly tail

/-- Evaluate a coefficient list starting at its constant term. -/
def horner {R : Type} [Semiring R] (x : R) (cs : List R) : R :=
  cs.foldr (fun a r => a + x * r) 0

private theorem eval_poly {R : Type} [CommSemiring R] (x : R) (cs : List R) :
    eval x (poly cs) = horner x cs := by
  induction cs with
  | nil => simp [poly, horner]
  | cons a cs ih => simp [poly, horner, show _ = _ from ih]

private theorem coeff_poly {R : Type} [Semiring R] (cs : List R) (n : ℕ) :
    (poly cs).coeff n = cs.getD n 0 := by
  induction cs generalizing n with
  | nil => simp [poly]
  | cons a cs ih =>
    cases n with
    | zero => simp [poly]
    | succ n => simp [poly, coeff_X_mul, ih]

private def below {R : Type} [Semiring R] (p : R[X]) (n : ℕ) : List R :=
  List.ofFn (fun i : Fin n => p.coeff i.val)

private theorem below_getD {R : Type} [Semiring R] (p : R[X]) (n i : ℕ) :
    (below p n).getD i 0 = if i < n then p.coeff i else 0 := by
  by_cases h : i < n
  · have hi : i < (below p n).length := by simpa [below] using h
    rw [List.getD_eq_getElem _ _ hi, ite_eq_left h]
    exact List.getElem_ofFn ..
  · have hi : (below p n).length ≤ i := by simpa [below] using Nat.le_of_not_gt h
    rw [List.getD_eq_default _ _ hi, ite_eq_right h]

private theorem poly_below {R : Type} [Semiring R] (p : R[X]) :
    poly (below p (p.natDegree + 1)) = p := by
  ext i
  rw [coeff_poly, below_getD]
  split_ifs with h
  · rfl
  · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

private noncomputable def modulus {R : Type} [Semiring R] (cs : List R) : R[X] := X ^ cs.length + poly cs

private theorem modulus_below {R : Type} [Semiring R] (p : R[X]) (monic : p.Monic) :
    modulus (below p p.natDegree) = p := by
  ext i
  simp only [modulus, below, List.length_ofFn, coeff_add, coeff_X_pow, coeff_poly]
  change (if i = p.natDegree then 1 else 0) + (below p p.natDegree).getD i 0 = p.coeff i
  rw [below_getD]
  rcases lt_trichotomy i p.natDegree with lt | eq | gt
  · simp [lt, lt.ne]
  · subst i
    simp only [ite_true, lt_irrefl, ite_false, add_zero]
    exact monic.symm
  · simp only [ite_eq_right gt.ne', ite_eq_right (Nat.not_lt_of_ge gt.le), add_zero,
      coeff_eq_zero_of_natDegree_lt gt]

private theorem poly_degree {R : Type} [Semiring R] (cs : List R) : (poly cs).natDegree ≤ cs.length := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [coeff_poly]
  exact List.getD_eq_default _ _ (by omega)

private theorem modulus_degree {R : Type} [Semiring R] [Nontrivial R] (cs : List R) :
    (modulus cs).natDegree = cs.length := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · exact natDegree_add_le_of_degree_le (by simp) (poly_degree cs)
  · simp only [modulus, coeff_add, coeff_X_pow, ite_true, coeff_poly,
      List.getD_eq_default _ _ le_rfl, add_zero]
    exact one_ne_zero

private theorem value_map {R S T : Type} [Semiring R] [CommSemiring S] [CommSemiring T]
    (f : R →+* S) (g : S →+* T) (v : ℕ → S) (eq : Equation R) :
    g (value f v eq) = value (g.comp f) (g ∘ v) eq := by
  simp only [value, map_list_sum, List.map_map, Function.comp_def, map_mul, map_list_prod,
    RingHom.comp_apply]

private theorem natDegree_value {R : Type} [CommSemiring R] (v : ℕ → R[X]) (eq : Equation R) :
    (value C v eq).natDegree ≤ (eq.map fun term => (term.2.map fun i => (v i).natDegree).sum).sum := by
  induction eq with
  | nil => simp [value]
  | cons term eq ih =>
    have term_le : (C term.1 * (term.2.map v).prod).natDegree ≤
        (term.2.map fun i => (v i).natDegree).sum := calc
      _ ≤ ((term.2.map v).prod).natDegree := by
        simpa only [natDegree_C, zero_add] using
          (natDegree_mul_le (p := C term.1) (q := (term.2.map v).prod))
      _ ≤ _ := by simpa only [List.map_map, Function.comp_def] using natDegree_list_prod_le (term.2.map v)
    change (C term.1 * (term.2.map v).prod + value C v eq).natDegree ≤
      (term.2.map fun i => (v i).natDegree).sum + (eq.map fun term => (term.2.map fun i => (v i).natDegree).sum).sum
    exact natDegree_add_le_of_degree_le (term_le.trans (Nat.le_add_right _ _)) (ih.trans (Nat.le_add_left _ _))

/-- A degree upper bound for both sides of the certificate identity. -/
def degreeBound {R : Type} (cert : Certificate R) (eq : Equation R) (j : ℕ) : ℕ :=
  cert.1.length + (cert.2.2.getD j []).length +
    (eq.map fun term => (term.2.map fun i => (cert.2.1.getD i []).length).sum).sum

/-- The claimed identity evaluated at a scalar in the coefficient field. -/
def checkAt {R : Type} [CommSemiring R] (cert : Certificate R) (eq : Equation R) (j : ℕ) (x : R) : Prop :=
  value (RingHom.id R) (fun i => horner x (cert.2.1.getD i [])) eq =
    (x ^ cert.1.length + horner x cert.1) * horner x (cert.2.2.getD j [])

/-- Check each claimed polynomial identity at more points than its degree. -/
def Verifies {R : Type} [CommSemiring R] (system : System R) (cert : Certificate R) : Prop :=
  0 < cert.1.length ∧ ∀ j < system.length, ∀ x < degreeBound cert (system.getD j []) j + 1,
    checkAt cert (system.getD j []) j (x : R)

variable {R : Type} [Field R] [CharZero R]

omit [CharZero R] in
private theorem checkAt_iff (cert : Certificate R) (eq : Equation R) (j : ℕ) (x : R) :
    checkAt cert eq j x ↔ eval x (value C (fun i => poly (cert.2.1.getD i [])) eq) =
      eval x (modulus cert.1 * poly (cert.2.2.getD j [])) := by
  have constant : (evalRingHom x).comp C = RingHom.id R := RingHom.ext fun a => eval_C
  have left := value_map C (evalRingHom x) (fun i => poly (cert.2.1.getD i [])) eq
  change _ ↔ evalRingHom x _ = _
  rw [left, constant]
  simp only [checkAt, Function.comp_def, coe_evalRingHom, eval_poly, eval_mul, modulus, eval_add, eval_pow, eval_X]

private theorem certificate_identity {system : System R} {cert : Certificate R} (valid : Verifies system cert)
    (j : ℕ) (hj : j < system.length) :
    value C (fun i => poly (cert.2.1.getD i [])) (system.getD j []) =
      modulus cert.1 * poly (cert.2.2.getD j []) := by
  let eq := system.getD j []
  apply eq_of_natDegree_lt_card_of_eval_eq _ _ (f := fun i : Fin (degreeBound cert eq j + 1) => (i.val : R))
    (Nat.cast_injective.comp Fin.val_injective)
  · intro x
    exact (checkAt_iff cert eq j (x.val : R)).mp (valid.2 j hj x.val x.isLt)
  · have hleft : (value C (fun i => poly (cert.2.1.getD i [])) eq).natDegree ≤
        (eq.map fun term => (term.2.map fun i => (cert.2.1.getD i []).length).sum).sum := by
      apply (natDegree_value _ _).trans
      apply List.sum_le_sum
      exact fun term _ => List.sum_le_sum fun i _ => poly_degree _
    have hright := (natDegree_mul_le (p := modulus cert.1) (q := poly (cert.2.2.getD j []))).trans
      (Nat.add_le_add (modulus_degree cert.1).le (poly_degree _))
    rw [Fintype.card_fin]
    change max (value C (fun i => poly (cert.2.1.getD i [])) eq).natDegree
      (modulus cert.1 * poly (cert.2.2.getD j [])).natDegree < degreeBound cert eq j + 1
    unfold degreeBound
    omega

private theorem map_getD {R S : Type} (f : R → S) (fallback : R) (out : S) (same : f fallback = out)
    (ls : List R) (i : ℕ) : (ls.map f).getD i out = f (ls.getD i fallback) := by
  simpa only [same] using (List.getD_map (l := ls) (d := fallback) (n := i) f)

/-- Soundness holds for any algebraically closed extension. The certificate
polynomial may have several roots, since every root satisfies the equations. -/
theorem solvable_of_verifies {E : Type} [Field E] [IsAlgClosed E] (coeff : R →+* E)
    {system : System R} {cert : Certificate R} (valid : Verifies system cert) : Solvable coeff system := by
  have positive : 0 < (modulus cert.1).natDegree := (modulus_degree cert.1).symm ▸ valid.1
  obtain ⟨root, root_eq⟩ := IsAlgClosed.exists_eval₂_eq_zero coeff (modulus cert.1)
    ((natDegree_pos_iff_degree_pos.mp positive).ne')
  let specialize := Polynomial.eval₂RingHom coeff root
  let v := cert.2.1.map fun cs => specialize (poly cs)
  refine ⟨v, fun eq mem => ?_⟩
  obtain ⟨j, rfl⟩ := List.mem_iff_get.mp mem
  have same := congrArg specialize (certificate_identity valid j.val j.isLt)
  have root_zero : specialize (modulus cert.1) = 0 := root_eq
  have constant : specialize.comp C = coeff := RingHom.ext fun _ => eval₂_C coeff root
  have mapVar (i : ℕ) : v.getD i 0 = specialize (poly (cert.2.1.getD i [])) :=
    map_getD _ [] 0 (by simp [poly]) _ _
  simpa only [value_map, constant, Function.comp_def, mapVar, map_mul, root_zero, zero_mul,
    List.getD_eq_get _ _ j] using same

open IntermediateField in
/-- Use one primitive element for the finitely many coordinates of a solution.
The minimal polynomial divides every equation evaluated on their representatives. -/
theorem verifies_of_solvable {E : Type} [Field E] [Algebra R E] [Algebra.IsAlgebraic R E]
    {system : System R} (soluble : Solvable (algebraMap R E) system) : ∃ cert, Verifies system cert := by
  classical
  obtain ⟨v, solution⟩ := soluble
  let s : Set E := {x | x ∈ v}
  have finite : s.Finite := by
    change ({x | x ∈ v} : Set E).Finite
    simp
  let : Finite s := finite
  let F := IntermediateField.adjoin R s
  let : FiniteDimensional R F := finiteDimensional_adjoin (fun e _ => Algebra.IsIntegral.isIntegral e)
  obtain ⟨generator, generates⟩ := Field.exists_primitive_element R F
  let root : E := generator.val
  let minimal := minpoly R root
  have integral : IsIntegral R root := Algebra.IsIntegral.isIntegral root
  have monic : minimal.Monic := minpoly.monic integral
  have lift (x : {x // x ∈ v}) : ∃ p : R[X], aeval root p = x.val := by
    let y : F := ⟨x.val, subset_adjoin R _ x.property⟩
    have integral_gen : IsIntegral R generator := IsIntegral.of_finite R generator
    have member : y ∈ Algebra.adjoin R ({generator} : Set F) := by
      rw [← adjoin_simple_toSubalgebra_of_isAlgebraic integral_gen.isAlgebraic, generates]
      trivial
    rw [Algebra.adjoin_singleton_eq_range_aeval] at member
    obtain ⟨p, eval⟩ := member
    exact ⟨p, (aeval_algHom_apply F.val generator p).trans (congrArg Subtype.val eval)⟩
  let repr := v.attach.map fun e => (lift e).choose
  let coeffList (p : R[X]) := below p (p.natDegree + 1)
  let vars := repr.map coeffList
  have eval_repr : repr.map (aeval root : R[X] → E) = v := by
    rw [List.map_map]
    calc
      _ = v.attach.map Subtype.val := List.map_congr_left fun e _ => (lift e).choose_spec
      _ = v := by simpa only [id_eq, List.map_id_fun] using (List.attach_map_val (l := v) (f := id))
  have eval_vars (i : ℕ) : (aeval root).toRingHom (poly (vars.getD i [])) = v.getD i 0 := by
    by_cases inside : i < repr.length
    · have inlet : i < vars.length := by simpa [vars] using inside
      have output : i < (repr.map (aeval root : R[X] → E)).length := by simpa using inside
      rw [List.getD_eq_getElem _ _ inlet, ← eval_repr, List.getD_eq_getElem _ _ output]
      simp only [vars, coeffList, List.getElem_map, poly_below]
      rfl
    · have inlet : vars.length ≤ i := by simpa [vars] using Nat.le_of_not_gt inside
      have output : (repr.map (aeval root : R[X] → E)).length ≤ i := by simpa using Nat.le_of_not_gt inside
      rw [List.getD_eq_default _ _ inlet, ← eval_repr, List.getD_eq_default _ _ output, poly, map_zero]
  have divides (j : Fin system.length) :
      ∃ p : R[X], value C (fun i => poly (vars.getD i [])) (system.get j) = minimal * p := by
    apply minpoly.dvd R root
    have constant : (aeval root).toRingHom.comp C = algebraMap R E := RingHom.ext fun a => aeval_C root a
    change (aeval root).toRingHom _ = 0
    rw [value_map, constant]
    simpa only [Function.comp_def, eval_vars] using solution (system.get j) (List.get_mem _ _)
  let quotients := List.ofFn fun j => coeffList (divides j).choose
  refine ⟨⟨below minimal minimal.natDegree, vars, quotients⟩, ?_⟩
  constructor
  · simpa [below] using minpoly.natDegree_pos integral
  · intro j hj x _
    let i : Fin system.length := ⟨j, hj⟩
    apply (checkAt_iff _ _ _ _).mpr
    apply congrArg (eval (x : R))
    have output : j < quotients.length := by simpa [quotients] using hj
    change value C (fun k => poly (vars.getD k [])) (system.getD j []) =
      modulus (below minimal minimal.natDegree) * poly (quotients.getD j [])
    rw [modulus_below minimal monic, List.getD_eq_get _ _ i, List.getD_eq_getElem _ _ output]
    simp only [quotients, List.getElem_ofFn, coeffList, poly_below]
    exact (divides i).choose_spec

end Undec.Recognition.PolynomialCertificates
