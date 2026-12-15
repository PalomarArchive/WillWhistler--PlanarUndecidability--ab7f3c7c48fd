module

public import Undec.Group.InverseWordChoices
public import Undec.Group.Quasimorphism
public import Undec.Network.CSPFiveDegrees
public import Undec.Network.RankOneTensor
public import Undec.Network.Switch

/-! The obstruction to real rank-one switches on at most five CSP values. -/

@[expose] public section

namespace Undec.Lettering

open scoped BigOperators

variable {q n : ℕ} {Γ : Type} [Group Γ] (L : Lettering q Γ)

private theorem constraintReading_append {m : ℕ} (a : Fin n → Fin q) (b : Fin m → Fin q) :
    L.constraintReading (Fin.append a b) = L.constraintReading a * L.constraintReading b := by
  unfold constraintReading
  simp only [List.ofFn_add, List.prod_append, Fin.append_left', Fin.append_right]

variable (c : Qbar) (f : Fin n → Fin q → Qbar) (P : Signature Qbar q)

local notation "F" => Signature.rankOneTensorProduct c f P

/-- Lemma 9.19. A nonzero real tensor with a rank-one prefix and a supported
neutral payload configuration has two configurations reading conjugate inverses. -/
theorem exists_conj_inv_real_switch (small : q ≤ 5) (emb : Qbar →ₐ[ℚ] ℂ)
    (unary : L.ReadsTrivially (equality Qbar q 1))
    (binary : L.ReadsTrivially (equality Qbar q 2))
    (ternary : L.ReadsTrivially (equality Qbar q 3))
    (nonzero : ∃ x, (F).table x ≠ 0) (real : ∀ x, (emb ((F).table x)).im = 0)
    (payload : ∃ a, L.coefficient P a ≠ 0 ∧ L.constraintReading a = 1) :
    ∃ a b, L.coefficient F a ≠ 0 ∧ L.coefficient F b ≠ 0 ∧
      IsConj (L.constraintReading a) (L.constraintReading b)⁻¹ := by
  classical
  obtain ⟨hc, a, b, pairs⟩ := L.exists_rankOne_real_inversePairs emb binary c f P nonzero real
  obtain ⟨p, hp, neutral⟩ := payload
  let g (i : Fin n) := L.deg (a i)
  have choices : ∃ r s : Fin n → Γ,
      (∀ i, (r i = g i ∧ s i = (g i)⁻¹) ∨ (r i = (g i)⁻¹ ∧ s i = g i)) ∧
        IsConj (List.ofFn r).prod (List.ofFn s).prod⁻¹ := by
    rcases L.degree_cases_of_le_five (L.grades_csp_of_one_two_three unary binary ternary) small with
      commutes | ⟨u, v, hu, hv, cover⟩
    · exact ⟨g, fun i => (g i)⁻¹, fun _ => Or.inl ⟨rfl, rfl⟩,
        isConj_orderedProd_inverse_of_commute g (fun i j => commutes (a i) (a j))⟩
    · exact exists_inverse_word_choices_two_cycles g u v hu hv (fun i => cover (a i))
  obtain ⟨r, s, available, conjugate⟩ := choices
  have mem_r (i : Fin n) : r i = g i ∨ r i = (g i)⁻¹ := (available i).imp And.left And.left
  have mem_s (i : Fin n) : s i = g i ∨ s i = (g i)⁻¹ :=
    (or_comm.mp (available i)).imp And.right And.right
  let select (d : Fin n → Γ) (i : Fin n) := if d i = g i then a i else b i
  have realized (d : Fin n → Γ) (member : ∀ i, d i = g i ∨ d i = (g i)⁻¹) (i : Fin n) :
      L.basis.repr (f i) (select d i) ≠ 0 ∧ L.deg (select d i) = d i := by
    by_cases same : d i = g i
    · simp only [select, ite_eq_left same]
      exact ⟨(pairs i).1, same.symm⟩
    · simp only [select, ite_eq_right same]
      exact ⟨(pairs i).2.1, (pairs i).2.2.trans ((member i).resolve_left same).symm⟩
  have reads (d : Fin n → Γ) (member : ∀ i, d i = g i ∨ d i = (g i)⁻¹) :
      L.constraintReading (Fin.append (select d) p) = (List.ofFn d).prod := by
    rw [L.constraintReading_append, neutral, mul_one]
    unfold constraintReading
    simp_rw [(realized d member _).2]
  have supported (d : Fin n → Γ) (member : ∀ i, d i = g i ∨ d i = (g i)⁻¹) :
      L.coefficient F (Fin.append (select d) p) ≠ 0 := by
    rw [L.coefficient_rankOneTensorProduct]
    exact mul_ne_zero (mul_ne_zero hc (Finset.prod_ne_zero_iff.mpr fun i _ =>
      (realized d member i).1)) hp
  refine ⟨Fin.append (select r) p, Fin.append (select s) p, supported r mem_r, supported s mem_s, ?_⟩
  change IsConj (L.constraintReading (n := n + P.arity) (Fin.append (select r) p))
    (L.constraintReading (n := n + P.arity) (Fin.append (select s) p))⁻¹
  rw [reads r mem_r, reads s mem_s]
  exact conjugate

/-- Lemma 9.19. An ambient-invariant homogeneous quasimorphism on a normal subgroup
cannot be strictly positive on every configuration of the real switch. -/
theorem real_switch_not_positive (small : q ≤ 5) (emb : Qbar →ₐ[ℚ] ℂ)
    (unary : L.ReadsTrivially (equality Qbar q 1))
    (binary : L.ReadsTrivially (equality Qbar q 2))
    (ternary : L.ReadsTrivially (equality Qbar q 3))
    (nonzero : ∃ x, (F).table x ≠ 0) (real : ∀ x, (emb ((F).table x)).im = 0)
    (payload : ∃ a, L.coefficient P a ≠ 0 ∧ L.constraintReading a = 1)
    (H : Subgroup Γ) [H.Normal] (φ : Quasimorphism H) (homogeneous : Quasimorphism.Homogeneous φ)
    (invariant : ∀ (t : Γ) (g : H),
      φ ⟨t * g.val * t⁻¹, Subgroup.Normal.conj_mem inferInstance _ g.property t⟩ = φ g) :
    ¬ ∀ a, L.coefficient F a ≠ 0 → ∃ ha : L.constraintReading a ∈ H, 0 < φ ⟨L.constraintReading a, ha⟩ := by
  intro positive
  obtain ⟨a, b, ha, hb, conjugate⟩ :=
    L.exists_conj_inv_real_switch c f P small emb unary binary ternary nonzero real payload
  obtain ⟨ma, pa⟩ := positive a ha
  obtain ⟨mb, pb⟩ := positive b hb
  obtain ⟨t, ht⟩ := isConj_iff.mp conjugate
  let x : H := ⟨L.constraintReading a, ma⟩
  let y : H := ⟨L.constraintReading b, mb⟩
  have inv : (⟨t * x.val * t⁻¹, Subgroup.Normal.conj_mem inferInstance _ x.property t⟩ : H) = y⁻¹ :=
    Subtype.ext ht
  have same := invariant t x
  rw [inv, homogeneous.antisymmetric y] at same
  change 0 < φ x at pa
  change 0 < φ y at pb
  linarith

end Undec.Lettering
