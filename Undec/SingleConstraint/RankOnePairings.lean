module

public import Undec.Network.EntriesAndDegrees

/-! Supports and bilinear pairings of unary factors. -/

@[expose] public section

namespace Undec.SingleConstraint

open scoped BigOperators

variable {q : ℕ}

/-- The domain values at which a unary factor is nonzero. -/
noncomputable def rankOneSupport (f : Fin q → Qbar) : Finset (Fin q) := by
  classical
  exact Finset.univ.filter fun x => f x ≠ 0

@[simp] theorem mem_rankOneSupport {f : Fin q → Qbar} {x : Fin q} :
    x ∈ rankOneSupport f ↔ f x ≠ 0 := by
  classical
  simp [rankOneSupport]

/-- The contribution of a degree-two equality variable between two factors. -/
noncomputable def rankOnePairing (f g : Fin q → Qbar) : Qbar := ∑ x, f x * g x

theorem rankOnePairing_comm (f g : Fin q → Qbar) : rankOnePairing f g = rankOnePairing g f :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem rankOnePairing_self_ne_zero_of_real (emb : Qbar →ₐ[ℚ] ℂ) (f : Fin q → Qbar)
    (nonzero : f ≠ 0) (real : ∀ x, (emb (f x)).im = 0) : rankOnePairing f f ≠ 0 :=
  selfPairing_ne_zero_of_real emb f nonzero real

theorem rankOnePairing_smul_left (c : Qbar) (f g : Fin q → Qbar) :
    rankOnePairing (c • f) g = c * rankOnePairing f g := by
  simp only [rankOnePairing, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

theorem rankOneSupport_smul (c : Qbar) (nonzero : c ≠ 0) (f : Fin q → Qbar) :
    rankOneSupport (c • f) = rankOneSupport f := by
  ext x
  simp [nonzero]

theorem sum_eq_sum_of_rankOneSupport_subset {f : Fin q → Qbar} {s : Finset (Fin q)}
    (subset : rankOneSupport f ⊆ s) : (∑ x, f x) = ∑ x ∈ s, f x := by
  apply (Finset.sum_subset (Finset.subset_univ _) ?_).symm
  intro x _ outside
  by_contra nonzero
  exact outside (subset (mem_rankOneSupport.mpr nonzero))

theorem rankOnePairing_eq_sum_inter (f g : Fin q → Qbar) : rankOnePairing f g =
    ∑ x ∈ rankOneSupport f ∩ rankOneSupport g, f x * g x := by
  classical
  apply (Finset.sum_subset (Finset.subset_univ _) ?_).symm
  intro x _ outside
  by_contra nonzero
  obtain ⟨hf, hg⟩ := mul_ne_zero_iff.mp nonzero
  exact outside (Finset.mem_inter.mpr ⟨mem_rankOneSupport.mpr hf, mem_rankOneSupport.mpr hg⟩)

/-- A nonzero function of zero sum uses at least two domain values. -/
theorem rankOneSupport_card_ge_two {f : Fin q → Qbar} (nonzero : f ≠ 0)
    (sum_zero : (∑ x, f x) = 0) : 2 ≤ (rankOneSupport f).card := by
  classical
  obtain ⟨x, hx⟩ := Function.ne_iff.mp nonzero
  have positive : 0 < (rankOneSupport f).card := Finset.card_pos.mpr ⟨x, mem_rankOneSupport.mpr hx⟩
  by_contra! small
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (show (rankOneSupport f).card = 1 by omega)
  have hn : f a ≠ 0 := mem_rankOneSupport.mp (by simp [ha])
  have reads := sum_eq_sum_of_rankOneSupport_subset (show rankOneSupport f ⊆ {a} from ha.le)
  exact hn (by simpa [sum_zero] using reads.symm)

/-- Two zero-sum factors with intersecting two-element supports pair nontrivially. -/
theorem rankOnePairing_ne_zero_of_two_supports {f g : Fin q → Qbar}
    (sum_f : (∑ x, f x) = 0) (sum_g : (∑ x, g x) = 0)
    (card_f : (rankOneSupport f).card = 2) (card_g : (rankOneSupport g).card = 2)
    (intersects : ¬ Disjoint (rankOneSupport f) (rankOneSupport g)) : rankOnePairing f g ≠ 0 := by
  classical
  by_cases same : rankOneSupport f = rankOneSupport g
  · obtain ⟨a, b, different, support⟩ := Finset.card_eq_two.mp card_f
    have support_g : rankOneSupport g = {a, b} := same.symm.trans support
    have f_b : f b = -f a := by
      have sum := (sum_eq_sum_of_rankOneSupport_subset support.le).symm.trans sum_f
      rw [Finset.sum_pair different] at sum
      exact eq_neg_of_add_eq_zero_right sum
    have g_b : g b = -g a := by
      have sum := (sum_eq_sum_of_rankOneSupport_subset support_g.le).symm.trans sum_g
      rw [Finset.sum_pair different] at sum
      exact eq_neg_of_add_eq_zero_right sum
    have f_a : f a ≠ 0 := mem_rankOneSupport.mp (by simp [support])
    have g_a : g a ≠ 0 := mem_rankOneSupport.mp (by simp [support_g])
    rw [rankOnePairing_eq_sum_inter, support, support_g, Finset.inter_self, Finset.sum_pair different,
      f_b, g_b, neg_mul_neg, ← two_mul]
    exact mul_ne_zero (by norm_num) (mul_ne_zero f_a g_a)
  · let s := rankOneSupport f ∩ rankOneSupport g
    have positive : 0 < s.card := Finset.card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp intersects)
    have small : s.card < 2 := by
      by_contra! large
      have f_eq : s = rankOneSupport f :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (card_f ▸ large)
      have g_eq : s = rankOneSupport g :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (card_g ▸ large)
      exact same (f_eq.symm.trans g_eq)
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (show s.card = 1 by omega)
    have both : a ∈ rankOneSupport f ∧ a ∈ rankOneSupport g :=
      Finset.mem_inter.mp (show a ∈ s by simp [ha])
    rw [rankOnePairing_eq_sum_inter, show rankOneSupport f ∩ rankOneSupport g = {a} from ha,
      Finset.sum_singleton]
    exact mul_ne_zero (mem_rankOneSupport.mp both.1) (mem_rankOneSupport.mp both.2)

/-- In the zero-sum plane on three values, the functions orthogonal to a nonzero
function lie on a line. -/
theorem exists_smul_of_three_support_orthogonal {s : Finset (Fin q)} (card : s.card = 3)
    {f g h : Fin q → Qbar} (support_f : rankOneSupport f ⊆ s)
    (support_g : rankOneSupport g ⊆ s) (support_h : rankOneSupport h ⊆ s)
    (sum_f : (∑ x, f x) = 0) (sum_g : (∑ x, g x) = 0) (sum_h : (∑ x, h x) = 0)
    (nonzero_g : g ≠ 0) (nonzero_h : h ≠ 0)
    (pair_f : rankOnePairing f h = 0) (pair_g : rankOnePairing g h = 0) : ∃ t : Qbar, f = t • g := by
  classical
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp card
  have sum_three (u : Fin q → Qbar) : (∑ x ∈ ({a, b, c} : Finset (Fin q)), u x) =
      u a + u b + u c := by
    rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc, add_assoc]
  have sum_coords (u : Fin q → Qbar) (support : rankOneSupport u ⊆ {a, b, c})
      (sum : (∑ x, u x) = 0) : u a + u b + u c = 0 := by
    rw [sum_eq_sum_of_rankOneSupport_subset support, sum_three] at sum
    exact sum
  have pair_coords (u : Fin q → Qbar) (support : rankOneSupport u ⊆ {a, b, c}) :
      rankOnePairing u h = u a * h a + u b * h b + u c * h c := by
    have included : rankOneSupport (fun x => u x * h x) ⊆ {a, b, c} := fun x hx =>
      support (mem_rankOneSupport.mpr (mul_ne_zero_iff.mp (mem_rankOneSupport.mp hx)).1)
    unfold rankOnePairing
    rw [sum_eq_sum_of_rankOneSupport_subset included, sum_three]
  have outside {u : Fin q → Qbar} (support : rankOneSupport u ⊆ {a, b, c})
      {x : Fin q} (hx : x ∉ ({a, b, c} : Finset (Fin q))) : u x = 0 := by
    by_contra hn
    exact hx (support (mem_rankOneSupport.mpr hn))
  have zero_of_coords (u : Fin q → Qbar) (support : rankOneSupport u ⊆ {a, b, c})
      (u_a : u a = 0) (u_b : u b = 0) (u_c : u c = 0) : u = 0 := by
    funext x
    by_cases hx : x ∈ ({a, b, c} : Finset (Fin q))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact u_a
      · exact u_b
      · exact u_c
    · exact outside support hx
  have sf := sum_coords f support_f sum_f
  have sg := sum_coords g support_g sum_g
  have sh := sum_coords h support_h sum_h
  rw [pair_coords f support_f] at pair_f
  rw [pair_coords g support_g] at pair_g
  let A := h a - h c
  let B := h b - h c
  have linear_f : f a * A + f b * B = 0 := by
    dsimp [A, B]
    linear_combination pair_f - h c * sf
  have linear_g : g a * A + g b * B = 0 := by
    dsimp [A, B]
    linear_combination pair_g - h c * sg
  have coefficients : A ≠ 0 ∨ B ≠ 0 := by
    by_contra! both
    have ha : h a = h c := sub_eq_zero.mp both.1
    have hb : h b = h c := sub_eq_zero.mp both.2
    have three : 3 * h c = 0 := by linear_combination sh - ha - hb
    have hc := (mul_eq_zero.mp three).resolve_left (by norm_num)
    exact nonzero_h (zero_of_coords h support_h (ha.trans hc) (hb.trans hc) hc)
  have cross : f a * g b = f b * g a := by
    apply sub_eq_zero.mp
    rcases coefficients with nonzero | nonzero
    · have factor : (f a * g b - f b * g a) * A = 0 := by
        linear_combination g b * linear_f - f b * linear_g
      exact (mul_eq_zero.mp factor).resolve_right nonzero
    · have factor : (f a * g b - f b * g a) * B = 0 := by
        linear_combination f a * linear_g - g a * linear_f
      exact (mul_eq_zero.mp factor).resolve_right nonzero
  have rebuild (t : Qbar) (at_a : f a = t * g a) (at_b : f b = t * g b) : f = t • g := by
    have at_c : f c = t * g c := by linear_combination sf - t * sg - at_a - at_b
    funext x
    change f x = t * g x
    by_cases hx : x ∈ ({a, b, c} : Finset (Fin q))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact at_a
      · exact at_b
      · exact at_c
    · rw [outside support_f hx, outside support_g hx, mul_zero]
  by_cases ga : g a ≠ 0
  · refine ⟨f a / g a, rebuild _ (div_mul_cancel₀ _ ga).symm ?_⟩
    rw [div_mul_eq_mul_div, cross, mul_div_cancel_right₀ _ ga]
  · push Not at ga
    have gb : g b ≠ 0 := by
      intro zero
      have gc : g c = 0 := by simpa [ga, zero] using sg
      exact nonzero_g (zero_of_coords g support_g ga zero gc)
    refine ⟨f b / g b, rebuild _ ?_ (div_mul_cancel₀ _ gb).symm⟩
    rw [div_mul_eq_mul_div, ← cross, mul_div_cancel_right₀ _ gb]

end Undec.SingleConstraint
