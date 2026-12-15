module

public import Undec.Core.Holant.Problem.PlanarPottsSubsetComponents
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The scaled flow-support transform

For each finite set of edge occurrences, inclusion-exclusion over selected
occurrences turns the Fortuin–Kasteleyn component coefficients into a
flow-support polynomial. The integral version multiplies the usual flow
polynomial by `q ^ vertexCount`; it has no division and is valid at `q = 0`.

An occurrence may be a loop, and different occurrences may have the same
endpoints. The generic identity never inspects endpoints. The public-map
specialization uses exactly the edge representatives and component quotient
from `PlanarPottsSubsetComponents`.
-/

@[expose] public section

open Polynomial

namespace Undec.Core.Holant.Problem

variable {E : Type*} [DecidableEq E]

private theorem sum_negX_powerset (s : Finset E) :
    (∑ c ∈ s.powerset, (-X : Polynomial ℤ) ^ c.card) =
      (1 - X) ^ s.card := by
  classical
  have h := Finset.prod_add
    (fun _ : E => (-X : Polynomial ℤ))
    (fun _ : E => (1 : Polynomial ℤ)) s
  simpa [add_comm, sub_eq_add_neg] using h.symm

private theorem sum_supersets (s a : Finset E) (ha : a ⊆ s)
    (f : Finset E → Polynomial ℤ) :
    (∑ b ∈ s.powerset, if a ⊆ b then f b else 0) =
      ∑ c ∈ (s \ a).powerset, f (a ∪ c) := by
  classical
  rw [← Finset.sum_filter]
  apply Finset.sum_bij (fun b _ => b \ a)
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_powerset] at hb
    exact Finset.mem_powerset.mpr
      (Finset.sdiff_subset_sdiff hb.1 (Finset.Subset.rfl))
  · intro b hb d hd hbd
    have hab : a ⊆ b := (Finset.mem_filter.mp hb).2
    have had : a ⊆ d := (Finset.mem_filter.mp hd).2
    calc
      b = a ∪ (b \ a) := (Finset.union_sdiff_of_subset hab).symm
      _ = a ∪ (d \ a) := by rw [hbd]
      _ = d := Finset.union_sdiff_of_subset had
  · intro c hc
    refine ⟨a ∪ c, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_powerset]
      constructor
      · apply Finset.union_subset ha
        exact (Finset.mem_powerset.mp hc).trans Finset.sdiff_subset
      · exact Finset.subset_union_left
    · exact Finset.union_sdiff_cancel_left
        (Finset.disjoint_sdiff.mono_right
          (Finset.mem_powerset.mp hc))
  · intro b hb
    exact congrArg f (Finset.union_sdiff_of_subset
      (Finset.mem_filter.mp hb).2).symm

/-- Finite edge-set Möbius inversion in polynomial form. -/
theorem mobius_powerset_transform (s : Finset E)
    (f : Finset E → Polynomial ℤ) :
    (∑ b ∈ s.powerset,
      ∑ a ∈ b.powerset,
        f a * (-1 : Polynomial ℤ) ^ (b.card - a.card) * X ^ b.card) =
      ∑ a ∈ s.powerset,
        f a * X ^ a.card * (1 - X) ^ (s.card - a.card) := by
  classical
  calc
    (∑ b ∈ s.powerset,
      ∑ a ∈ b.powerset,
        f a * (-1 : Polynomial ℤ) ^ (b.card - a.card) * X ^ b.card) =
        ∑ b ∈ s.powerset, ∑ a ∈ s.powerset,
          if a ⊆ b then
            f a * (-1 : Polynomial ℤ) ^ (b.card - a.card) * X ^ b.card
          else 0 := by
            apply Finset.sum_congr rfl
            intro b hb
            rw [← Finset.sum_filter]
            congr 1
            ext a
            simp only [Finset.mem_filter, Finset.mem_powerset]
            constructor
            · intro hab
              exact ⟨hab.trans (Finset.mem_powerset.mp hb), hab⟩
            · exact And.right
    _ = ∑ a ∈ s.powerset, ∑ b ∈ s.powerset,
          if a ⊆ b then
            f a * (-1 : Polynomial ℤ) ^ (b.card - a.card) * X ^ b.card
          else 0 := Finset.sum_comm
    _ = ∑ a ∈ s.powerset,
          f a * X ^ a.card * (1 - X) ^ (s.card - a.card) := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [sum_supersets s a (Finset.mem_powerset.mp ha)]
      have hfactor : ∀ c ∈ (s \ a).powerset,
          f a * (-1 : Polynomial ℤ) ^ ((a ∪ c).card - a.card) *
              X ^ (a ∪ c).card =
            (f a * X ^ a.card) * (-X) ^ c.card := by
        intro c hc
        have hdisj : Disjoint a c :=
          Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hc)
        rw [Finset.card_union_of_disjoint hdisj, Nat.add_sub_cancel_left,
          pow_add, neg_pow]
        ring
      have hsum :
          (∑ c ∈ (s \ a).powerset,
            f a * (-1 : Polynomial ℤ) ^ ((a ∪ c).card - a.card) *
              X ^ (a ∪ c).card) =
          ∑ c ∈ (s \ a).powerset,
            (f a * X ^ a.card) * (-X) ^ c.card := by
        apply Finset.sum_congr rfl
        exact hfactor
      rw [hsum, ← Finset.mul_sum, sum_negX_powerset,
        Finset.card_sdiff_of_subset (Finset.mem_powerset.mp ha)]

/-- The integral flow-support coefficient. When `c a` is the component
count and `n` the vertex count, this is `q ^ n` times the usual flow
coefficient, for nonzero `q`. -/
def scaledFlowCoefficient (q : ℤ) (c : Finset E → ℕ)
    (b : Finset E) : ℤ :=
  ∑ a ∈ b.powerset,
    (-1 : ℤ) ^ (b.card - a.card) * q ^ (a.card + c a)

/-- The scaled flow-support polynomial, indexed by distinct edge
occurrences. -/
noncomputable def scaledFlowPolynomial (q : ℤ) (s : Finset E)
    (c : Finset E → ℕ) : Polynomial ℤ :=
  ∑ b ∈ s.powerset, C (scaledFlowCoefficient q c b) * X ^ b.card

/-- Flow-support inclusion-exclusion using the cycle rank of each selected
edge set. The rank bound makes every exponent an ordinary natural power. -/
def flowSupportCoefficient (q : ℤ) (rank : Finset E → ℕ)
    (b : Finset E) : ℤ :=
  ∑ a ∈ b.powerset,
    (-1 : ℤ) ^ (b.card - a.card) * q ^ (a.card - rank a)

/-- The flow-support polynomial before scaling by the vertex factor. -/
noncomputable def flowSupportPolynomial (q : ℤ) (s : Finset E)
    (rank : Finset E → ℕ) : Polynomial ℤ :=
  ∑ b ∈ s.powerset, C (flowSupportCoefficient q rank b) * X ^ b.card

omit [DecidableEq E] in
/-- The integral scaled coefficient equals `q ^ n` times the ordinary
flow-support coefficient under the rank-component identity. -/
theorem scaledFlowCoefficient_eq_pow_mul_flowSupport
    (q : ℤ) (n : ℕ) (c rank : Finset E → ℕ) (b : Finset E)
    (h : ∀ a ⊆ b, rank a + c a = n ∧ rank a ≤ a.card) :
    scaledFlowCoefficient q c b =
      q ^ n * flowSupportCoefficient q rank b := by
  classical
  unfold scaledFlowCoefficient flowSupportCoefficient
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  obtain ⟨hcount, hrank⟩ := h a (Finset.mem_powerset.mp ha)
  have hexp : n + (a.card - rank a) = a.card + c a := by omega
  rw [← mul_assoc, mul_comm (q ^ n), mul_assoc,
    ← pow_add, hexp]

omit [DecidableEq E] in
/-- Scaling holds for the whole polynomial when the rank-component
identity and the rank bound hold for every selected edge set. No
nonzero condition on `q` is needed. -/
theorem scaledFlowPolynomial_eq_pow_mul_flowSupport
    (q : ℤ) (n : ℕ) (s : Finset E) (c rank : Finset E → ℕ)
    (h : ∀ a ⊆ s, rank a + c a = n ∧ rank a ≤ a.card) :
    scaledFlowPolynomial q s c =
      C (q ^ n) * flowSupportPolynomial q s rank := by
  classical
  unfold scaledFlowPolynomial flowSupportPolynomial
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  have hbsub := Finset.mem_powerset.mp hb
  rw [scaledFlowCoefficient_eq_pow_mul_flowSupport q n c rank b
    (fun a ha => h a (ha.trans hbsub))]
  simp only [map_mul]
  ring

omit [DecidableEq E] in
/-- Over the rationals, nonzero `q` permits division by the vertex
factor. This is the unscaled flow-support polynomial identity. -/
theorem flowSupportPolynomial_map_eq_unscaled
    (q : ℤ) (hq : q ≠ 0) (n : ℕ) (s : Finset E)
    (c rank : Finset E → ℕ)
    (h : ∀ a ⊆ s, rank a + c a = n ∧ rank a ≤ a.card) :
    Polynomial.map (Int.castRingHom ℚ)
        (flowSupportPolynomial q s rank) =
      C (((q : ℚ) ^ n)⁻¹) *
        Polynomial.map (Int.castRingHom ℚ)
          (scaledFlowPolynomial q s c) := by
  classical
  have hqrat : (q : ℚ) ≠ 0 := by exact_mod_cast hq
  have hqpow : (q : ℚ) ^ n ≠ 0 := pow_ne_zero n hqrat
  have hscaled := scaledFlowPolynomial_eq_pow_mul_flowSupport
    q n s c rank h
  have hmapped :
      Polynomial.map (Int.castRingHom ℚ)
          (scaledFlowPolynomial q s c) =
        C ((q : ℚ) ^ n) *
          Polynomial.map (Int.castRingHom ℚ)
            (flowSupportPolynomial q s rank) := by
    have hpow : (Int.castRingHom ℚ) (q ^ n) = (q : ℚ) ^ n :=
      map_pow (Int.castRingHom ℚ) q n
    simpa only [Polynomial.map_mul, Polynomial.map_C, hpow] using
      congrArg (Polynomial.map (Int.castRingHom ℚ)) hscaled
  calc
    Polynomial.map (Int.castRingHom ℚ)
        (flowSupportPolynomial q s rank) =
      1 * Polynomial.map (Int.castRingHom ℚ)
        (flowSupportPolynomial q s rank) := (one_mul _).symm
    _ = C (((q : ℚ) ^ n)⁻¹) *
          (C ((q : ℚ) ^ n) *
            Polynomial.map (Int.castRingHom ℚ)
              (flowSupportPolynomial q s rank)) := by
          rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hqpow, map_one,
            one_mul]
    _ = C (((q : ℚ) ^ n)⁻¹) *
          Polynomial.map (Int.castRingHom ℚ)
            (scaledFlowPolynomial q s c) := by rw [hmapped]

/-- The coefficient row of the subset-component Potts polynomial. -/
def pottsCoefficient (q : ℤ) (s : Finset E)
    (c : Finset E → ℕ) (i : ℕ) : ℤ :=
  ∑ a ∈ s.powersetCard i, q ^ c a

/-- The scaled flow polynomial as a Bernstein sum over selected edges. -/
theorem scaledFlowPolynomial_eq_componentSum (q : ℤ)
    (s : Finset E) (c : Finset E → ℕ) :
    scaledFlowPolynomial q s c =
      ∑ a ∈ s.powerset,
        C (q ^ c a) * (C q * X) ^ a.card *
          (1 - X) ^ (s.card - a.card) := by
  classical
  have hleft : scaledFlowPolynomial q s c =
      ∑ b ∈ s.powerset,
        ∑ a ∈ b.powerset,
          C (q ^ (a.card + c a)) *
            (-1 : Polynomial ℤ) ^ (b.card - a.card) * X ^ b.card := by
    unfold scaledFlowPolynomial scaledFlowCoefficient
    apply Finset.sum_congr rfl
    intro b hb
    rw [map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a ha
    simp only [map_mul, map_pow, map_neg, map_one]
    ring
  rw [hleft, mobius_powerset_transform]
  apply Finset.sum_congr rfl
  intro a ha
  simp only [pow_add, map_mul, map_pow, mul_pow]
  ring

omit [DecidableEq E] in
theorem pottsCoefficient_eq_coeff_expansion (q : ℤ)
    (s : Finset E) (c : Finset E → ℕ) (i : ℕ) :
    pottsCoefficient q s c i =
      (∑ a ∈ s.powerset, C (q ^ c a) * X ^ a.card).coeff i := by
  classical
  rw [finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  unfold pottsCoefficient
  rw [Finset.powersetCard_eq_filter]
  simp only [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a ha
  by_cases h : a.card = i
  · simp only [h, ↓reduceIte]
  · simp only [ite_eq_right h, ite_eq_right (Ne.symm h)]

/-- Exact arithmetic transform from a Potts coefficient row to the
scaled flow polynomial. Only coefficients `0, …, m` are read. -/
noncomputable def scaledFlowFromPottsRow (q : ℤ) (m : ℕ)
    (z : ℕ → ℤ) : Polynomial ℤ :=
  ∑ i ∈ Finset.range (m + 1),
    C (z i) * (C q * X) ^ i * (1 - X) ^ (m - i)

/-- For nonzero `q`, divide the integral row transform by the vertex
factor after embedding its coefficients in `ℚ`. -/
noncomputable def flowSupportFromPottsRow (q : ℤ) (n m : ℕ)
    (z : ℕ → ℤ) : Polynomial ℚ :=
  C (((q : ℚ) ^ n)⁻¹) *
    Polynomial.map (Int.castRingHom ℚ)
      (scaledFlowFromPottsRow q m z)

/-- The algebraic Potts-to-flow-support transform, with integral scaling. -/
theorem scaledFlowPolynomial_eq_row (q : ℤ)
    (s : Finset E) (c : Finset E → ℕ) :
    scaledFlowPolynomial q s c =
      scaledFlowFromPottsRow q s.card (pottsCoefficient q s c) := by
  classical
  rw [scaledFlowPolynomial_eq_componentSum]
  unfold scaledFlowFromPottsRow
  rw [Finset.sum_powerset]
  apply Finset.sum_congr rfl
  intro i hi
  have hterm :
      (∑ a ∈ s.powersetCard i,
        C (q ^ c a) * (C q * X) ^ a.card *
          (1 - X) ^ (s.card - a.card)) =
        ∑ a ∈ s.powersetCard i,
          C (q ^ c a) * ((C q * X) ^ i *
            (1 - X) ^ (s.card - i)) := by
    apply Finset.sum_congr rfl
    intro a ha
    rw [(Finset.mem_powersetCard.mp ha).2]
    ring
  rw [hterm]
  unfold pottsCoefficient
  simp only [map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  ring

/-- The full unscaled flow-support polynomial is determined by the
Potts coefficient row under the rank-component hypotheses and `q ≠ 0`. -/
theorem flowSupportPolynomial_map_eq_row
    (q : ℤ) (hq : q ≠ 0) (n : ℕ) (s : Finset E)
    (c rank : Finset E → ℕ)
    (h : ∀ a ⊆ s, rank a + c a = n ∧ rank a ≤ a.card) :
    Polynomial.map (Int.castRingHom ℚ)
        (flowSupportPolynomial q s rank) =
      flowSupportFromPottsRow q n s.card (pottsCoefficient q s c) := by
  rw [flowSupportPolynomial_map_eq_unscaled q hq n s c rank h,
    scaledFlowPolynomial_eq_row]
  rfl

/-- Scaled flow-support polynomial for a public plane-map Potts input. -/
noncomputable def planarPottsQScaledFlowPolynomial
    (q : ℕ) (input : PlanarPottsInput) : Polynomial ℤ :=
  scaledFlowPolynomial (q : ℤ)
    (planarPottsEdgeRepresentatives input.val)
    (planarPottsSubsetComponentCount input)

/-- The public Potts polynomial's coefficient row determines the scaled
flow-support polynomial, including for maps with loops or parallel edge
occurrences. -/
theorem planarPottsQScaledFlowPolynomial_eq_coeffRow
    (q : ℕ) (input : PlanarPottsInput) :
    planarPottsQScaledFlowPolynomial q input =
      scaledFlowFromPottsRow (q : ℤ)
        (planarPottsEdgeRepresentatives input.val).card
        (fun i => (planarPottsQPolynomial q input).coeff i) := by
  classical
  unfold planarPottsQScaledFlowPolynomial
  rw [scaledFlowPolynomial_eq_row]
  congr 1
  funext i
  rw [pottsCoefficient_eq_coeff_expansion,
    planarPottsQPolynomial_eq_componentSum]
  simp only [Nat.cast_pow]

/-- The public q-state Potts coefficient row determines the unscaled
flow-support polynomial once the supplied rank agrees with the public
component count. The rank hypotheses remain explicit. -/
theorem planarPottsQFlowSupport_map_eq_coeffRow
    (q : ℕ) (hq : q ≠ 0) (input : PlanarPottsInput)
    (rank : Finset (Fin input.val.dartCount) → ℕ)
    (h : ∀ a ⊆ planarPottsEdgeRepresentatives input.val,
      rank a + planarPottsSubsetComponentCount input a =
          input.val.vertexCount ∧
        rank a ≤ a.card) :
    Polynomial.map (Int.castRingHom ℚ)
        (flowSupportPolynomial (q : ℤ)
          (planarPottsEdgeRepresentatives input.val) rank) =
      flowSupportFromPottsRow (q : ℤ) input.val.vertexCount
        (planarPottsEdgeRepresentatives input.val).card
        (fun i => (planarPottsQPolynomial q input).coeff i) := by
  have hqz : (q : ℤ) ≠ 0 := by exact_mod_cast hq
  have hscale := flowSupportPolynomial_map_eq_unscaled
    (q : ℤ) hqz input.val.vertexCount
    (planarPottsEdgeRepresentatives input.val)
    (planarPottsSubsetComponentCount input) rank h
  have hrow := planarPottsQScaledFlowPolynomial_eq_coeffRow q input
  have hrow' := congrArg
    (fun p : Polynomial ℤ =>
      C (((q : ℚ) ^ input.val.vertexCount)⁻¹) *
        Polynomial.map (Int.castRingHom ℚ) p) hrow
  have hqcast : ((q : ℤ) : ℚ) = (q : ℚ) := by norm_cast
  exact hscale.trans (by
    simpa only [planarPottsQScaledFlowPolynomial,
      flowSupportFromPottsRow, hqcast] using hrow')

/-- Degree selected by the E5 radial coefficient identity: the red
stretch length is `4k²N`, where `N` is the source edge count. -/
def pottsE5FlowTargetDegree (k sourceEdges : ℕ) : ℕ :=
  2 * k ^ 2 * sourceEdges +
    2 * k * (k + 1) * sourceEdges * (4 * k ^ 2 * sourceEdges)

/-- The exact coefficient needed after the public radial graph is
constructed. This is a coefficient-row identity; it does not assert the
radial graph construction or its separate diagonal-Tutte coefficient law. -/
theorem planarPottsQFlowSupport_e5TargetCoeff
    (q : ℕ) (hq : q ≠ 0)
    (source output : PlanarPottsInput) (k : ℕ)
    (rank : Finset (Fin output.val.dartCount) → ℕ)
    (h : ∀ a ⊆ planarPottsEdgeRepresentatives output.val,
      rank a + planarPottsSubsetComponentCount output a =
          output.val.vertexCount ∧
        rank a ≤ a.card) :
    ((flowSupportPolynomial (q : ℤ)
      (planarPottsEdgeRepresentatives output.val) rank).coeff
        (pottsE5FlowTargetDegree k source.val.edgeCount) : ℚ) =
      (flowSupportFromPottsRow (q : ℤ) output.val.vertexCount
        (planarPottsEdgeRepresentatives output.val).card
        (fun i => (planarPottsQPolynomial q output).coeff i)).coeff
          (pottsE5FlowTargetDegree k source.val.edgeCount) := by
  have hpoly := planarPottsQFlowSupport_map_eq_coeffRow
    q hq output rank h
  simpa [Polynomial.coeff_map, Int.castRingHom] using (congrArg
    (fun p : Polynomial ℚ =>
      p.coeff (pottsE5FlowTargetDegree k source.val.edgeCount)) hpoly)

end Undec.Core.Holant.Problem
