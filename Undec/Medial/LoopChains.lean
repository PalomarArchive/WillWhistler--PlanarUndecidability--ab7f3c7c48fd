module

public import Undec.Network.NonzeroCaps
public import Undec.Network.OpenProduct
public import Undec.Network.OpenRotation
public import Undec.Medial.LoopPowers
public import Undec.Medial.PairedBoundary

/-! Planar stacks of the open loop gadget, followed by projective separation of their values. -/

@[expose] public section

open scoped BigOperators

namespace Undec.Medial

open Undec.Core.Holant.TwoUnitPlane
open Network.EqualitySelectorClosure (payload table_payload)
open RestrictedCables (encode junction selectBits)

private abbrev LoopMatrix (K : Type) (q : ℕ) := Matrix (Fin q × Fin q) (Fin q × Fin q) K

private noncomputable abbrev loopMatrix (K : Type) [Field K] (q : ℕ) : LoopMatrix K q :=
  matrixValue (1, 1)

private def readMatrix {K : Type} {q : ℕ} (M : LoopMatrix K q) (a : Fin 4 → Fin q) : K :=
  M (a 0, a 1) (a 3, a 2)

private theorem payload_matrix {K : Type} [Field K] {q : ℕ} (a : Fin 4 → Fin q) :
    (payload K q).table a = readMatrix (loopMatrix K q) a := by
  rw [table_payload]
  change (if a 0 = a 3 ∧ a 1 = a 2 then (1 : K) else 0) +
    (if a 0 = a 1 ∧ a 2 = a 3 then 1 else 0) = matrixValue (1, 1) (a 0, a 1) (a 3, a 2)
  simp only [matrixValue, Matrix.add_apply, one_smul, Matrix.one_apply,
    Prod.mk.injEq, cupCapMatrix, equalityCupVector]
  by_cases h₀ : a 0 = a 1 <;> by_cases h₁ : a 2 = a 3 <;> simp [h₀, h₁, Ne.symm, Eq.symm]

private theorem read_matrix_mul {K : Type} [CommSemiring K] {q : ℕ} (A B : LoopMatrix K q)
    (a : Fin 4 → Fin q) :
    (∑ x : Fin q, ∑ y : Fin q, readMatrix A ![a 0, a 1, x, y] * readMatrix B ![y, x, a 2, a 3]) =
      readMatrix (A * B) a := by
  rw [readMatrix, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

/-- Glue the two outgoing blocks of one four-block code to the two incoming
blocks of the next while retaining their boundary orders. -/
abbrev stackCode (w : ℕ) (c d : Code) (j : ℕ) : Code :=
  (((((c.product d).rotateBoundary (5 * w)).closeBoundaryTail (6 * w) j).rotateBoundary w).closeBoundaryTail
    (4 * w) j).rotateBoundary (2 * w)

private theorem stackEquality {K : Type} [CommSemiring K] {q : ℕ} {p : Palette K q} {c d : Code}
    {V W : (Fin 4 → Fin q) → K} (hc : c.Realizes p V) (hd : d.Realizes p W)
    (j : Fin p.right.length) (hj : p.right.get j = equality K q 2) :
    (stackCode 1 c d j.val).Realizes p (fun a : Fin 4 → Fin q =>
      ∑ x : Fin q, ∑ y : Fin q, V ![a 0, a 1, x, y] * W ![y, x, a 2, a 3]) := by
  have h₀ := (hc.product hd).rotate 5
  have h₁ := (h₀.closeEquality (n := 6) j hj).rotate 1
  have h₂ := (h₁.closeEquality (n := 4) j hj).rotate 2
  refine h₂.congr fun a => ?_
  let state (x y : Fin q) : Fin 8 → Fin q :=
    (Fin.append (m := 6) (n := 2)
      ((Fin.append (m := 4) (n := 2) (a ∘ (Code.boundaryShift 4 2).symm) (fun _ => x)) ∘
        (Code.boundaryShift 6 1).symm) (fun _ => y)) ∘ (Code.boundaryShift 8 5).symm
  change (∑ x : Fin q, ∑ y : Fin q, V (state x y ∘ Fin.castAdd 4) * W (state x y ∘ Fin.natAdd 4)) = _
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  have left : state x y ∘ Fin.castAdd 4 = ![a 0, a 1, x, y] := by
    funext i
    fin_cases i <;> rfl
  have right : state x y ∘ Fin.natAdd 4 = ![y, x, a 2, a 3] := by
    funext i
    fin_cases i <;> rfl
  rw [left, right]

private def pairedSample {q : ℕ} (dual : Fin q → Fin q) (a : Fin 4 → Fin q) : Fin 4 → Fin q :=
  ![a 0, dual (a 1), a 2, dual (a 3)]

private theorem stackPairing {K : Type} [CommSemiring K] {q : ℕ} {p : Palette K q} {c d : Code}
    {V W : (Fin 4 → Fin q) → K} (hc : c.Realizes p V) (hd : d.Realizes p W)
    {dual : Fin q → Fin q} (inv : Function.Involutive dual)
    (j : Fin p.right.length) (hj : p.right.get j = FirstFamily.pairing K dual) :
    ∃ T : (Fin 4 → Fin q) → K, (stackCode 1 c d j.val).Realizes p T ∧ ∀ a : Fin 4 → Fin q,
      T (pairedSample dual a) = ∑ x : Fin q, ∑ y : Fin q,
        V (pairedSample dual ![a 0, a 1, x, y]) * W (pairedSample dual ![y, x, a 2, a 3]) := by
  have h₀ := (hc.product hd).rotate 5
  have h₁ := (h₀.closePairing (n := 6) j inv hj).rotate 1
  have h₂ := (h₁.closePairing (n := 4) j inv hj).rotate 2
  refine ⟨_, h₂, fun a => ?_⟩
  let state (x y : Fin q) : Fin 8 → Fin q :=
    (Fin.append (m := 6) (n := 2)
      ((Fin.append (m := 4) (n := 2) (pairedSample dual a ∘ (Code.boundaryShift 4 2).symm) ![x, dual x]) ∘
        (Code.boundaryShift 6 1).symm) ![y, dual y]) ∘ (Code.boundaryShift 8 5).symm
  change (∑ x : Fin q, ∑ y : Fin q,
    V (state x y ∘ Fin.castAdd 4) * W (state x y ∘ Fin.natAdd 4)) = _
  apply Finset.sum_congr rfl
  intro x _
  let e : Fin q ≃ Fin q := ⟨dual, dual, inv, inv⟩
  refine (Equiv.sum_comp e (fun y =>
    V (state x y ∘ Fin.castAdd 4) * W (state x y ∘ Fin.natAdd 4))).symm.trans ?_
  apply Finset.sum_congr rfl
  intro y _
  have left : state x (dual y) ∘ Fin.castAdd 4 = pairedSample dual ![a 0, a 1, x, y] := by
    funext i
    fin_cases i <;> rfl
  have right : state x (dual y) ∘ Fin.natAdd 4 = pairedSample dual ![y, x, a 2, a 3] := by
    funext i
    fin_cases i
    · exact inv y
    · rfl
    · rfl
    · rfl
  change V (state x (dual y) ∘ Fin.castAdd 4) * W (state x (dual y) ∘ Fin.natAdd 4) = _
  rw [left, right]

private theorem stackCable {K : Type} [CommSemiring K] {p : Palette K 2} {c d : Code}
    {V W : (Fin 8 → Fin 2) → K} (hc : c.Realizes p V) (hd : d.Realizes p W)
    (j : Fin p.right.length) (hj : p.right.get j = junction K) :
    ∃ T : (Fin 8 → Fin 2) → K, (stackCode 2 c d j.val).Realizes p T ∧ ∀ a : Fin 4 → Fin 2,
      T (encode false a) = ∑ x : Fin 2, ∑ y : Fin 2,
        V (encode false ![a 0, a 1, x, y]) * W (encode false ![y, x, a 2, a 3]) := by
  have h₀ := (hc.product hd).rotate 10
  have h₁ := (h₀.closeJunction (n := 12) j hj).rotate 2
  have h₂ := (h₁.closeJunction (n := 8) j hj).rotate 4
  let state (a : Fin 8 → Fin 2) (x y : Fin 2) : Fin 16 → Fin 2 :=
    (Fin.append (m := 12) (n := 4)
      ((Fin.append (m := 8) (n := 4) (a ∘ (Code.boundaryShift 8 4).symm) (selectBits x)) ∘
        (Code.boundaryShift 12 2).symm) (selectBits y)) ∘ (Code.boundaryShift 16 10).symm
  let T (a : Fin 8 → Fin 2) := ∑ x : Fin 2, ∑ y : Fin 2,
    V (state a x y ∘ Fin.castAdd 8) * W (state a x y ∘ Fin.natAdd 8)
  refine ⟨T, h₂.congr (fun a => by simp only [T, Fin.sum_univ_two]; rfl), fun a => ?_⟩
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  have left : state (encode false a) x y ∘ Fin.castAdd 8 = encode false ![a 0, a 1, x, y] := by
    funext i
    fin_cases i <;> rfl
  have right : state (encode false a) x y ∘ Fin.natAdd 8 = encode false ![y, x, a 2, a 3] := by
    funext i
    fin_cases i <;> rfl
  rw [left, right]

private theorem fixed_boundary_infinite {q d width : ℕ} (p : Palette Qbar d) (hq : 2 ≤ q) (hw : 1 ≤ width)
    (sample : (Fin 4 → Fin q) → Fin width → Fin d)
    (family : ∀ k : ℕ, ∃ (c : Code) (T : (Fin width → Fin d) → Qbar) (scalar : Qbar),
      scalar ≠ 0 ∧ c.Realizes p T ∧ ∀ a : Fin 4 → Fin q,
        T (sample a) = scalar * readMatrix ((loopMatrix Qbar q) ^ (k + 1)) a) :
    ¬p.FiniteType := by
  classical
  intro finite
  obtain ⟨choices, hfinite, cover⟩ := finite width hw
  choose c tensor scalar hscalar realizes element using family
  have chooseRep (k : ℕ) : ∃ r ∈ choices, ∃ g : Qbar, ∀ a, tensor k a = g * r a := by
    let h := realizes k
    obtain ⟨r, hr, g, hg⟩ := cover (c k) h.width h.wellFormed h.plane
    refine ⟨r, hr, g, fun a => ?_⟩
    have hw₁ : (fun i => a (i.cast h.width)) ∘ (finCongr h.width).symm = a :=
      funext fun i => congrArg a ((finCongr h.width).apply_symm_apply i)
    exact (congrArg (tensor k) hw₁).symm.trans ((h.value _).symm.trans (hg a))
  choose rep hrep γ hγ using chooseRep
  let _ : Finite choices := hfinite
  let select (k : ℕ) : choices := ⟨rep k, hrep k⟩
  apply not_injective_infinite_finite select
  intro m n heq
  by_contra hne
  have hrepEq := congrArg Subtype.val heq
  have test (u v : Fin q × Fin q) (k : ℕ) :
      scalar k * ((loopMatrix Qbar q) ^ (k + 1)) u v = γ k * rep k (sample ![u.1, u.2, v.2, v.1]) :=
    (element k ![u.1, u.2, v.2, v.1]).symm.trans (hγ k _)
  have γne (k : ℕ) : γ k ≠ 0 := by
    intro hz
    apply loopPower_nonproportional (K := Qbar) hq (m := k + 1) (n := k + 2) (by omega) 0
    ext u v
    have ht := test u v k
    rw [hz, zero_mul] at ht
    simpa using (mul_eq_zero.mp ht).resolve_left (hscalar k)
  apply loopPower_nonproportional (K := Qbar) hq (m := m + 1) (n := n + 1) (by omega)
    ((γ m / γ n) * (scalar n / scalar m))
  ext u v
  have hm := test u v m
  have hn := test u v n
  change rep m = rep n at hrepEq
  rw [hrepEq] at hm
  rw [Matrix.smul_apply, smul_eq_mul]
  field_simp [γne n, hscalar m]
  linear_combination γ n * hm - γ m * hn

private theorem stack_matrix_scalar {K : Type} [Field K] {q : ℕ} (A B : LoopMatrix K q)
    (α β : K) (a : Fin 4 → Fin q) :
    (∑ x : Fin q, ∑ y : Fin q,
      (α * readMatrix A ![a 0, a 1, x, y]) * (β * readMatrix B ![y, x, a 2, a 3])) =
      (α * β) * readMatrix (A * B) a := by
  rw [← read_matrix_mul]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

/-- The paired-wire cap has an infinite family of projectively distinct four-port chains. -/
theorem infinite_type_of_paired_loop {q : ℕ} (hq : 2 ≤ q) {p : Palette Qbar q}
    {dual : Fin q → Fin q} (inv : Function.Involutive dual)
    (j : Fin p.right.length) (hj : p.right.get j = FirstFamily.pairing Qbar dual) {c : Code}
    {s : Qbar} (hs : s ≠ 0) (h : c.Realizes p (fun a => s * (FirstFamily.payload Qbar dual).table a)) :
    ¬p.FiniteType := by
  have sample (a : Fin 4 → Fin q) :
      (FirstFamily.payload Qbar dual).table (pairedSample dual a) = readMatrix (loopMatrix Qbar q) a := by
    unfold pairedSample
    rw [FirstFamily.payload_flip_odd Qbar dual inv, Paired.equalityPayload_eq, payload_matrix]
  apply fixed_boundary_infinite p hq (by decide : 1 ≤ 4) (pairedSample dual)
  intro k
  induction k with
  | zero =>
    refine ⟨c, _, s, hs, h, fun a => ?_⟩
    simp [sample]
  | succ k ih =>
    obtain ⟨d, V, scalar, hn, hd, power⟩ := ih
    obtain ⟨T, ht, hvalue⟩ := stackPairing hd h inv j hj
    refine ⟨stackCode 1 d c j.val, T, scalar * s, mul_ne_zero hn hs, ht, fun a => ?_⟩
    rw [hvalue]
    simp only [power, sample]
    exact (stack_matrix_scalar _ _ _ _ a).trans
      (congrArg (fun M => (scalar * s) * readMatrix M a) (pow_succ (loopMatrix Qbar q) (k + 1)).symm)

/-- The actual open codes built from an ordinary equality loop have infinite type. -/
theorem infinite_type_of_equality_loop {q : ℕ} (hq : 2 ≤ q) {p : Palette Qbar q}
    (j : Fin p.right.length) (hj : p.right.get j = equality Qbar q 2) {c : Code}
    {s : Qbar} (hs : s ≠ 0) (h : c.Realizes p (fun a => s * (payload Qbar q).table a)) :
    ¬p.FiniteType := by
  apply fixed_boundary_infinite p hq (by decide : 1 ≤ 4) id
  intro k
  induction k with
  | zero =>
    refine ⟨c, _, s, hs, h, fun a => ?_⟩
    simp [payload_matrix]
  | succ k ih =>
    obtain ⟨d, V, scalar, hn, hd, power⟩ := ih
    refine ⟨stackCode 1 d c j.val, _, scalar * s, mul_ne_zero hn hs, stackEquality hd h j hj, fun a => ?_⟩
    simp only [id, payload_matrix] at power ⊢
    simp_rw [power]
    exact (stack_matrix_scalar _ _ _ _ a).trans
      (congrArg (fun M => (scalar * s) * readMatrix M a) (pow_succ (loopMatrix Qbar q) (k + 1)).symm)

/-- Nonzero-scaled bit cable caps give projectively distinct chain powers on their supported states. -/
theorem infinite_type_of_scaled_cable_loop {p : Palette Qbar 2} (j : Fin p.right.length)
    (hj : p.right.get j = junction Qbar) {c : Code} {s : Qbar} (hs : s ≠ 0)
    (h : c.Realizes p (fun a => s * (RestrictedCables.payload Qbar).table a)) : ¬p.FiniteType := by
  have sample (a : Fin 4 → Fin 2) :
      (RestrictedCables.payload Qbar).table (encode (n := 4) false a) = readMatrix (loopMatrix Qbar 2) a :=
    (RestrictedCables.physicalTensor_encode false (RestrictedCables.logicalPayload Qbar) a).trans
      (payload_matrix a)
  apply fixed_boundary_infinite p (le_refl 2) (by decide : 1 ≤ 8) (encode (n := 4) false)
  intro k
  induction k with
  | zero =>
    refine ⟨c, _, s, hs, h, fun a => ?_⟩
    exact (congrArg (s * ·) (sample a)).trans (by rw [Nat.zero_add, pow_one])
  | succ k ih =>
    obtain ⟨d, V, scalar, hn, hd, power⟩ := ih
    obtain ⟨T, ht, value⟩ := stackCable hd h j hj
    refine ⟨_, T, scalar * s, mul_ne_zero hn hs, ht, fun a => ?_⟩
    refine (value a).trans (Eq.trans ?_ ((stack_matrix_scalar _ _ _ _ a).trans
      (congrArg (fun M => (scalar * s) * readMatrix M a) (pow_succ (loopMatrix Qbar 2) (k + 1)).symm)))
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    exact congrArg₂ (· * ·) (power ![a 0, a 1, x, y]) (congrArg (s * ·) (sample ![y, x, a 2, a 3]))

/-- The unscaled cable loop is a special case of the scaled chain construction. -/
theorem infinite_type_of_cable_loop {p : Palette Qbar 2} (j : Fin p.right.length)
    (hj : p.right.get j = junction Qbar) {c : Code}
    (h : c.Realizes p (RestrictedCables.payload Qbar).table) : ¬p.FiniteType :=
  infinite_type_of_scaled_cable_loop j hj one_ne_zero (h.congr fun _ => (one_mul _).symm)

end Undec.Medial

namespace Undec

open SmallPresentationStatements (FP Word)

namespace TwoValues

theorem family_not_finiteType {n m : ℕ} (P : FP n m) (hn : ∀ i, TwoLetters.displayed P i ≠ 1)
    (hi : Function.Injective (TwoLetters.displayed P)) (w : Word n) (trivial : P.wordProblem w) :
    ¬(bipartiteSetting.family (background P) (switch w)).FiniteType := by
  obtain ⟨c, _, h⟩ := family_realizes_loop P hn hi w trivial
  rw [family_eq P w] at h ⊢
  exact Medial.infinite_type_of_cable_loop ⟨0, Nat.succ_pos _⟩ rfl h

end TwoValues

namespace ThreeValues

theorem family_not_finiteType {n m : ℕ} (P : FP n m) (hn : ∀ i, TwoLetters.displayed P i ≠ 1)
    (hi : Function.Injective (TwoLetters.displayed P)) (w : Word n) (trivial : P.wordProblem w) :
    ¬(holantSetting.family (background P) (switch w)).FiniteType := by
  obtain ⟨c, _, scalar, nz, h⟩ := family_realizes_loop P hn hi w trivial
  rw [family_eq P w] at h ⊢
  exact Medial.infinite_type_of_equality_loop (q := 3) (by decide) ⟨0, Nat.succ_pos _⟩ rfl nz h

end ThreeValues

namespace FiveValues

/-- The binary loop chains are also gadgets for the palette of all equalities. -/
theorem not_finiteType_of_marked_binary_loop {left : List (Signature Qbar 5)}
    (cap : HasMarkedLoopCap (binaryEqualityPalette left)) :
    ¬(allEqualitiesPalette left).FiniteType := by
  let p := binaryEqualityPalette left
  obtain ⟨c, _, scalar, nz, h⟩ := cap
  have infinite : ¬p.FiniteType :=
    Medial.infinite_type_of_equality_loop (q := 5) (by decide) ⟨0, Nat.succ_pos _⟩ rfl nz h
  intro finite
  apply infinite
  intro arity positive
  obtain ⟨T, hT, cover⟩ := finite arity positive
  refine ⟨T, hT, fun g width hg hp => ?_⟩
  obtain ⟨t, ht, γ, value⟩ := cover g width (Code.wellFormed_allEqualities_of_binary hg) hp
  exact ⟨t, ht, γ, fun x => (gadgetValue_binaryEquality_eq_all hg _).trans (value x)⟩

theorem family_not_finiteType {n m : ℕ} (P : FP n m) [Group.IsPerfect P.Group]
    (hn : ∀ i, TwoLetters.displayed P i ≠ 1) (hi : Function.Injective (TwoLetters.displayed P))
    (ω : Qbar) (hω : IsPrimitiveRoot ω 3) (w : Word n) (trivial : P.wordProblem w) :
    ¬((cspSetting ω).family (background P hn hi) (switch P hn hi w)).FiniteType :=
  not_finiteType_of_marked_binary_loop (family_realizes_loop_binary P hn hi ω hω w trivial)

end FiveValues

end Undec
