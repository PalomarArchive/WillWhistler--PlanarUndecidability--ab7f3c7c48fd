module

public import Undec.Network.FirstFamilyCaps
public import Undec.Network.FirstFamilyEasy
public import Undec.Network.LiteralPairHardness
public import Undec.Recognition.FromFamily
public import Undec.Medial.PairedQuery
public import Undec.Medial.LoopChains

/-! The paired wire supports both the costed medial reduction and the
projective chain family for a nonzero capped switch in Theorem 5.4. -/

@[expose] public section

namespace Undec.Medial.Paired

open Core.Holant

/-- Append the literal paired payload, relabel the compiled medial query,
and substitute the actual cap over the original presentation. -/
theorem hard_of_cap {q : ℕ} (P : Presentation q) (finite : P.palette.equalities = false)
    (dual : Fin q → Fin q) (inv : Function.Involutive dual) (domain : 2 ≤ q)
    (j : Fin P.palette.right.length) (hj : P.palette.right.get j = FirstFamily.pairing P.K dual)
    (cap : Bridge.FixedPaletteSubstitution P.toHolant [(FirstFamily.payload P.K dual).toHolant] []) :
    TruthTableHard P :=
  P.truthTableHard_of_literalPair finite (FirstFamily.payload P.K dual) (FirstFamily.pairing P.K dual)
    j hj (isSharpPHard P.toHolant dual inv domain) cap

end Undec.Medial.Paired

namespace Undec.FirstFamily

open SmallPresentationStatements (FP Word)
open BooleanTensors

variable {n m : ℕ} (P : FP n m)

private theorem domainAtLeastTwo : 2 ≤ alphabetSize n := by
  unfold alphabetSize
  omega

private theorem wireEntry_map {K E : Type} [Semiring K] [Semiring E] (f : K →+* E)
    {q : ℕ} (d : Fin q → Fin q) (x y : Fin q) : f (wireEntry K d x y) = wireEntry E d x y := by
  by_cases h : y = d x <;> simp [wireEntry, h]

theorem workingPresentation_truthTableHard (w : Word n) (trivial : P.wordProblem w) :
    TruthTableHard (workingPresentation P w) := by
  let Q := workingPresentation P w
  let S := payload Q.K (dual (n := n))
  obtain ⟨c, valid, plane, _, _, width, side, scalar, nz, value⟩ := palette_realizes_payload P w trivial
  have denotation : Q.denotation = palette P Qbar w := workingPresentation_denotation P w
  have validDenotation : c.WellFormed Q.denotation := by
    rw [denotation]
    exact valid
  have legal : c.WellFormed Q.palette :=
    (Code.wellFormed_map_iff Q.intoQbar Q.palette c).mp validDenotation
  have entries (a : Fin 4 → Fin (alphabetSize n)) : Q.intoQbar (S.table a) = (payload Qbar dual).table a := by
    simp only [S, payload_table, map_add, map_mul, wireEntry_map]
  have nonzero : ∃ x, S.table x ≠ 0 := by
    let x : Fin (alphabetSize n) := 0
    refine ⟨![x, dual x, x, dual x], ?_⟩
    rw [payload_entry_two Q.K dual (dual_involutive n) x]
    let : CharZero Q.K := Algebra.charZero_of_charZero ℚ Q.K
    norm_num
  obtain ⟨factor, nf, capValue⟩ := c.gadgetScalar_descends Q.intoQbar Q.palette width S.table
    nonzero scalar nz (fun a => by
      rw [entries]
      change gadgetValue Q.denotation c a = _
      rw [denotation]
      exact value a)
  let cert := c.leftSingletonSubstitution Q S rfl legal plane width side factor nf capValue
  let j : Fin Q.palette.right.length := ⟨0, Nat.zero_lt_one⟩
  exact Medial.Paired.hard_of_cap Q rfl dual (dual_involutive n) domainAtLeastTwo j rfl cert

theorem hard (w : Word n) (trivial : P.wordProblem w) :
    let S := (setting n).family (background P) (switch w)
    ¬ S.Vanishes 0 ∧ S.SharpPHard ∧ ¬ S.FiniteType := by
  dsimp only
  rw [family_eq]
  let S := palette P Qbar w
  obtain ⟨c, wf, plane, contains, _, width, side, scalar, nz, value⟩ := palette_realizes_payload P w trivial
  have realized : c.Realizes S (fun a => scalar * (payload Qbar dual).table a) := by
    refine ⟨width, wf, plane, fun dart mem => ?_, value⟩
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp mem
    exact side i
  let j : Fin S.right.length := ⟨0, Nat.zero_lt_one⟩
  have data := realized.closePairedLoop (dual_involutive n) scalar j rfl
  have infinite := Medial.infinite_type_of_paired_loop domainAtLeastTwo (dual_involutive n) j rfl nz realized
  let Q := workingPresentation P w
  have sharp : S.SharpPHard := by
    change (palette P Qbar w).SharpPHard
    rw [← workingPresentation_denotation P w]
    exact Q.sharpPHard_of_truthTableHard (workingPresentation_truthTableHard P w trivial)
  refine ⟨?_, sharp, infinite⟩
  intro vanishes
  have zero := vanishes ((c.closeBoundaryTail 2 j.val).closeBoundaryTail 0 j.val) data.1 contains
  have qpos : 0 < alphabetSize n := by unfold alphabetSize; omega
  have qnonzero : (alphabetSize n : Qbar) ≠ 0 := Nat.cast_ne_zero.mpr qpos.ne'
  have qnext : (alphabetSize n : Qbar) + 1 ≠ 0 := by
    rw [← Nat.cast_one, ← Nat.cast_add]
    exact Nat.cast_ne_zero.mpr (by positivity)
  exact (mul_ne_zero nz (mul_ne_zero qnonzero qnext)) (data.2.symm.trans zero)

private theorem payload_entries (a : Fin 4 → Fin (alphabetSize n)) :
    (payload Qbar dual).table a ∈ ({0, 1, 2} : Set Qbar) := by
  rw [payload_table]
  unfold wireEntry
  split_ifs <;> norm_num

theorem family_entries (w : Word n) :
    let S := (setting n).family (background P) (switch w)
    ∀ F ∈ S.left ++ S.right, ∀ x, F.table x ∈ ({0, 1, 2} : Set Qbar) := by
  dsimp only
  rw [family_eq]
  intro F mem x
  rcases List.mem_append.mp mem with left | right
  · rcases List.mem_cons.mp left with switchMem | tileMem
    · subst F
      change Fin ((testString w).length + 4) → Fin (alphabetSize n) at x
      change (if List.ofFn (x ∘ Fin.castAdd 4) = testString w then
        (payload Qbar dual).table (x ∘ Fin.natAdd (testString w).length) else 0) ∈ _
      split_ifs
      · exact payload_entries _
      · norm_num
    · obtain ⟨row, _, rfl⟩ := List.mem_map.mp tileMem
      simp only [tensor]
      split_ifs <;> norm_num
  · have eq := List.mem_singleton.mp right
    subst F
    simp only [pairing, wireEntry]
    split_ifs <;> norm_num

theorem familyCode_computable : Computable (fun w : Word n => Setting.familyCode (background P) (switch w)) :=
  (Computable.list_cons.comp switch_computable (Computable.const (background P).1)).pair
    (Computable.const (background P).2)

/-- The explicit first family, including its public code, exact switch
arity, integer entries, and both branches of Theorem 5.4. -/
theorem family_results :
    Computable (fun w : Word n => Setting.familyCode (background P) (switch w)) ∧
    (∀ w : Word n, (switch w).1.val = 9 * w.length + 16) ∧
    ∀ w : Word n,
      let S := (setting n).family (background P) (switch w)
      (∀ F ∈ S.left ++ S.right, ∀ x, F.table x ∈ ({0, 1, 2} : Set Qbar)) ∧
      (¬P.wordProblem w → S.Vanishes 0 ∧ S.PolynomialTime ∧ S.FiniteType) ∧
      (P.wordProblem w → ¬S.Vanishes 0 ∧ S.SharpPHard ∧ ¬ S.FiniteType) :=
  ⟨familyCode_computable P, switch_arity, fun w => ⟨family_entries P w, easy P w, hard P w⟩⟩

end Undec.FirstFamily
