module

public import Undec.Network.ChargeTests
public import Undec.Recognition.PolynomialSearch
public import Undec.Recognition.Radix

/-! Polynomial equations for the unknown basis in the finite charge tests. -/

@[expose] public section

namespace Undec.Recognition.ChargeEquations

open PolynomialCertificates
open scoped BigOperators

/-- A tensor is given by its arity and a dense, zero-padded coefficient list. -/
abbrev Table (R : Type) := ℕ × List R

/-- Constraint tables carry a flag for designation. The final flag enables
all implicit equalities in addition to the listed structural tables. -/
abbrev Tables (R : Type) := List (Bool × Table R) × List (Table R) × Bool

/-- Tuples of domain elements in lexicographic order. -/
def tuples (q : ℕ) : ℕ → List (List (Fin q))
  | 0 => [[]]
  | k + 1 => (List.finRange q).flatMap fun x => (tuples q k).map (x :: ·)

theorem mem_tuples {q k : ℕ} {w : List (Fin q)} : w ∈ tuples q k ↔ w.length = k := by
  induction k generalizing w with
  | zero => simp [tuples]
  | succ k ih =>
    cases w with
    | nil => simp [tuples]
    | cons x w => simp [tuples, ih]

private theorem tuples_nodup (q k : ℕ) : (tuples q k).Nodup := by
  induction k with
  | zero => simp [tuples]
  | succ k ih =>
    rw [tuples, List.nodup_flatMap]
    refine ⟨fun x _ => ih.map fun _ _ h => (List.cons.inj h).2,
      (List.nodup_finRange q).imp fun {x y} h w hx hy => ?_⟩
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨b, _, eq⟩ := List.mem_map.mp hy
    exact h (List.cons.inj eq).1.symm

private theorem sum_tuples {q k : ℕ} {B : Type} [AddCommMonoid B] (f : List (Fin q) → B) :
    ((tuples q k).map f).sum = ∑ x : Fin k → Fin q, f (List.ofFn x) := by
  classical
  have all : (tuples q k).toFinset = Finset.univ.image (List.ofFn : (Fin k → Fin q) → _) := by
    ext w
    simp only [List.mem_toFinset, mem_tuples, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro h
      subst k
      exact ⟨w.get, List.ofFn_get w⟩
    · rintro ⟨a, rfl⟩
      exact List.length_ofFn
  rw [← List.sum_toFinset _ (tuples_nodup q k), all, Finset.sum_image]
  exact fun _ _ _ _ eq => List.ofFn_injective eq

/-- The index of a tuple in the dense table, with the first port least significant. -/
def tableIndex {q : ℕ} (a : List (Fin q)) : ℕ := radixIndex q (a.map Fin.val)

def Table.signature {R : Type} [Zero R] {q : ℕ} (t : Table R) : Signature R q :=
  ⟨t.1, fun x => t.2.getD (tableIndex (List.ofFn x)) 0⟩

def Tables.palette {R : Type} [Zero R] {q : ℕ} (input : Tables R) : Palette R q :=
  ⟨input.1.map (Table.signature ∘ Prod.snd), input.2.1.map Table.signature, input.2.2⟩

def Tables.selected {R : Type} [Zero R] (input : Tables R) (i : ℕ) : Bool :=
  (input.1.getD i (false, 0, [])).1

/-- Write the entries in the standard radix order. -/
def Table.ofSignature {R : Type} {q : ℕ} (t : Signature R q) : Table R :=
  ⟨t.arity, List.ofFn fun i : Fin (q ^ t.arity) => t.table (finFunctionFinEquiv.symm i)⟩

@[simp] theorem Table.signature_ofSignature {R : Type} [Zero R] {q : ℕ} (t : Signature R q) :
    (Table.ofSignature t).signature = t := by
  apply congrArg (Signature.mk t.arity)
  funext x
  change (List.ofFn fun i : Fin (q ^ t.arity) => t.table (finFunctionFinEquiv.symm i)).getD
    (tableIndex (List.ofFn x)) 0 = t.table x
  have index : tableIndex (List.ofFn x) = (finFunctionFinEquiv x).val := by
    simpa only [tableIndex, List.map_ofFn, Function.comp_def] using radixIndex_ofFn x
  rw [index]
  have h : (finFunctionFinEquiv x).val < (List.ofFn fun i : Fin (q ^ t.arity) =>
      t.table (finFunctionFinEquiv.symm i)).length := by rw [List.length_ofFn]; exact (finFunctionFinEquiv x).isLt
  rw [List.getD_eq_getElem _ _ h, List.getElem_ofFn]
  exact congrArg t.table (finFunctionFinEquiv.symm_apply_apply x)

/-- Encode a palette and the choice of its designated constraints. -/
def Tables.ofPalette {R : Type} {q : ℕ} (p : Palette R q) (selected : ℕ → Bool) : Tables R :=
  ⟨List.ofFn fun i : Fin p.left.length => (selected i.val, Table.ofSignature (p.left.get i)),
    p.right.map Table.ofSignature, p.equalities⟩

@[simp] theorem Tables.palette_ofPalette {R : Type} [Zero R] {q : ℕ} (p : Palette R q) (selected : ℕ → Bool) :
    (ofPalette p selected).palette = p := by
  cases p
  simp [Tables.palette, Tables.ofPalette, List.map_ofFn, Function.comp_def, List.map_map]

theorem Tables.selected_ofPalette {R : Type} [Zero R] {q : ℕ} (p : Palette R q) (selected : ℕ → Bool)
    (i : Fin p.left.length) : (ofPalette p selected).selected i.val = selected i.val := by
  change ((List.ofFn fun j : Fin p.left.length => (selected j.val, Table.ofSignature (p.left.get j))).getD i.val
    (false, 0, [])).1 = selected i.val
  have h : i.val < (List.ofFn fun j : Fin p.left.length => (selected j.val, Table.ofSignature (p.left.get j))).length := by
    rw [List.length_ofFn]
    exact i.isLt
  rw [List.getD_eq_getElem _ _ h, List.getElem_ofFn]

/-- A variable for one coordinate of a letter or its dual. -/
def slot {q : ℕ} (dual : Bool) (i x : Fin q) : ℕ := Encodable.encode (dual, i, x)

def letters {q : ℕ} (v : ℕ → Qbar) (dual : Bool) (i x : Fin q) : Qbar := v (slot dual i x)

/-- The relation that the letter and dual matrices multiply to the identity. -/
def basisEquation (R : Type) [Ring R] {q : ℕ} (i j : Fin q) : Equation R :=
  ((if i = j then -1 else 0), []) :: (List.finRange q).map fun x => (1, [slot false i x, slot true j x])

theorem value_basisEquation {R : Type} [Ring R] (coeff : R →+* Qbar) {q : ℕ}
    (v : ℕ → Qbar) (i j : Fin q) :
    value coeff v (basisEquation R i j) = 0 ↔
      (∑ x, letters v false i x * letters v true j x) = if i = j then 1 else 0 := by
  simp only [basisEquation, value, List.map_cons, List.map_nil, List.sum_cons, List.prod_nil, mul_one, List.map_map,
    Function.comp_def, map_one, one_mul, List.prod_cons, ← List.sum_toFinset _ (List.nodup_finRange q),
    List.toFinset_finRange, letters]
  split_ifs with eq
  · rw [map_neg, map_one, neg_add_eq_zero]
    exact eq_comm
  · rw [map_zero, zero_add]

private theorem zipWith_ofFn {A B C : Type} {k : ℕ} (f : A → B → C) (a : Fin k → A) (b : Fin k → B) :
    List.zipWith f (List.ofFn a) (List.ofFn b) = List.ofFn (fun i => f (a i) (b i)) := by
  apply List.ext_getElem
  · simp
  · intro i _ _
    simp only [List.getElem_zipWith, List.getElem_ofFn]

/-- The coefficient of a given letter tuple, as a polynomial in the matrix entries. -/
def tableEquation {R : Type} [Ring R] {q : ℕ} (dual : Bool) (t : Table R) (a : List (Fin q)) : Equation R :=
  (tuples q t.1).map fun x => (t.2.getD (tableIndex x) 0, List.zipWith (slot dual) a x)

theorem value_tableEquation {R : Type} [Ring R] (coeff : R →+* Qbar) {q : ℕ}
    (v : ℕ → Qbar) (dual : Bool) (t : Table R) (a : Fin t.1 → Fin q) :
    value coeff v (tableEquation dual t (List.ofFn a)) =
      ((t.signature : Signature R q).map coeff).onLetters (fun j => letters v dual (a j)) := by
  simp only [tableEquation, value, List.map_map, Function.comp_def]
  rw [sum_tuples]
  apply Finset.sum_congr rfl
  intro x _
  simp only [zipWith_ofFn, List.map_ofFn, List.prod_ofFn, letters, Signature.map, Table.signature, Function.comp_def]
  rfl

/-- Only the constant input tuples contribute to a positive-arity equality. -/
def equalityEquation (R : Type) [Ring R] {q : ℕ} (a : List (Fin q)) : Equation R :=
  (List.finRange q).map fun x => (1, a.map fun i => slot false i x)

theorem value_equalityEquation {R : Type} [Ring R] (coeff : R →+* Qbar) {q k : ℕ} (positive : 0 < k)
    (v : ℕ → Qbar) (a : Fin k → Fin q) : value coeff v (equalityEquation R (List.ofFn a)) =
      (equality Qbar q k).onLetters (fun j => letters v false (a j)) := calc
  _ = ∑ x : Fin q, ∏ i, letters v false (a i) x := by
    simp only [equalityEquation, value, List.map_map, Function.comp_def, map_one, one_mul,
      ← List.sum_toFinset _ (List.nodup_finRange q), List.toFinset_finRange, List.map_ofFn, List.prod_ofFn, letters]
  _ = _ := (Lettering.equality_onLetters positive (fun j => letters v false (a j))).symm

/-- A tuple can have a nonzero coefficient only if its total charge is admissible. -/
def admissible {q : ℕ} (charges : List ℤ) (selected : Bool) (w : List (Fin q)) : Prop :=
  if selected then 0 < (w.map fun x => charges.getD x.val 0).sum else
    (w.map fun x => charges.getD x.val 0).sum = 0

instance {q : ℕ} (charges : List ℤ) (selected : Bool) (w : List (Fin q)) : Decidable (admissible charges selected w) :=
  inferInstanceAs (Decidable (if selected then 0 < (w.map fun x => charges.getD x.val 0).sum else
    (w.map fun x => charges.getD x.val 0).sum = 0))

def tableEquations {R : Type} [Ring R] (q : ℕ) (charges : List ℤ) (dual selected : Bool) (t : Table R) : System R :=
  (tuples q t.1).filterMap fun a => if admissible charges selected a then none else some (tableEquation dual t a)

def equalityEquations (R : Type) [Ring R] (q k : ℕ) (charges : List ℤ) : System R :=
  (tuples q k).filterMap fun a => if admissible charges false a then none else some (equalityEquation R a)

/-- Search for a basis and its dual, imposing zeroes at all disallowed configurations. -/
def compile {R : Type} [Ring R] (q : ℕ) (input : Tables R) (charges : List ℤ) : System R :=
  ((List.finRange q).flatMap fun i => (List.finRange q).map (basisEquation R i)) ++
    (input.1.flatMap fun t => tableEquations q charges true t.1 t.2) ++
    (input.2.1.flatMap fun t => tableEquations q charges false false t) ++
    (if input.2.2 then [1, 2, 3].flatMap fun k => equalityEquations R q k charges else [])

private theorem all_filter_eq {X : Type} (ls : List X) (p : X → Prop) [DecidablePred p] {Y : Type}
    (f : X → Y) (h : Y → Prop) :
    (∀ y ∈ ls.filterMap (fun x => if p x then none else some (f x)), h y) ↔
      ∀ x ∈ ls, ¬p x → h (f x) := by
  constructor
  · intro all x mem disallowed
    exact all _ (List.mem_filterMap.mpr ⟨x, mem, ite_eq_right disallowed⟩)
  · intro all y mem
    obtain ⟨x, hx, heq⟩ := List.mem_filterMap.mp mem
    by_cases allowed : p x
    · simp [allowed] at heq
    · rw [ite_eq_right allowed, Option.some.injEq] at heq
      exact heq ▸ all x hx allowed

private theorem all_tuples_iff {q k : ℕ} (p : List (Fin q) → Prop) :
    (∀ a ∈ tuples q k, p a) ↔ ∀ a : Fin k → Fin q, p (List.ofFn a) := by
  constructor
  · exact fun h a => h _ (mem_tuples.mpr List.length_ofFn)
  · intro h a mem
    have width := mem_tuples.mp mem
    subst k
    simpa only [List.ofFn_get] using h a.get

namespace Tests

variable {R : Type} [Ring R] (coeff : R →+* Qbar) {q : ℕ} (charge : List ℤ) (v : ℕ → Qbar)

theorem table (dual selected : Bool) (t : Table R) :
    (∀ eq ∈ tableEquations q charge dual selected t, value coeff v eq = 0) ↔
      ∀ a : Fin t.1 → Fin q,
        ((t.signature : Signature R q).map coeff).onLetters (fun j => letters v dual (a j)) ≠ 0 →
        admissible charge selected (List.ofFn a) := by
  classical
  rw [tableEquations, all_filter_eq, all_tuples_iff]
  simp only [value_tableEquation]
  exact forall_congr' fun _ => not_imp_comm

theorem equality (k : ℕ) (positive : 0 < k) :
    (∀ eq ∈ equalityEquations R q k charge, value coeff v eq = 0) ↔
      ∀ a : Fin k → Fin q, (Undec.equality Qbar q k).onLetters (fun j => letters v false (a j)) ≠ 0 →
        admissible charge false (List.ofFn a) := by
  classical
  rw [equalityEquations, all_filter_eq, all_tuples_iff]
  simp only [value_equalityEquation coeff positive]
  exact forall_congr' fun _ => not_imp_comm

end Tests

private theorem independent_of_pairing {q : ℕ} (u w : Fin q → Fin q → Qbar)
    (pairing : ∀ i j, (∑ x, u i x * w j x) = if i = j then 1 else 0) : LinearIndependent Qbar u := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro m zero j
  have eq (x : Fin q) : (∑ i, m i * u i x) = 0 := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using congrFun zero x
  calc
    m j = ∑ i, m i * (∑ x, u i x * w j x) := by simp [pairing, mul_ite]
    _ = ∑ x, (∑ i, m i * u i x) * w j x := by
      simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    _ = 0 := by simp [eq]

private theorem check_compile {R : Type} [Ring R] (coeff : R →+* Qbar) {q : ℕ}
    (input : Tables R) (charge : List ℤ) (v : ℕ → Qbar) :
    (∀ eq ∈ compile q input charge, value coeff v eq = 0) ↔
      (∀ i j : Fin q, (∑ x, letters v false i x * letters v true j x) = if i = j then 1 else 0) ∧
      (∀ t ∈ input.1, ∀ a : Fin t.2.1 → Fin q,
        ((t.2.signature : Signature R q).map coeff).onLetters (fun j => letters v true (a j)) ≠ 0 →
        admissible charge t.1 (List.ofFn a)) ∧
      (∀ t ∈ input.2.1, ∀ a : Fin t.1 → Fin q,
        ((t.signature : Signature R q).map coeff).onLetters (fun j => letters v false (a j)) ≠ 0 →
        admissible charge false (List.ofFn a)) ∧
      (input.2.2 = true → ∀ k ∈ ([1, 2, 3] : List ℕ), ∀ a : Fin k → Fin q,
        (equality Qbar q k).onLetters (fun j => letters v false (a j)) ≠ 0 → admissible charge false (List.ofFn a)) := by
  have eqs : (∀ eq ∈ (if input.2.2 then [1, 2, 3].flatMap fun k => equalityEquations R q k charge else []),
        value coeff v eq = 0) ↔
      (input.2.2 = true → ∀ k ∈ ([1, 2, 3] : List ℕ), ∀ a : Fin k → Fin q,
        (equality Qbar q k).onLetters (fun j => letters v false (a j)) ≠ 0 → admissible charge false (List.ofFn a)) := by
    by_cases mode : input.2.2 = true
    · simp only [mode, ite_true, true_implies, List.forall_mem_flatMap]
      exact forall₂_congr fun k mem => Tests.equality coeff charge v k (by simp at mem; omega)
    · simp [mode]
  simp only [compile, List.forall_mem_append, List.forall_mem_flatMap, List.forall_mem_map, List.mem_finRange,
    true_implies, value_basisEquation, Tests.table, eqs, and_assoc]

private theorem list_of_letters {q : ℕ} (u w : Fin q → Fin q → Qbar) :
    ∃ v : List Qbar, (letters (v.getD · 0) false = u) ∧ (letters (v.getD · 0) true = w) := by
  classical
  let I := Bool × Fin q × Fin q
  let count := ((Finset.univ : Finset I).sup Encodable.encode) + 1
  let evaluate (x : I) : Qbar := if x.1 then w x.2.1 x.2.2 else u x.2.1 x.2.2
  let counter (i : ℕ) : Qbar := ((Encodable.decode (α := I) i).map evaluate).getD 0
  let v := (List.range count).map counter
  have remembers (dual : Bool) (i x : Fin q) : letters (v.getD · 0) dual i x = evaluate (dual, i, x) := by
    have inside : Encodable.encode (dual, i, x) < count :=
      Nat.lt_succ_of_le (Finset.le_sup (f := Encodable.encode) (Finset.mem_univ (dual, i, x)))
    have get : slot dual i x < v.length := by simpa only [v, List.length_map, List.length_range, slot] using inside
    rw [letters, List.getD_eq_getElem _ _ get]
    simp only [v, List.getElem_map, List.getElem_range,
      counter, slot, Encodable.encodek, Option.map_some, Option.getD_some]
  exact ⟨v, funext fun i => funext fun x => remembers false i x,
    funext fun i => funext fun x => remembers true i x⟩

/-- The compiled equations have a common algebraic zero precisely when the
integer charges pass the finite tests in some lettering. -/
theorem solvable_compile_iff {R : Type} [Ring R] (coeff : R →+* Qbar) (q : ℕ)
    (input : Tables R) (charge : List ℤ) : Solvable coeff (compile q input charge) ↔
    ∃ L : Lettering q (Multiplicative ℝ),
      (input.palette.map coeff : Palette Qbar q).ChargeTests input.selected L (fun i => charge.getD i.val 0) := by
  let p : Palette Qbar q := input.palette.map coeff
  have lenL : p.left.length = input.1.length := by simp [p, Tables.palette, Palette.map]
  have lenR : p.right.length = input.2.1.length := by simp [p, Tables.palette, Palette.map]
  have left_at (i : Fin input.1.length) : p.left.get (i.cast lenL.symm) =
      ((input.1.get i).2.signature : Signature R q).map coeff := by
    simp [p, Tables.palette, Palette.map, List.get_eq_getElem, Function.comp_def]
    rfl
  have right_at (i : Fin input.2.1.length) : p.right.get (i.cast lenR.symm) =
      ((input.2.1.get i).signature : Signature R q).map coeff := by
    simp [p, Tables.palette, Palette.map, List.get_eq_getElem]
    rfl
  have label (i : Fin input.1.length) : input.selected i.val = (input.1.get i).1 := by
    rw [Tables.selected, List.getD_eq_get _ _ i]
  have indices (k : Fin 3) : k.val + 1 ∈ ([1, 2, 3] : List ℕ) := by fin_cases k <;> decide
  constructor
  · rintro ⟨v, solved⟩
    obtain ⟨pairing, checkLeft, checkRight, checkEqual⟩ := (check_compile coeff input charge (v.getD · 0)).mp solved
    let L : Lettering q (Multiplicative ℝ) := ⟨letters (v.getD · 0) false,
      independent_of_pairing _ _ pairing, fun _ => 1⟩
    have dual : L.dualLetter = letters (v.getD · 0) true := by
      funext i
      apply L.dualLetter_eq
      intro j
      simpa only [mul_comm] using pairing j i
    refine ⟨L, ?_, ?_, ?_⟩
    · intro i
      let j := i.cast lenL
      have same := left_at j
      have cast_back : j.cast lenL.symm = i := Fin.cast_cast ..
      rw [cast_back] at same
      rw [same, show input.selected i.val = (input.1.get j).1 from label j]
      intro a nonzero
      rw [Lettering.coefficient, dual] at nonzero
      exact checkLeft _ (List.get_mem _ j) a nonzero
    · intro i
      let j := i.cast lenR
      have same := right_at j
      have cast_back : j.cast lenR.symm = i := Fin.cast_cast ..
      rw [cast_back] at same
      rw [same]
      intro a nonzero
      exact checkRight _ (List.get_mem _ j) a nonzero
    · intro mode k a nonzero
      exact checkEqual mode _ (indices k) a nonzero
  · rintro ⟨L, tests⟩
    obtain ⟨v, main, dual⟩ := list_of_letters L.letter L.dualLetter
    refine ⟨v, (check_compile coeff input charge _).mpr ⟨?_, ?_, ?_, ?_⟩⟩
    · simp only [main, dual, L.sum_letter_mul_dualLetter, implies_true]
    · intro t mem
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp mem
      have check := tests.constraint (i.cast lenL.symm)
      rw [left_at, Fin.val_cast, label] at check
      intro a nonzero
      exact check a (by simpa only [← dual, Lettering.coefficient] using nonzero)
    · intro t mem
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp mem
      have check := tests.structural (i.cast lenR.symm)
      rw [right_at] at check
      intro a nonzero
      exact check a (by simpa only [main] using nonzero)
    · intro mode k mem
      have small : k = 1 ∨ k = 2 ∨ k = 3 := by simpa using mem
      let i : Fin 3 := ⟨k - 1, by omega⟩
      have number : i.val + 1 = k := by dsimp [i]; omega
      have check := tests.equality mode i
      rw [number] at check
      exact fun a nonzero => check a (by simpa only [main] using nonzero)

/-- Searching over integer charges and solutions of the basis equations is
equivalent to searching for a system of real charges. -/
theorem hasCharges_iff_exists_solvable {R : Type} [Ring R] (coeff : R →+* Qbar) (q : ℕ) (input : Tables R) :
    (input.palette.map coeff : Palette Qbar q).HasCharges input.selected ↔
      ∃ charge : List ℤ, Solvable coeff (compile q input charge) := by
  rw [Palette.hasCharges_iff_integer]
  constructor
  · rintro ⟨L, z, hz⟩
    refine ⟨List.ofFn z, (solvable_compile_iff coeff q input _).mpr ⟨L, ?_⟩⟩
    have exactCharge : (fun i : Fin q => (List.ofFn z).getD i.val 0) = z := by
      funext i
      have inside : i.val < (List.ofFn z).length := by rw [List.length_ofFn]; exact i.isLt
      rw [List.getD_eq_getElem _ _ inside, List.getElem_ofFn]
    rw [exactCharge]
    exact hz
  · rintro ⟨charge, solved⟩
    obtain ⟨L, tests⟩ := (solvable_compile_iff coeff q input charge).mp solved
    exact ⟨L, _, tests⟩

end Undec.Recognition.ChargeEquations
