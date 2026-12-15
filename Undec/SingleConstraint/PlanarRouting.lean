module

public import Undec.SingleConstraint.PartitionGadgets
public import Undec.Core.Holant.Diagram.OrderedGadgetIdentity

/-! Permutations of colour assignments through planar equality wiring. -/

@[expose] public section

namespace Undec.SingleConstraint

open Undec.Core.Holant.Diagram
open Undec.Core.Holant.Diagram.OrderedGadget
open scoped Classical BigOperators

abbrev Wiring (q width : ℕ) := OrderedGadget Qbar q (width + width)

/-- Planar equality drawings, with composition rules for their matrices. -/
inductive EqualityWiring (q : ℕ) : {w : ℕ} → Wiring q w → Prop
  | identity (w : ℕ) : EqualityWiring q (w := w) (OrderedGadget.identity Qbar q w)
  | of_plane {w : ℕ} (gadget : Wiring q w) (plane : gadget.IsComponentwiseOuterPlane)
      (tables : ∀ v, gadget.signature v = (equality Qbar q (gadget.shape.arity v)).table) :
      EqualityWiring q (w := w) gadget
  | block (term : ℤ × FourPartition) (member : term ∈ crossingExpansion) :
      EqualityWiring q (w := 2) (partitionGadget Qbar q term member)
  | horizontal {m n : ℕ} {first : Wiring q m} {second : Wiring q n} :
      EqualityWiring q (w := m) first → EqualityWiring q (w := n) second →
      EqualityWiring q (w := m + n) (first.horizontalJuxtapose second)
  | vertical {w : ℕ} {first second : Wiring q w} :
      EqualityWiring q (w := w) first → EqualityWiring q (w := w) second →
      EqualityWiring q (w := w) (first.verticalCompose second)

theorem EqualityWiring.planar {q w : ℕ} {gadget : Wiring q w}
    (wiring : EqualityWiring q (w := w) gadget) : gadget.IsComponentwiseOuterPlane := by
  induction wiring with
  | identity w => exact identity_isComponentwiseOuterPlane Qbar q w
  | of_plane _ plane _ => exact plane
  | block term member => exact partitionGadget_planar Qbar q term member
  | horizontal _ _ first second => exact horizontalJuxtapose_isComponentwiseOuterPlane _ _ first second
  | vertical _ _ first second => exact verticalCompose_isComponentwiseOuterPlane _ _ first second

abbrev RoutingMatrix (q w : ℕ) := Matrix (Fin w → Fin q) (Fin w → Fin q) Qbar

/-- The matrices denoted by the planar equality wiring diagrams. -/
def wiringMatrices (q w : ℕ) : Set (RoutingMatrix q w) :=
  {M | ∃ gadget : Wiring q w, EqualityWiring q (w := w) gadget ∧ gadget.operatorMatrix = M}

/-- The linear combinations of planar equality wiring matrices. -/
noncomputable def wiringSpan (q w : ℕ) : Submodule Qbar (RoutingMatrix q w) :=
  Submodule.span Qbar (wiringMatrices q w)

/-- Vertically gluing fixed equality drawings gives closure under matrix multiplication. -/
theorem wiringSpan_mul {q w : ℕ} {a b : RoutingMatrix q w}
    (ha : a ∈ wiringSpan q w) (hb : b ∈ wiringSpan q w) : a * b ∈ wiringSpan q w := by
  have joined := Submodule.apply_mem_map₂ (LinearMap.mul Qbar (RoutingMatrix q w)) ha hb
  simp only [wiringSpan, Submodule.map₂_span_span] at joined
  refine Submodule.span_mono ?_ joined
  rintro _ ⟨_, ⟨first, hf, rfl⟩, _, ⟨second, hs, rfl⟩, rfl⟩
  exact ⟨second.verticalCompose first, .vertical hs hf, operatorMatrix_verticalCompose second first⟩

noncomputable def horizontalMatrix {q m n : ℕ} :
    RoutingMatrix q m →ₗ[Qbar] RoutingMatrix q n →ₗ[Qbar] RoutingMatrix q (m + n) :=
  LinearMap.mk₂ Qbar
    (fun a b => Matrix.of fun row col => a (row ∘ Fin.castAdd n) (col ∘ Fin.castAdd n) *
      b (row ∘ Fin.natAdd m) (col ∘ Fin.natAdd m))
    (by intro a b c; ext row col; simp [add_mul])
    (by intro t a b; ext row col; simp [mul_assoc])
    (by intro a b c; ext row col; simp [mul_add])
    (by intro t a b; ext row col; simp [mul_left_comm])

/-- The horizontal juxtaposition of planar operators is again planar. -/
theorem wiringSpan_horizontal {q m n : ℕ} {a : RoutingMatrix q m} {b : RoutingMatrix q n}
    (ha : a ∈ wiringSpan q m) (hb : b ∈ wiringSpan q n) : horizontalMatrix a b ∈ wiringSpan q (m + n) := by
  have joined := Submodule.apply_mem_map₂ horizontalMatrix ha hb
  simp only [wiringSpan, Submodule.map₂_span_span] at joined
  refine Submodule.span_mono ?_ joined
  rintro _ ⟨_, ⟨first, hf, rfl⟩, _, ⟨second, hs, rfl⟩, rfl⟩
  exact ⟨first.horizontalJuxtapose second, .horizontal hf hs,
    Matrix.ext fun row col => operatorMatrix_horizontalJuxtapose first second row col⟩

/-- The matrix that permutes the slots of a colour assignment. -/
noncomputable def route (q : ℕ) {w : ℕ} (p : Equiv.Perm (Fin w)) : RoutingMatrix q w :=
  fun row column => if row ∘ p = column then 1 else 0

@[simp] theorem route_one (q w : ℕ) : route q (1 : Equiv.Perm (Fin w)) = 1 := by
  ext row column
  simp [route, Matrix.one_apply]

theorem route_mul (q : ℕ) {w : ℕ} (p r : Equiv.Perm (Fin w)) :
    route q (p * r) = route q p * route q r := by
  ext row column
  rw [Matrix.mul_apply]
  simp only [route, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rfl

private theorem route_one_mem (q w : ℕ) : route q (1 : Equiv.Perm (Fin w)) ∈ wiringSpan q w := by
  rw [route_one]
  exact Submodule.subset_span ⟨OrderedGadget.identity Qbar q w, .identity w, operatorMatrix_identity q w⟩

/-- Straight strands realize the identity operator at every width. -/
theorem wiringSpan_one (q w : ℕ) : (1 : RoutingMatrix q w) ∈ wiringSpan q w :=
  route_one q w ▸ route_one_mem q w

private theorem twoRoute_eq_crossing (q : ℕ) (row column : Fin 2 → Fin q) :
    route q (Equiv.swap 0 1 : Equiv.Perm (Fin 2)) row column =
      partitionIndicator Qbar oppositePairs (operatorAssignment 2 row column) := by
  let ports := operatorAssignment 2 row column
  have paired : (∀ i j, oppositePairs i = oppositePairs j → ports i = ports j) ↔
      (ports 0 = ports 2 ∧ ports 1 = ports 3) := by
    constructor
    · exact fun h => ⟨h 0 2 rfl, h 1 3 rfl⟩
    · rintro ⟨first, second⟩ i j
      fin_cases i <;> fin_cases j <;> simp [oppositePairs, first, second, eq_comm]
  have routed : row ∘ Equiv.swap (0 : Fin 2) 1 = column ↔ (ports 0 = ports 2 ∧ ports 1 = ports 3) := by
    change row ∘ Equiv.swap (0 : Fin 2) 1 = column ↔ column 0 = row 1 ∧ column 1 = row 0
    constructor
    · intro same
      exact ⟨(congrFun same 0).symm, (congrFun same 1).symm⟩
    · rintro ⟨first, second⟩
      funext i
      fin_cases i
      · exact first.symm
      · exact second.symm
  unfold route partitionIndicator
  simp only [routed, paired, ports]

private theorem twoRoute_mem {q : ℕ} (hq : q ≤ 3) :
    route q (Equiv.swap 0 1 : Equiv.Perm (Fin 2)) ∈ wiringSpan q 2 := by
  let gadget (i : Fin crossingExpansion.length) : Wiring q 2 :=
    partitionGadget Qbar q (crossingExpansion.get i) (List.get_mem _ i)
  have expansion : route q (Equiv.swap 0 1 : Equiv.Perm (Fin 2)) =
      ∑ i : Fin crossingExpansion.length,
        ((crossingExpansion.get i).1 : Qbar) • (gadget i).operatorMatrix := by
    ext row column
    rw [twoRoute_eq_crossing, Matrix.sum_apply, crossingIdentity _ hq]
    simp only [Matrix.smul_apply, smul_eq_mul, operatorMatrix_apply, gadget, partitionGadget_value]
    exact (Fin.sum_univ_fun_getElem crossingExpansion
      (fun term => (term.1 : Qbar) * partitionIndicator Qbar term.2 (operatorAssignment 2 row column))).symm
  rw [expansion]
  apply Submodule.sum_mem
  intro i _
  exact Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨gadget i, .block (crossingExpansion.get i) (List.get_mem _ i), rfl⟩)

def blockPerm {m n : ℕ} (p : Equiv.Perm (Fin m)) (r : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (m + n)) := finSumFinEquiv.permCongr (Equiv.Perm.sumCongr p r)

theorem blockPerm_left {m n : ℕ} (p : Equiv.Perm (Fin m)) (r : Equiv.Perm (Fin n)) (i : Fin m) :
    blockPerm p r (Fin.castAdd n i) = Fin.castAdd n (p i) := by
  change finSumFinEquiv (Equiv.Perm.sumCongr p r (finSumFinEquiv.symm (finSumFinEquiv (.inl i)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem blockPerm_right {m n : ℕ} (p : Equiv.Perm (Fin m)) (r : Equiv.Perm (Fin n)) (i : Fin n) :
    blockPerm p r (Fin.natAdd m i) = Fin.natAdd m (r i) := by
  change finSumFinEquiv (Equiv.Perm.sumCongr p r (finSumFinEquiv.symm (finSumFinEquiv (.inr i)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

private theorem route_blockPerm {q m n : ℕ} (p : Equiv.Perm (Fin m)) (r : Equiv.Perm (Fin n)) :
    route q (blockPerm p r) = horizontalMatrix (route q p) (route q r) := by
  ext row column
  have condition : (row ∘ blockPerm p r = column) ↔
      ((row ∘ Fin.castAdd n) ∘ p = column ∘ Fin.castAdd n) ∧
      ((row ∘ Fin.natAdd m) ∘ r = column ∘ Fin.natAdd m) := by
    constructor
    · intro h
      constructor
      · funext i
        simpa [Function.comp_apply, blockPerm_left] using congrFun h (Fin.castAdd n i)
      · funext i
        simpa [Function.comp_apply, blockPerm_right] using congrFun h (Fin.natAdd m i)
    · rintro ⟨left, right⟩
      funext i
      refine Fin.addCases (m := m) (n := n) ?_ ?_ i
      · intro v
        simpa [Function.comp_apply, blockPerm_left] using congrFun left v
      · intro v
        simpa [Function.comp_apply, blockPerm_right] using congrFun right v
  change (if row ∘ blockPerm p r = column then (1 : Qbar) else 0) =
    (if (row ∘ Fin.castAdd n) ∘ p = column ∘ Fin.castAdd n then 1 else 0) *
    (if (row ∘ Fin.natAdd m) ∘ r = column ∘ Fin.natAdd m then 1 else 0)
  simp only [condition]
  split_ifs <;> simp_all

private theorem operator_cast_mem {q m n : ℕ} (operator : ∀ w, Equiv.Perm (Fin w) → RoutingMatrix q w)
    (h : m = n) (p : Equiv.Perm (Fin m))
    (hp : operator m p ∈ wiringSpan q m) : operator n ((finCongr h).permCongr p) ∈ wiringSpan q n := by
  subst n
  exact hp

private theorem operator_pad_swap {q n : ℕ} (operator : ∀ w, Equiv.Perm (Fin w) → RoutingMatrix q w)
    (one : ∀ w, operator w 1 = 1)
    (block : ∀ m n p r, operator (m + n) (blockPerm p r) = horizontalMatrix (operator m p) (operator n r))
    (basicSwap : operator 2 (Equiv.swap 0 1) ∈ wiringSpan q 2) (i : Fin n) :
    operator (n + 1) (Equiv.swap i.castSucc i.succ) ∈ wiringSpan q (n + 1) := by
  let front := i.val
  let back := n - (i.val + 1)
  have width : front + 2 + back = n + 1 := by
    dsimp [front, back]
    have hi := i.isLt
    omega
  let middle : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  let placed := blockPerm (blockPerm (1 : Equiv.Perm (Fin front)) middle) (1 : Equiv.Perm (Fin back))
  have oneMem (w : ℕ) : operator w 1 ∈ wiringSpan q w := by
    rw [one, ← route_one q w]
    exact route_one_mem q w
  have hplaced : operator (front + 2 + back) placed ∈ wiringSpan q (front + 2 + back) := by
    unfold placed
    rw [block, block]
    exact wiringSpan_horizontal (wiringSpan_horizontal (oneMem front) basicSwap) (oneMem back)
  have leftSwap : blockPerm (1 : Equiv.Perm (Fin front)) middle =
      Equiv.swap (Fin.natAdd front (0 : Fin 2)) (Fin.natAdd front 1) := by
    unfold middle blockPerm
    change (finSumFinEquiv : Fin front ⊕ Fin 2 ≃ Fin (front + 2)).symm.trans
      ((Equiv.Perm.sumCongr (Equiv.refl (Fin front)) (Equiv.swap 0 1)).trans finSumFinEquiv) = _
    rw [Equiv.Perm.sumCongr_refl_swap, ← Equiv.trans_assoc, Equiv.symm_trans_swap_trans]
    rfl
  have bothSwap : placed = Equiv.swap (Fin.castAdd back (Fin.natAdd front (0 : Fin 2)))
      (Fin.castAdd back (Fin.natAdd front (1 : Fin 2))) := by
    unfold placed
    rw [leftSwap]
    unfold blockPerm
    change (finSumFinEquiv : Fin (front + 2) ⊕ Fin back ≃ Fin (front + 2 + back)).symm.trans
      ((Equiv.Perm.sumCongr (Equiv.swap _ _) (Equiv.refl (Fin back))).trans finSumFinEquiv) = _
    rw [Equiv.Perm.sumCongr_swap_refl, ← Equiv.trans_assoc, Equiv.symm_trans_swap_trans]
    rfl
  have casted : (finCongr width).permCongr placed = Equiv.swap i.castSucc i.succ := by
    rw [bothSwap]
    change ((finCongr width).symm.trans (Equiv.swap _ _)).trans (finCongr width) = _
    rw [Equiv.symm_trans_swap_trans]
    congr 1
  rw [← casted]
  exact operator_cast_mem operator width placed hplaced

/-- A representation of the routing permutations which respects horizontal
composition lies in the planar wiring span if its two-wire swap does. -/
theorem operator_mem_wiringSpan {q w : ℕ} (operator : ∀ n, Equiv.Perm (Fin n) → RoutingMatrix q n)
    (one : ∀ n, operator n 1 = 1)
    (mul : ∀ n p r, operator n (p * r) = operator n p * operator n r)
    (block : ∀ m n p r, operator (m + n) (blockPerm p r) = horizontalMatrix (operator m p) (operator n r))
    (basicSwap : operator 2 (Equiv.swap 0 1) ∈ wiringSpan q 2) (p : Equiv.Perm (Fin w)) :
    operator w p ∈ wiringSpan q w := by
  have oneMem (w : ℕ) : operator w 1 ∈ wiringSpan q w := by
    rw [one, ← route_one q w]
    exact route_one_mem q w
  cases w with
  | zero =>
      have only : p = 1 := Equiv.ext fun i => Fin.elim0 i
      exact only.symm ▸ oneMem 0
  | succ n =>
      let admissible : Submonoid (Equiv.Perm (Fin (n + 1))) := {
        carrier := {p | operator (n + 1) p ∈ wiringSpan q (n + 1)}
        one_mem' := oneMem _
        mul_mem' := fun {p r} hp hr => by
          change operator (n + 1) (p * r) ∈ wiringSpan q (n + 1)
          rw [mul]
          exact wiringSpan_mul hp hr }
      have generated : Submonoid.closure (Set.range fun i : Fin n => Equiv.swap i.castSucc i.succ) ≤ admissible := by
        apply Submonoid.closure_le.mpr
        rintro _ ⟨i, hi⟩
        rw [← hi]
        exact operator_pad_swap operator one block basicSwap i
      rw [Equiv.Perm.mclosure_swap_castSucc_succ] at generated
      exact generated (Submonoid.mem_top p)

/-- Every routing permutation on at most three colours is in the linear span of actual
planar equality wirings. -/
theorem route_mem_wiringSpan {q w : ℕ} (hq : q ≤ 3) (p : Equiv.Perm (Fin w)) :
    route q p ∈ wiringSpan q w :=
  operator_mem_wiringSpan (fun _ => route q) (route_one q) (fun _ => route_mul q)
    (fun _ _ => route_blockPerm) (twoRoute_mem hq) p

end Undec.SingleConstraint
