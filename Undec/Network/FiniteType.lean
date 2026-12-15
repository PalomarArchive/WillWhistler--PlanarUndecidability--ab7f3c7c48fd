module

public import Undec.Network.FreeAssignments

/-! The finite-type conclusion of inertness and tameness. -/

@[expose] public section

namespace Undec

open scoped BigOperators

namespace Network

private theorem product_factorization {I A : Type*} [Fintype I]
    (chosen : I → Prop) [DecidablePred chosen] (T : Set (A → Qbar))
    (terms : I → A → Qbar)
    (localFactor : ∀ i, ∃ scalar : Qbar, ∃ form : A → Qbar,
      (chosen i → form ∈ T) ∧ (¬chosen i → form = fun _ => 1) ∧
        ∀ a, terms i a = scalar * form a) :
    ∃ scalar : Qbar, ∃ factors : List (A → Qbar),
      factors.length = (Finset.univ.filter chosen).card ∧ (∀ f ∈ factors, f ∈ T) ∧
        ∀ a, (∏ i, terms i a) = scalar * (factors.map (fun f => f a)).prod := by
  classical
  choose scales forms legal inactive factor using localFactor
  let active := Finset.univ.filter chosen
  let factors := active.toList.map forms
  refine ⟨∏ i, scales i, factors, by simp [factors, active], ?_, ?_⟩
  · intro form hf
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hf
    exact legal i (Finset.mem_filter.mp (Finset.mem_toList.mp hi)).2
  · intro a
    simp only [factor, Finset.prod_mul_distrib, factors, List.map_map, Finset.prod_map_toList]
    congr 1
    have one : (∏ i ∈ Finset.univ.filter (fun i => ¬chosen i), forms i a) = 1 := by
      apply Finset.prod_eq_one
      intro i hi
      rw [inactive i (Finset.mem_filter.mp hi).2]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ chosen, one, mul_one]
    rfl

end Network

namespace Lettering

variable {q : ℕ} {Γ : Type} (L : Lettering q Γ) (p : Palette Qbar q)

/-- Left vertex factors with arbitrary pins use a finite library for fixed `m`. -/
private noncomputable def constraintForms (m : ℕ) : Set ((Fin m → Fin q) → Qbar) :=
  Set.range fun args : Σ j : Fin p.left.length, Fin (p.left.get j).arity → Fin q ⊕ Fin m =>
    fun a => L.coefficient (p.left.get args.1) (fun i => (args.2 i).elim id a)

/-- A boundary vertex records its orientation and one fixed or free letter. -/
private noncomputable def boundaryForms (n m : ℕ) :
    Set ((Fin m → Fin q) → (Fin n → Fin q) → Qbar) :=
  Set.range fun ends : Fin n → Bool × (Fin q ⊕ Fin m) => fun a x =>
    ∏ i, let letter := (ends i).2.elim id a
      if (ends i).1 then L.letter letter (x i) else L.dualLetter letter (x i)

end Lettering

namespace Code

variable (c : Code) {q m : ℕ} {Γ : Type} (L : Lettering q Γ) (p : Palette Qbar q)
  {selected : ℕ → Bool} (pinning : c.Pinning q m selected)

private theorem constraint_factor_library (h : c.WellFormed p) (r : Row c.edgeCount)
    (hr : r ∈ c.left) :
    (fun a => c.constraintFactor L p r (pinning.assign a)) ∈ L.constraintForms p m := by
  obtain ⟨label, arity⟩ := h.1 r hr
  let j : Fin p.left.length := ⟨r.label, label⟩
  let mask := fun i => pinning.port (r.ports.get i)
  have same : r.listedTensor p.left = p.left.get j := r.listedTensor_eq p.left label arity
  have transport (S T : Signature Qbar q) (heq : S = T) (ports : Fin S.arity → Fin q ⊕ Fin m) :
      (fun a : Fin m → Fin q => L.coefficient S (fun i => (ports i).elim id a)) =
        fun a => L.coefficient T (fun i => (ports (i.cast (congrArg Signature.arity heq).symm)).elim id a) := by
    subst T
    rfl
  exact ⟨⟨j, mask ∘ Fin.cast arity.symm⟩, (transport _ _ same mask).symm⟩

private theorem constraint_factorization (h : c.WellFormed p) :
    ∃ scalar : Qbar, ∃ factors : List ((Fin m → Fin q) → Qbar),
      factors.length = c.left.countP (selected ∘ Row.label) ∧
      (∀ f ∈ factors, f ∈ L.constraintForms p m) ∧
      ∀ a, (c.left.map fun r => c.constraintFactor L p r (pinning.assign a)).prod =
        scalar * (factors.map fun f => f a).prod := by
  let chosen (i : Fin c.left.length) : Prop := selected (c.left.get i).label
  have localFactor (i : Fin c.left.length) : ∃ scalar : Qbar, ∃ form : (Fin m → Fin q) → Qbar,
      (chosen i → form ∈ L.constraintForms p m) ∧ (¬chosen i → form = fun _ => 1) ∧
        ∀ a, c.constraintFactor L p (c.left.get i) (pinning.assign a) = scalar * form a := by
    classical
    let r := c.left.get i
    have hr : r ∈ c.left := List.get_mem c.left i
    by_cases use : chosen i
    · exact ⟨1, _, fun _ => c.constraint_factor_library L p pinning h r hr, fun hn => (hn use).elim,
        fun a => (one_mul _).symm⟩
    · refine ⟨c.constraintFactor L p r pinning.fixed, fun _ => 1, fun yes => (use yes).elim, fun _ => rfl, ?_⟩
      intro a
      rw [mul_one, constraintFactor, constraintFactor]
      congr 1
      funext k
      apply pinning.assign_fixed
      exact fun free => (c.mem_freeEdges_iff selected _).mp free ⟨r, hr, use, List.get_mem _ k⟩
  classical
  obtain ⟨scalar, factors, len, legal, equal⟩ := Network.product_factorization chosen
    (L.constraintForms p m) (fun i a => c.constraintFactor L p (c.left.get i) (pinning.assign a)) localFactor
  refine ⟨scalar, factors, len.trans ?_, legal, fun a => ?_⟩
  · simp only [Finset.card_filter, chosen]
    let indicator (r : Row c.edgeCount) : ℕ := if selected r.label then 1 else 0
    change (∑ i : Fin c.left.length, indicator (c.left[i.val])) = _
    rw [Fin.sum_univ_fun_getElem]
    have aux (rows : List (Row c.edgeCount)) : (rows.map indicator).sum = rows.countP (selected ∘ Row.label) := by
      induction rows with
      | nil => rfl
      | cons r rows ih => simp [indicator, List.countP_cons, ih, Nat.add_comm]
    exact aux c.left
  · exact (Fin.prod_univ_fun_getElem c.left (fun r =>
      c.constraintFactor L p r (pinning.assign a))).symm.trans (equal a)

private theorem structural_factorization (h : c.WellFormed p)
    (T : Set ((Fin m → Fin q) → Qbar))
    (library : ∀ (e : ℕ) (r : Row e), r.ValidStructural p →
      ∀ ports : Fin r.ports.length → Fin q ⊕ Fin m,
        (∃ j k, ports j = .inr k) →
        (∀ i j k, ports i = .inr k → ports j = .inr k → i = j) →
        ∃ f ∈ T, ∃ scalar : Qbar, ∀ a,
          L.partialFactor (r.structuralTensor p) ports a = scalar * f a) :
    ∃ scalar : Qbar, ∃ factors : List ((Fin m → Fin q) → Qbar),
      factors.length = (c.freeRight selected).card ∧ (∀ f ∈ factors, f ∈ T) ∧
      ∀ a, (c.right.map fun r => c.structuralFactor L p r (pinning.assign a)).prod =
        scalar * (factors.map fun f => f a).prod := by
  classical
  let chosen (i : Fin c.right.length) := i ∈ c.freeRight selected
  have allPorts : (sidePorts c.right).Nodup :=
    List.nodup_iff_count_le_one.mpr fun e => Nat.le_of_add_right_le (h.2.2 e).2.1.le
  have localFactor (i : Fin c.right.length) : ∃ scalar : Qbar, ∃ form : (Fin m → Fin q) → Qbar,
      (chosen i → form ∈ T) ∧ (¬chosen i → form = fun _ => 1) ∧
        ∀ a, c.structuralFactor L p (c.right.get i) (pinning.assign a) = scalar * form a := by
    let r := c.right.get i
    have hr : r ∈ c.right := List.get_mem c.right i
    by_cases use : chosen i
    · let mask := fun j => pinning.port (r.ports.get j)
      have occurs : ∃ j k, mask j = .inr k := by
        obtain ⟨e, he, free⟩ := (c.mem_freeRight_iff selected i).mp use
        obtain ⟨j, rfl⟩ := List.mem_iff_get.mp he
        exact ⟨j, _, pinning.port_free ⟨_, free⟩⟩
      have distinct : ∀ j k v, mask j = .inr v → mask k = .inr v → j = k := by
        intro j k v hj hk
        have rowPorts := (List.nodup_flatMap.mp allPorts).1 r hr
        exact (List.nodup_iff_injective_get.mp rowPorts) (pinning.port_inr_injective hj hk)
      obtain ⟨form, hf, scalar, equal⟩ := library _ r (h.2.1 r hr) mask occurs distinct
      exact ⟨scalar, form, fun _ => hf, fun hn => (hn use).elim, equal⟩
    · refine ⟨c.structuralFactor L p r pinning.fixed, fun _ => 1, fun yes => (use yes).elim, fun _ => rfl, ?_⟩
      intro a
      rw [mul_one, structuralFactor, structuralFactor]
      congr 1
      funext j
      congr 1
      apply pinning.assign_fixed
      exact fun free => use ((c.mem_freeRight_iff selected i).mpr ⟨_, List.get_mem _ j, free⟩)
  obtain ⟨scalar, factors, len, legal, equal⟩ := Network.product_factorization chosen T
    (fun i a => c.structuralFactor L p (c.right.get i) (pinning.assign a)) localFactor
  refine ⟨scalar, factors, len.trans ?_, legal, fun a => ?_⟩
  · simp [chosen]
  · exact (Fin.prod_univ_fun_getElem c.right (fun r =>
      c.structuralFactor L p r (pinning.assign a))).symm.trans (equal a)

private theorem boundary_factor_library :
    (fun a x => c.boundaryFactor L x (pinning.assign a)) ∈ L.boundaryForms c.legs.length m :=
  ⟨fun i => ((c.legs.get i).2, pinning.port (c.legs.get i).1), rfl⟩

end Code

namespace Palette

variable {q : ℕ} {Γ : Type} {p : Palette Qbar q} {selected : ℕ → Bool}

/-- If the selected constraints are inert, all other left vertices are tiles,
and the structural side is tame, then the palette has finite type. -/
theorem finiteType_of_inert (L : Lettering q Γ) (inert : p.Inert selected)
    (tiles : L.TiledOutside p selected) (tame : L.Tame p) : p.FiniteType := by
  classical
  obtain ⟨C, _, count⟩ := inert.bounded
  intro n _
  obtain ⟨K, short⟩ := exists_nat_gt (C * n)
  let M := K * Code.constraintPortBound p + n
  choose T finiteT library using tame
  let factors (m : ℕ) := L.constraintForms p m ∪ T m
  let tensors (m : ℕ) : Set ((Fin n → Fin q) → Qbar) :=
    {tensor | ∃ fs : List ((Fin m → Fin q) → Qbar),
      (fs.length ≤ K + M ∧ ∀ f ∈ fs, f ∈ factors m) ∧
      ∃ boundary ∈ L.boundaryForms n m,
        tensor = fun x => ∑ a, (fs.map fun f => f a).prod * boundary a x}
  have finite (m : ℕ) : (tensors m).Finite := Network.finite_contractions
    ((Set.finite_range _).union (finiteT m)) (Set.finite_range _) (K + M)
  let family : Set ((Fin n → Fin q) → Qbar) := {0} ∪ ⋃ m : Fin (M + 1), tensors m
  refine ⟨family, (Set.finite_singleton 0).union (Set.finite_iUnion fun m => finite m), ?_⟩
  intro c arity valid plane
  by_cases nonzero : ∃ x, gadgetValue p c x ≠ 0
  · obtain ⟨x, hx⟩ := nonzero
    have numLeft : c.left.countP (selected ∘ Row.label) ≤ K := by
      have tooSmall := (count c valid plane x hx).trans_lt (arity.symm ▸ short)
      exact (Nat.cast_lt.mp tooSmall).le
    let m := (c.freeEdges selected).card
    have numEdges : m ≤ M := by
      exact (c.freeEdges_card_le p valid selected).trans
        (Nat.add_le_add (Nat.mul_le_mul_right _ numLeft) arity.le)
    have numRight : (c.freeRight selected).card ≤ M :=
      (c.freeRight_card_le p valid selected).trans numEdges
    obtain ⟨a0, support⟩ := c.exists_supported_of_gadgetValue_ne_zero L p valid x hx
    let pinning : c.Pinning q m selected := ⟨Fintype.equivFinOfCardEq (Fintype.card_coe _), a0⟩
    obtain ⟨ls, lf, llen, lelems, leq⟩ := c.constraint_factorization L p pinning valid
    obtain ⟨rs, rf, rlen, relems, req⟩ := c.structural_factorization L p pinning valid (T m) (library m)
    let fs := lf ++ rf
    have fshort : fs.length ≤ K + M := by
      simpa only [fs, List.length_append, llen, rlen] using Nat.add_le_add numLeft numRight
    have flegal (f : (Fin m → Fin q) → Qbar) (hf : f ∈ fs) : f ∈ factors m := by
      rcases List.mem_append.mp hf with hl | hr
      · exact Or.inl (lelems f hl)
      · exact Or.inr (relems f hr)
    subst n
    let boundary := fun a x => c.boundaryFactor L x (pinning.assign a)
    let tensor := fun x => ∑ a, (fs.map fun f => f a).prod * boundary a x
    refine ⟨tensor, Or.inr (Set.mem_iUnion.mpr ⟨⟨m, Nat.lt_succ_of_le numEdges⟩,
      fs, ⟨fshort, flegal⟩, boundary, c.boundary_factor_library L pinning, rfl⟩), ls * rs, ?_⟩
    intro x
    change gadgetValue p c x = (ls * rs) * ∑ a, (fs.map fun f => f a).prod * boundary a x
    rw [c.gadget_expansion_on_free L p valid tiles pinning support, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    simp only [Code.configurationWeight, leq, req, boundary, fs, List.map_append, List.prod_append]
    ring
  · refine ⟨0, Or.inl rfl, 0, fun x => ?_⟩
    rw [zero_mul]
    by_contra hn
    exact nonzero ⟨_, hn⟩

end Palette

end Undec
