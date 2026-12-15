module

public import Undec.Network.SelectorRotation

/-! Fill a consecutive suffix of structural boundary ports with one listed vertex. -/

@[expose] public section

namespace Undec.Code

open Undec.Core.Holant.Source
open Undec.Network (VertexRows mapCode_eq_of_tables)

variable (c : Code)

/-- Keeping the initial boundary ports, read the selected suffix in the new vertex's cyclic order. -/
abbrev closingRow (keep label : ℕ) : Row c.edgeCount :=
  ⟨label, ((c.legs.drop keep).reverse).map Prod.fst⟩

/-- Fill a consecutive suffix of structural boundary ports with a structural vertex. -/
abbrev closeBoundaryTail (keep label : ℕ) : Code where
  edgeCount := c.edgeCount
  left := c.left
  right := c.closingRow keep label :: c.right
  legs := c.legs.take keep

@[simp] theorem closeBoundaryTail_left (keep label : ℕ) : (c.closeBoundaryTail keep label).left = c.left := rfl

@[simp] theorem closeBoundaryTail_legs (keep label : ℕ) : (c.closeBoundaryTail keep label).legs = c.legs.take keep := rfl

@[simp] theorem closeBoundaryTail_contains (keep label i : ℕ) :
    (c.closeBoundaryTail keep label).Contains i ↔ c.Contains i := Iff.rfl

private theorem map_tag_fst {n : ℕ} (row : List (Fin n × Bool)) (h : ∀ d ∈ row, d.2 = true) :
    (row.map Prod.fst).map (tagDart true) = row := by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id row]
  apply List.map_congr_left
  intro d hd
  exact Prod.ext rfl (h d hd).symm

private theorem suffix_edge_count (keep : ℕ) (e : Fin c.edgeCount)
    (hs : ∀ d ∈ c.legs, d.2 = true) :
    (c.closingRow keep 0).ports.count e = (c.legs.drop keep).count (e, true) := by
  let tail := (c.legs.drop keep).reverse
  have hm := map_tag_fst tail (fun d hd => hs d (List.mem_of_mem_drop (List.mem_reverse.mp hd)))
  have hc := List.count_map_of_injective (tail.map Prod.fst) (tagDart true)
    (fun _ _ he => congrArg Prod.fst he) e
  rw [hm, List.count_reverse] at hc
  exact hc.symm

/-- Only the listed structural label and one valid port incidence are needed for this closure. -/
theorem closeBoundaryTail_wellFormed {K : Type} {q : ℕ} {p : Palette K q} (h : c.WellFormed p)
    (hs : ∀ d ∈ c.legs, d.2 = true) (keep label : ℕ) (hv : (c.closingRow keep label).ValidStructural p) :
    (c.closeBoundaryTail keep label).WellFormed p := by
  refine ⟨h.1, ?_, ?_⟩
  · intro row hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hv
    · exact h.2.1 row hr
  · intro e
    change Fin c.edgeCount at e
    have hnot (rows : List (Dart c)) (hb : ∀ d ∈ rows, d.2 = true) : rows.count (e, false) = 0 :=
      List.count_eq_zero_of_not_mem (fun h => Bool.false_ne_true (hb (e, false) h))
    have hn := hnot (c.legs.take keep) (fun d hd => hs d (List.mem_of_mem_take hd))
    have ho := hnot c.legs hs
    have hleft := (h.2.2 e).1
    have hright := (h.2.2 e).2.1
    have hsplit : c.legs.count (e, true) = (c.legs.take keep).count (e, true) +
        (c.legs.drop keep).count (e, true) := by
      rw [← List.count_append, List.take_append_drop]
    have htail := c.suffix_edge_count keep e hs
    change (sidePorts c.left).count e + (c.legs.take keep).count (e, false) = 1 ∧
      ((c.closingRow keep label).ports ++ sidePorts c.right).count e + (c.legs.take keep).count (e, true) = 1 ∧ _
    rw [List.count_append]
    change (sidePorts c.left).count e + (c.legs.take keep).count (e, false) = 1 ∧
      ((c.closingRow keep 0).ports.count e + (sidePorts c.right).count e) + (c.legs.take keep).count (e, true) = 1 ∧
      (c.legs.take keep).count (e, false) + (c.legs.take keep).count (e, true) ≤ 1
    rw [htail]
    exact ⟨by omega, by omega, by omega⟩

private theorem closingRows_perm (keep label : ℕ) (hs : ∀ d ∈ c.legs, d.2 = true) :
    ((c.closeBoundaryTail keep label).legs.reverse :: (c.closeBoundaryTail keep label).vertexDartRows).Perm
      ((c.legs.drop keep).reverse :: (c.legs.take keep).reverse :: c.vertexDartRows) := by
  let tail := (c.legs.drop keep).reverse
  have hr := map_tag_fst tail (fun d hd => hs d (List.mem_of_mem_drop (List.mem_reverse.mp hd)))
  let l := c.left.map fun row => row.ports.map (tagDart false)
  let r := c.right.map fun row => row.ports.map (tagDart true)
  change ((c.legs.take keep).reverse :: l ++ ((tail.map Prod.fst).map (tagDart true)) :: r).Perm
    (tail :: (c.legs.take keep).reverse :: l ++ r)
  rw [hr]
  exact ((List.perm_middle (a := tail) (l₁ := l) (l₂ := r)).cons _).trans (List.Perm.swap _ _ _)

private theorem splitRotation_transport {K : Type} {q : ℕ} {p : Palette K q}
    (h : c.WellFormed p) (keep label : ℕ) (hs : ∀ d ∈ c.legs, d.2 = true) (hp : c.IsPlane)
    (ht : (c.closeBoundaryTail keep label).WellFormed p) : (c.closeBoundaryTail keep label).IsPlane := by
  let t := c.closeBoundaryTail keep label
  let r := c.canonicalRotation h
  let s := t.canonicalRotation ht
  let A := (c.legs.drop keep).reverse
  let B := (c.legs.take keep).reverse
  have hab : A ++ B = c.legs.reverse := by
    rw [← List.reverse_append, List.take_append_drop]
  have hrows : VertexRows s (A :: B :: c.vertexDartRows) :=
    (t.closedDartRows_vertexRows ht).perm (c.closingRows_perm keep label hs)
  have hold : VertexRows r ((A ++ B) :: c.vertexDartRows) := hab.symm ▸ c.closedDartRows_vertexRows h
  have hplane := (c.isPlane_iff_toMapCode h).mp hp
  apply (t.isPlane_iff_toMapCode ht).mpr
  have single : s = r → (t.toMapCode ht).IsPlanar := by
    intro he
    have hm : t.toMapCode ht = c.toMapCode h := by
      change Undec.Core.Holant.Bridge.toMapCode t.toHolant s = Undec.Core.Holant.Bridge.toMapCode c.toHolant r
      rw [he]
      rfl
    exact hm.symm ▸ hplane
  cases aeq : A with
  | nil =>
    have ht' : VertexRows s (B :: c.vertexDartRows) := VertexRows.drop_empty_head (aeq ▸ hrows)
    exact single (Equiv.ext fun d => congrFun (ht'.rotation_eq (by simpa only [aeq, List.nil_append] using hold)) d)
  | cons a as =>
    cases beq : B with
    | nil =>
      have ht₀ : VertexRows s (A :: [] :: c.vertexDartRows) := beq ▸ hrows
      have ht' := (ht₀.perm (List.Perm.swap _ _ _)).drop_empty_head
      have hc' : VertexRows r (A :: c.vertexDartRows) := by simpa only [beq, List.append_nil] using hold
      exact single (Equiv.ext fun d => congrFun (ht'.rotation_eq hc') d)
    | cons b bs =>
      let outer := (a :: as) ++ (b :: bs)
      have hs' : VertexRows s ((a :: as) :: (b :: bs) :: c.vertexDartRows) := by
        simpa only [aeq, beq] using hrows
      have hr' : VertexRows r (outer :: c.vertexDartRows) := by
        simpa only [outer, aeq, beq] using hold
      have he := hs'.join_heads.rotation_eq hr'
      have hsplit (x : Dart c) : s x = Equiv.swap a b (r x) := by
        have hx := congrFun he x
        exact (Equiv.swap_apply_self a b (s x)).symm.trans (congrArg (Equiv.swap a b) hx)
      have hn : outer.Nodup := (List.nodup_flatten.mp hr'.nodup).1 _ List.mem_cons_self
      have hlen : 2 ≤ outer.length := by simp [outer]; omega
      have ha : a ∈ outer := List.mem_append_left _ List.mem_cons_self
      have hb : b ∈ outer := List.mem_append_right _ List.mem_cons_self
      have hcycle : outer.formPerm.SameCycle a b :=
        (List.isCycle_formPerm hn hlen).sameCycle
          ((List.formPerm_apply_mem_ne_self_iff outer hn a ha).mpr hlen)
          ((List.formPerm_apply_mem_ne_self_iff outer hn b hb).mpr hlen)
      have hwalk (n : ℕ) : (outer.formPerm ^ n) a ∈ outer ∧ (r ^ n) a = (outer.formPerm ^ n) a := by
        induction n with
        | zero => simpa using ha
        | succ n ih =>
          rw [pow_succ' r, pow_succ' outer.formPerm, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih.2]
          exact ⟨List.formPerm_apply_mem_of_mem ih.1, (hr'.follows outer List.mem_cons_self _ ih.1).symm⟩
      have hsame : r.SameCycle a b := by
        obtain ⟨n, hn⟩ := hcycle.exists_nat_pow_eq
        exact ⟨(n : ℤ), by rw [zpow_natCast, (hwalk n).2, hn]⟩
      let map := c.toMapCode h
      let first := c.dartNumber (r.symm a)
      let second := c.dartNumber (r.symm b)
      have hfirst : map.rotation first = c.dartNumber a :=
        (c.toMapCode_rotation h _).trans (congrArg c.dartNumber (r.apply_symm_apply a))
      have hsecond : map.rotation second = c.dartNumber b :=
        (c.toMapCode_rotation h _).trans (congrArg c.dartNumber (r.apply_symm_apply b))
      have hnumber : (map.rotationPermutation hplane.1).SameCycle (map.rotation first) (map.rotation second) := by
        rw [hfirst, hsecond]
        exact (Permutation.sameCycle_congr (first := r) (second := map.rotationPermutation hplane.1)
          c.dartNumber (fun d => (c.toMapCode_rotation h d).symm) a b).mp hsame
      have hcut := map.joinVertexCorners_isPlanar_of_sameVertex hplane first second hnumber
      have hmap : t.toMapCode ht = map.joinVertexCorners first second := by
        have hturn (dart : Dart c) : (t.toMapCode ht).rotation (c.dartNumber dart) =
            (map.joinVertexCorners first second).rotation (c.dartNumber dart) := by
          have hbefore : (t.toMapCode ht).rotation (c.dartNumber dart) = c.dartNumber (s dart) :=
            t.toMapCode_rotation ht dart
          have hafter : (map.joinVertexCorners first second).rotation (c.dartNumber dart) =
              Equiv.swap (c.dartNumber a) (c.dartNumber b) (c.dartNumber (r dart)) := by
            change Equiv.swap (map.rotation first) (map.rotation second) (map.rotation (c.dartNumber dart)) = _
            rw [hfirst, hsecond]
            exact congrArg (Equiv.swap (c.dartNumber a) (c.dartNumber b)) (c.toMapCode_rotation h dart)
          exact hbefore.trans ((congrArg c.dartNumber (hsplit dart)).trans
            ((c.dartNumber.injective.swap_apply a b (r dart)).symm.trans hafter.symm))
        apply mapCode_eq_of_tables _ rfl
        funext d
        obtain ⟨dart, rfl⟩ := c.dartNumber.surjective d
        exact hturn dart
      exact hmap.symm ▸ hcut

/-- Filling the selected boundary sector preserves the plane embedding. -/
theorem closeBoundaryTail_isPlane {K : Type} {q : ℕ} {p : Palette K q} (h : c.WellFormed p)
    (hp : c.IsPlane) (hs : ∀ d ∈ c.legs, d.2 = true) (keep label : ℕ)
    (ht : (c.closeBoundaryTail keep label).WellFormed p) : (c.closeBoundaryTail keep label).IsPlane :=
  c.splitRotation_transport h keep label hs hp ht

/-! Boundary values for a consecutive selecting suffix. -/

open scoped BigOperators

private theorem boundaryPartition_length (keep : ℕ) : c.legs.length =
    (c.legs.take keep).length + (c.legs.drop keep).length := by
  rw [← List.length_append, List.take_append_drop]

/-- The values on the selecting suffix, in the original boundary order. -/
def readClosingTail {q : ℕ} (keep : ℕ) (state : Fin c.edgeCount → Fin q) :
    Fin (c.legs.drop keep).length → Fin q := fun i => state ((c.legs.drop keep).get i).1

/-- Assemble the retained and selecting boundary assignments. -/
def appendBoundaryValues {q : ℕ} (keep : ℕ) (x : Fin (c.legs.take keep).length → Fin q)
    (y : Fin (c.legs.drop keep).length → Fin q) : Fin c.legs.length → Fin q :=
  Fin.append x y ∘ Fin.cast (by exact c.boundaryPartition_length keep)

private theorem boundaryPins_append {q : ℕ} (keep label : ℕ) (a : Fin c.edgeCount → Fin q)
    (x : Fin (c.legs.take keep).length → Fin q) (y : Fin (c.legs.drop keep).length → Fin q) :
    (∀ i, a (c.legs.get i).1 = c.appendBoundaryValues keep x y i) ↔
      (∀ i : Fin (c.closeBoundaryTail keep label).legs.length,
          a ((c.closeBoundaryTail keep label).legs.get i).1 = x i) ∧ c.readClosingTail keep a = y := by
  let t := c.closeBoundaryTail keep label
  let read (legs : List (Dart c)) (i : Fin legs.length) := a (legs.get i).1
  have hread (legs : List (Dart c)) : List.ofFn (read legs) = legs.map (fun dart => a dart.1) :=
    List.ofFn_getElem_eq_map legs (fun dart => a dart.1)
  have hactual : List.ofFn (read c.legs) =
      List.ofFn (read (c.legs.take keep)) ++ List.ofFn (read (c.legs.drop keep)) := by
    rw [hread, hread, hread, ← List.map_append, List.take_append_drop]
  have hs : List.ofFn (c.appendBoundaryValues keep x y) = List.ofFn (Fin.append x y) := by
    apply List.ext_getElem (by simp only [List.length_ofFn]; exact c.boundaryPartition_length keep)
    intro i hi hj
    simp only [List.getElem_ofFn, appendBoundaryValues, Function.comp_apply, Fin.cast_mk]
  rw [List.ofFn_fin_append] at hs
  change (∀ i, read c.legs i = c.appendBoundaryValues keep x y i) ↔
    (∀ i, read (c.legs.take keep) i = x i) ∧ read (c.legs.drop keep) = y
  constructor
  · intro hh
    have he := hactual.symm.trans ((congrArg List.ofFn (funext hh)).trans hs)
    obtain ⟨hx, hy⟩ := List.append_inj he (by simp)
    exact ⟨congrFun (List.ofFn_injective hx), List.ofFn_injective hy⟩
  · rintro ⟨hx, hy⟩
    have he := congrArg₂ (· ++ ·) (congrArg List.ofFn (funext hx)) (congrArg List.ofFn hy)
    exact congrFun (List.ofFn_injective (hactual.trans (he.trans hs.symm)))

/-- The selecting suffix contracts against the tensor at the new structural vertex. -/
theorem closeBoundaryTail_value {K : Type} [CommSemiring K] {q : ℕ} (p : Palette K q)
    (keep label : ℕ) (F : (Fin (c.legs.drop keep).length → Fin q) → K)
    (hF : ∀ a : Fin c.edgeCount → Fin q,
      structuralValue p a (c.closingRow keep label) = F (c.readClosingTail keep a))
    (x : Fin (c.legs.take keep).length → Fin q) :
    gadgetValue p (c.closeBoundaryTail keep label) x =
      ∑ y : Fin (c.legs.drop keep).length → Fin q, gadgetValue p c (c.appendBoundaryValues keep x y) * F y := by
  classical
  let t := c.closeBoundaryTail keep label
  let matchesFront (a : Fin c.edgeCount → Fin q) : Prop := ∀ i : Fin t.legs.length, a (t.legs.get i).1 = x i
  have hweight (a : Fin c.edgeCount → Fin q) : t.weight p a = c.weight p a * F (c.readClosingTail keep a) := by
    simp only [t, Code.weight, closeBoundaryTail, List.map_cons, List.prod_cons, hF]
    ac_rfl
  calc
    _ = ∑ a : Fin c.edgeCount → Fin q, if matchesFront a then c.weight p a * F (c.readClosingTail keep a) else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      have he := hweight a
      exact ite_congr rfl (fun _ => he) (fun _ => rfl)
    _ = ∑ a : Fin c.edgeCount → Fin q, ∑ y : Fin (c.legs.drop keep).length → Fin q,
        (if matchesFront a ∧ c.readClosingTail keep a = y then c.weight p a else 0) * F y := by
      apply Finset.sum_congr rfl
      intro a _
      symm
      rw [Finset.sum_eq_single (c.readClosingTail keep a)]
      · by_cases ha : matchesFront a <;> simp [ha]
      · intro y _ hy
        simp [hy.symm]
      · simp
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      rw [gadgetValue, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      have he := c.boundaryPins_append keep label a x y
      simp only [matchesFront, he]
      rfl

private theorem closeBoundaryTail_spoke {n m : ℕ} (j : ℕ) (h : (c.legs.drop n).length = m)
    (i : Fin m) :
    (c.closingRow n j).ports.get (i.cast (by simp only [List.length_map, List.length_reverse, h])) =
      ((c.legs.drop n).get (i.rev.cast h.symm)).1 := by
  let tail := c.legs.drop n
  have ht : tail.length = m := h
  have hleft : i.val < (tail.reverse.map Prod.fst).length := by
    simpa only [List.length_map, List.length_reverse, ht] using i.isLt
  have hright : i.val < tail.reverse.length := by
    simpa only [List.length_reverse, ht] using i.isLt
  change (tail.reverse.map Prod.fst)[i.val]'hleft = _
  rw [List.getElem_map, List.getElem_reverse hright]
  apply congrArg (fun t : Fin tail.length => (tail.get t).1)
  apply Fin.ext
  simp only [Fin.val_cast, Fin.val_rev, ht]
  omega

private theorem appendBoundaryValues_cast {n m q : ℕ} (width : c.legs.length = n + m)
    (hl : (c.legs.take n).length = n) (hr : (c.legs.drop n).length = m)
    (a : Fin (c.legs.take n).length → Fin q) (b : Fin (c.legs.drop n).length → Fin q) :
    c.appendBoundaryValues n a b ∘ (finCongr width).symm =
      Fin.append (a ∘ (finCongr hl).symm) (b ∘ (finCongr hr).symm) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun k => ?_) i
  · have he : ((Fin.castAdd m j).cast width.symm).cast (c.boundaryPartition_length n) =
        Fin.castAdd (c.legs.drop n).length (j.cast hl.symm) := Fin.ext rfl
    change Fin.append a b (((Fin.castAdd m j).cast width.symm).cast (c.boundaryPartition_length n)) = _
    exact (congrArg (Fin.append a b) he).trans ((Fin.append_left a b _).trans
      (Fin.append_left (a ∘ (finCongr hl).symm) (b ∘ (finCongr hr).symm) j).symm)
  · have he : ((Fin.natAdd n k).cast width.symm).cast (c.boundaryPartition_length n) =
        Fin.natAdd (c.legs.take n).length (k.cast hr.symm) := Fin.ext (by simp [hl])
    change Fin.append a b (((Fin.natAdd n k).cast width.symm).cast (c.boundaryPartition_length n)) = _
    exact (congrArg (Fin.append a b) he).trans ((Fin.append_right a b _).trans
      (Fin.append_right (a ∘ (finCongr hl).symm) (b ∘ (finCongr hr).symm) k).symm)

/-- A closure retains the initial boundary in order and contracts the final ports against the reversed row. -/
theorem closeBoundaryTail_realizes {K : Type} [CommSemiring K] {q n m : ℕ}
    (p : Palette K q) (h : c.WellFormed p) (hp : c.IsPlane) (hs : ∀ d ∈ c.legs, d.2 = true)
    (width : c.legs.length = n + m) (j : Fin p.right.length)
    (right : (Fin m → Fin q) → K) (hj : p.right.get j = ⟨m, right⟩)
    (V : (Fin (n + m) → Fin q) → K)
    (hV : ∀ a, gadgetValue p c a = V (a ∘ (finCongr width).symm)) :
    let t := c.closeBoundaryTail n j.val
    ∃ out : t.legs.length = n, t.WellFormed p ∧ t.IsPlane ∧ (∀ d ∈ t.legs, d.2 = true) ∧
      ∀ a : Fin t.legs.length → Fin q, gadgetValue p t a = ∑ b : Fin m → Fin q,
        V (Fin.append (a ∘ (finCongr out).symm) b) * right (b ∘ Fin.revPerm) := by
  let t := c.closeBoundaryTail n j.val
  have hl : (c.legs.take n).length = n := by simp [List.length_take, width]
  have hr : (c.legs.drop n).length = m := by simp [List.length_drop, width]
  let e := finCongr hr
  have hport : (c.closingRow n j.val).ports.length = m := by
    simp only [List.length_map, List.length_reverse, hr]
  have hv : (c.closingRow n j.val).ValidStructural p :=
    Or.inl ⟨j.isLt, hport.trans (congrArg Signature.arity hj).symm⟩
  have ht := c.closeBoundaryTail_wellFormed h hs n j.val hv
  refine ⟨hl, ht, c.closeBoundaryTail_isPlane h hp hs n j.val ht,
    fun d hd => hs d (List.mem_of_mem_take hd), ?_⟩
  intro a
  let F (b : Fin (c.legs.drop n).length → Fin q) := right ((b ∘ e.symm) ∘ Fin.revPerm)
  have hF (b : Fin c.edgeCount → Fin q) : structuralValue p b (c.closingRow n j.val) =
      F (c.readClosingTail n b) := by
    have hstrip : structuralValue p b (c.closingRow n j.val) = rowValue p.right b (c.closingRow n j.val) :=
      ite_eq_right (fun h => (Nat.ne_of_lt j.isLt) h.2)
    refine hstrip.trans ((c.rowValue_of_signature p.right (c.closingRow n j.val) b j rfl hj hport).trans ?_)
    apply congrArg right
    funext k
    exact congrArg b (c.closeBoundaryTail_spoke j.val hr k)
  let e' := Equiv.arrowCongr e.symm (Equiv.refl (Fin q))
  calc
    _ = ∑ b : Fin (c.legs.drop n).length → Fin q, gadgetValue p c (c.appendBoundaryValues n a b) * F b :=
      c.closeBoundaryTail_value p n j.val F hF a
    _ = ∑ b : Fin m → Fin q, V (Fin.append (a ∘ (finCongr hl).symm) ((e' b) ∘ e.symm)) * F (e' b) := by
      let fn (b : Fin (c.legs.drop n).length → Fin q) :=
        V (Fin.append (a ∘ (finCongr hl).symm) (b ∘ e.symm)) * F b
      refine (?_ : (∑ b : Fin (c.legs.drop n).length → Fin q, _) = ∑ b, fn b).trans (Equiv.sum_comp e' fn).symm
      apply Finset.sum_congr rfl
      intro b _
      have he := hV (c.appendBoundaryValues n a b)
      rw [c.appendBoundaryValues_cast width hl hr a b] at he
      exact congrArg (· * F b) he
    _ = _ := by
      apply Finset.sum_congr rfl
      intro b _
      have hb : (e' b) ∘ e.symm = b := funext fun i => congrArg b (e.apply_symm_apply i)
      simp only [F, hb]

theorem gadgetValue_closed {K : Type} [CommSemiring K] {q : ℕ} (p : Palette K q)
    (empty : c.legs = []) (x : Fin c.legs.length → Fin q) : gadgetValue p c x = holant p c := by
  have hlen : c.legs.length = 0 := by simp [empty]
  have he (a : Fin c.edgeCount → Fin q) : ∀ i, a (c.legs.get i).1 = x i :=
    fun i => Fin.elim0 (i.cast hlen)
  simp only [gadgetValue, holant, he, implies_true, ite_true]

/-- A plane gadget realizing a tensor whose missing ends are all structural. -/
structure Realizes {K : Type} [CommSemiring K] {q : ℕ} (c : Code) (p : Palette K q)
    {n : ℕ} (V : (Fin n → Fin q) → K) : Prop where
  width : c.legs.length = n
  wellFormed : c.WellFormed p
  plane : c.IsPlane
  structural : ∀ d ∈ c.legs, d.2 = true
  value : ∀ a, gadgetValue p c a = V (a ∘ (finCongr width).symm)

variable {c}

theorem Realizes.close {K : Type} [CommSemiring K] {q n m : ℕ} {p : Palette K q}
    {V : (Fin (n + m) → Fin q) → K} (h : c.Realizes p V) (j : Fin p.right.length)
    (R : (Fin m → Fin q) → K) (hj : p.right.get j = ⟨m, R⟩) :
    (c.closeBoundaryTail n j.val).Realizes p
      (fun a => ∑ b : Fin m → Fin q, V (Fin.append a b) * R (b ∘ Fin.revPerm)) := by
  obtain ⟨w, h, hp, hs, hv⟩ := c.closeBoundaryTail_realizes p h.wellFormed h.plane h.structural h.width j R hj V h.value
  exact ⟨w, h, hp, hs, hv⟩

/-- Close a nonempty terminal block against the implicit equality of its arity. -/
theorem Realizes.closeImplicitEquality {K : Type} [CommSemiring K] {q n m : ℕ} {p : Palette K q}
    {V : (Fin (n + m) → Fin q) → K} (h : c.Realizes p V) (mode : p.equalities = true) (pos : 0 < m) :
    (c.closeBoundaryTail n p.right.length).Realizes p
      (fun a => ∑ x : Fin q, V (Fin.append a (fun _ => x))) := by
  classical
  have front : (c.legs.take n).length = n := by simp [List.length_take, h.width]
  have tail : (c.legs.drop n).length = m := by simp [List.length_drop, h.width]
  have ports : (c.closingRow n p.right.length).ports ≠ [] := by
    apply List.ne_nil_of_length_pos
    simpa only [closingRow, List.length_map, List.length_reverse, tail] using pos
  have valid : (c.closingRow n p.right.length).ValidStructural p := Or.inr ⟨mode, rfl, ports⟩
  have well := c.closeBoundaryTail_wellFormed h.wellFormed h.structural n p.right.length valid
  refine ⟨front, well, c.closeBoundaryTail_isPlane h.wellFormed h.plane h.structural n p.right.length well,
    fun d hd => h.structural d (List.mem_of_mem_take hd), ?_⟩
  intro a
  let m' := (c.legs.drop n).length
  let F (y : Fin m' → Fin q) : K := if ∀ i j, y i = y j then 1 else 0
  have member (e : Fin c.edgeCount) : e ∈ (c.closingRow n p.right.length).ports ↔
      ∃ i : Fin m', ((c.legs.drop n).get i).1 = e := by
    change e ∈ ((c.legs.drop n).reverse.map Prod.fst) ↔ _
    constructor
    · intro he
      obtain ⟨d, hd, eq⟩ := List.mem_map.mp he
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp (List.mem_reverse.mp hd)
      exact ⟨i, (congrArg Prod.fst hi).trans eq⟩
    · rintro ⟨i, rfl⟩
      exact List.mem_map.mpr ⟨_, List.mem_reverse.mpr (List.get_mem _ i), rfl⟩
  have values (s : Fin c.edgeCount → Fin q) :
      structuralValue p s (c.closingRow n p.right.length) = F (c.readClosingTail n s) := by
    have eq :
        (∀ e ∈ (c.closingRow n p.right.length).ports,
          ∀ e' ∈ (c.closingRow n p.right.length).ports, s e = s e') ↔
        ∀ i j : Fin m', s ((c.legs.drop n).get i).1 = s ((c.legs.drop n).get j).1 := by
      constructor
      · intro h i j
        exact h _ ((member _).mpr ⟨i, rfl⟩) _ ((member _).mpr ⟨j, rfl⟩)
      · intro h e he e' he'
        obtain ⟨i, rfl⟩ := (member _).mp he
        obtain ⟨j, rfl⟩ := (member _).mp he'
        exact h i j
    change (if p.equalities ∧ p.right.length = p.right.length then _ else _) = _
    rw [ite_eq_left ⟨mode, rfl⟩]
    simp only [F, readClosingTail, eq]
    exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)
  rw [c.closeBoundaryTail_value p n p.right.length F values]
  simp_rw [h.value, c.appendBoundaryValues_cast h.width front tail a, F, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
  have tailPos : 0 < m' := by simpa only [m', tail] using pos
  let e : Fin q ≃ {s : Fin m' → Fin q // ∀ i j, s i = s j} :=
    ⟨fun x => ⟨fun _ => x, fun _ _ => rfl⟩, fun s => s.val ⟨0, tailPos⟩,
      fun _ => rfl, fun s => Subtype.ext (funext fun i => s.property _ i)⟩
  exact (Equiv.sum_comp e (fun s =>
    V (Fin.append (a ∘ (finCongr front).symm) (s.val ∘ (finCongr tail).symm)))).symm

theorem Realizes.congr {K : Type} [CommSemiring K] {q n : ℕ} {p : Palette K q}
    {V V' : (Fin n → Fin q) → K} (h : c.Realizes p V) (he : ∀ a, V a = V' a) : c.Realizes p V' :=
  ⟨h.width, h.wellFormed, h.plane, h.structural, fun a => (h.value a).trans (he _)⟩

theorem Realizes.closed {K : Type} [CommSemiring K] {q : ℕ} {p : Palette K q}
    {V : (Fin 0 → Fin q) → K} (h : c.Realizes p V) :
    c.IsNetwork p ∧ holant p c = V Fin.elim0 := by
  have empty := List.length_eq_zero_iff.mp h.width
  let a : Fin c.legs.length → Fin q := fun i => Fin.elim0 (i.cast h.width)
  have he : a ∘ (finCongr h.width).symm = Fin.elim0 := funext fun i => Fin.elim0 i
  exact ⟨⟨empty, h.wellFormed, h.plane⟩, (c.gadgetValue_closed p empty a).symm.trans ((h.value a).trans (congrArg V he))⟩

end Undec.Code
