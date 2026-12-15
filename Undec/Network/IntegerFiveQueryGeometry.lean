module

public import Undec.Network.IntegerFiveQueryCode
public import Undec.Network.Pictures
public import Undec.Core.Holant.Source.BipartiteDegreeTwoCompression
public import Undec.Core.Holant.Source.MapReverseRotationPlane
public import Undec.Core.Holant.Source.OrbitCountRotation
public import Undec.Core.Holant.Source.PermutationOrbitProductIdentity
public import Undec.Core.Holant.Source.PermutationOrbitSum
public import Undec.Core.Holant.Problem.PlanarPottsRepresentativeCount

/-! The source vertex cycles and the two internal wires of each cubic
edge transfer the plane rotation directly to the query code. -/

@[expose] public section

namespace Undec.IntegerFiveValues

open Core.Holant.Problem Core.Holant.Source Core.Holant.Algorithm.Pfaffian Network

private theorem row_formPerm_succ {α : Type} [DecidableEq α]
    (row : List α) (nodup : row.Nodup) (i : Fin row.length) :
    row.formPerm (row.get i) = row.get (finRotate row.length i) := by
  have e : (⟨(i.val + 1) % row.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ :
      Fin row.length) = finRotate row.length i := by
    apply Fin.ext
    simp [finRotate_apply, Fin.add_def, Nat.add_mod_mod]
  simpa only [List.get_eq_getElem, congrArg Fin.val e.symm] using
    List.formPerm_apply_getElem row nodup i.val i.isLt

private theorem sourceRows_vertexRows (input : PlanarPottsInput) :
    VertexRows (input.val.rotationPermutation input.property.1).symm
      (input.val.canonicalOrderedRowsCertificate input.property.1).rows := by
  let A := input.val.canonicalOrderedRowsCertificate input.property.1
  let r := input.val.rotationPermutation input.property.1
  have inj (i : Fin A.rows.length) : Function.Injective (A.rows.get i).get := by
    intro a b hab
    have h : (⟨i, a⟩ : Σ v : Fin A.rows.length, Fin (A.rows.get v).length) = ⟨i, b⟩ :=
      A.injective hab
    exact eq_of_heq (Sigma.mk.inj h).2
  have nodup (i : Fin A.rows.length) : (A.rows.get i).Nodup :=
    List.nodup_iff_injective_get.mpr (inj i)
  refine ⟨?_, ?_, ?_⟩
  · rw [List.nodup_flatten]
    refine ⟨fun row mem => ?_, ?_⟩
    · obtain ⟨i, rfl⟩ := List.mem_iff_get.mp mem
      exact nodup i
    · change A.rows.Pairwise List.Disjoint
      rw [← List.ofFn_get A.rows, List.pairwise_ofFn]
      intro i j hij d hi hj
      obtain ⟨a, ha⟩ := List.mem_iff_get.mp hi
      obtain ⟨b, hb⟩ := List.mem_iff_get.mp hj
      have h : (⟨i, a⟩ : Σ v : Fin A.rows.length, Fin (A.rows.get v).length) = ⟨j, b⟩ :=
        A.injective (ha.trans hb.symm)
      exact (ne_of_lt hij) (congrArg Sigma.fst h)
  · intro d
    obtain ⟨⟨i, j⟩, rfl⟩ := A.surjective d
    exact List.mem_flatten.mpr ⟨_, List.get_mem _ _, List.get_mem _ _⟩
  · intro row hr d hd
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hr
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hd
    rw [row_formPerm_succ _ (nodup i) j]
    apply r.injective
    rw [Equiv.apply_symm_apply]
    have step := A.rotation_prev i (finRotate _ j)
    rw [Equiv.symm_apply_apply] at step
    exact step

/-- Equality on the inherited source rows is exactly invariance under the
source rotation. -/
theorem cubicSourceRows_uniform_iff (input : PlanarPottsInput) {α : Type*}
    (a : Fin input.val.dartCount → α) :
    (∀ row ∈ (input.val.canonicalOrderedRowsCertificate input.property.1).rows,
      ∀ d ∈ row, ∀ e ∈ row, a d = a e) ↔
    ∀ d, a (input.val.rotation d) = a d := by
  let r := input.val.rotationPermutation input.property.1
  constructor
  · intro h d
    change a (r d) = a d
    have rows := sourceRows_vertexRows input
    obtain ⟨row, hr, hd⟩ := List.mem_flatten.mp (rows.covers (r d))
    have mem := List.formPerm_apply_mem_of_mem hd
    rw [rows.follows row hr (r d) hd, Equiv.symm_apply_apply] at mem
    exact h row hr (r d) hd d mem
  · intro h row hr d hd e he
    change ∀ x, a (r x) = a x at h
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hr
    have aRoot := canonicalOrbitRows_get_root r i d hd
    have bRoot := canonicalOrbitRows_get_root r i e he
    have same := (permutationOrbitId_eq_iff_sameCycle r d e).mp (aRoot.trans bRoot.symm)
    obtain ⟨n, _, _, hn⟩ := same.exists_pow_eq
    have invPow (k : ℕ) : a ((r ^ k) d) = a d := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, h, ih]
    exact (invPow n).symm.trans (congrArg a hn)

private theorem regularRows {α : Type} [DecidableEq α] {D k : ℕ}
    (e : Fin k × Fin D ≃ α) (p : Equiv.Perm α)
    (turn : ∀ i d, p (e (i, d)) = e (finRotate k i, d)) :
    VertexRows p (List.ofFn fun d => List.ofFn fun i => e (i, d)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [List.nodup_flatten, List.pairwise_ofFn]
    refine ⟨?_, ?_⟩
    · intro row hr
      obtain ⟨d, rfl⟩ := List.mem_ofFn.mp hr
      exact List.nodup_ofFn_ofInjective (fun i j hij => congrArg Prod.fst (e.injective hij))
    · intro d f hdf a ha hb
      obtain ⟨i, hi⟩ := List.mem_ofFn.mp ha
      obtain ⟨j, hj⟩ := List.mem_ofFn.mp hb
      exact (ne_of_lt hdf) (congrArg Prod.snd (e.injective (hi.trans hj.symm)))
  · intro a
    obtain ⟨⟨i, d⟩, rfl⟩ := e.surjective a
    exact List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨d, rfl⟩, List.mem_ofFn.mpr ⟨i, rfl⟩⟩
  · intro row hr a ha
    obtain ⟨d, rfl⟩ := List.mem_ofFn.mp hr
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    have nd : (List.ofFn (fun j => e (j, d))).Nodup :=
      List.nodup_ofFn_ofInjective (fun j l hjl => congrArg Prod.fst (e.injective hjl))
    let i' : Fin (List.ofFn (fun j => e (j, d))).length := i.cast (List.length_ofFn.symm)
    have hget (j : Fin k) : (List.ofFn (fun l => e (l, d))).get
        (j.cast List.length_ofFn.symm) = e (j, d) := by simp [List.get_eq_getElem]
    have rotate : finRotate _ i' = (finRotate k i).cast List.length_ofFn.symm := by
      apply Fin.ext
      simp [i', finRotate_apply, Fin.add_def]
    simpa only [i', hget, turn] using (row_formPerm_succ _ nd i').trans (congrArg _ rotate)

private def wirePortEquiv {D : ℕ} (p : Equiv.Perm (Fin D)) :
    Fin 2 × Fin D ≃ Fin 2 × Fin D where
  toFun s := (s.1, if s.1 = 0 then s.2 else p s.2)
  invFun s := (s.1, if s.1 = 0 then s.2 else p.symm s.2)
  left_inv := by intro ⟨i,d⟩; fin_cases i <;> simp
  right_inv := by intro ⟨i,d⟩; fin_cases i <;> simp

private def edgeClassesEquiv (D : ℕ) : Fin D ⊕ (Fin 2 × Fin D) ≃ Fin 3 × Fin D where
  toFun := Sum.elim (fun d => (0, d)) (fun s => (s.1.succ, s.2))
  invFun s := Fin.cases (.inl s.2) (fun i => .inr (i, s.2)) s.1
  left_inv := by rintro (d | ⟨i, d⟩) <;> simp
  right_inv := by intro ⟨i, d⟩; fin_cases i <;> rfl

private def incidenceRight {D : ℕ} (r p : Equiv.Perm (Fin D)) :
    Equiv.Perm (Fin 3 × Fin D) :=
  Core.Holant.Bridge.transportPerm (edgeClassesEquiv D)
    (Equiv.Perm.sumCongr r (Core.Holant.Bridge.transportPerm (wirePortEquiv p)
      (Equiv.prodCongr (finRotate 2) (Equiv.refl _))))

private abbrev incidenceLeft (D : ℕ) : Equiv.Perm (Fin 3 × Fin D) :=
  Equiv.prodCongr (finRotate 3) (Equiv.refl _)

private theorem right_zero {D : ℕ} (r p : Equiv.Perm (Fin D)) (d : Fin D) :
    incidenceRight r p (0, d) = (0, r d) := rfl

private theorem right_one {D : ℕ} (r p : Equiv.Perm (Fin D)) (d : Fin D) :
    incidenceRight r p (1, d) = (2, p d) := by
  simp [incidenceRight, edgeClassesEquiv, wirePortEquiv, Core.Holant.Bridge.transportPerm, Fin.cases]
  rfl

private theorem right_two {D : ℕ} (r p : Equiv.Perm (Fin D)) (d : Fin D) :
    incidenceRight r p (2, d) = (1, p.symm d) := by
  simp [incidenceRight, edgeClassesEquiv, wirePortEquiv, Core.Holant.Bridge.transportPerm, Fin.cases]
  rfl

private def dartSideEquiv (D : ℕ) :
    (Fin 3 × Fin D) ⊕ (Fin 3 × Fin D) ≃ Fin (3 * D) × Bool where
  toFun := Sum.elim (fun s => (finProdFinEquiv s, false)) (fun s => (finProdFinEquiv s, true))
  invFun s := if s.2 then .inr (finProdFinEquiv.symm s.1) else .inl (finProdFinEquiv.symm s.1)
  left_inv := by rintro (s | s) <;> simp
  right_inv := by
    intro ⟨e,b⟩
    cases b <;> exact Prod.ext (finProdFinEquiv.apply_symm_apply e) rfl

private noncomputable def sourceTurn (input : PlanarPottsInput) :
    Equiv.Perm (Fin input.val.dartCount) :=
  (input.val.rotationPermutation input.property.1).symm

private noncomputable def sourcePair (input : PlanarPottsInput) :
    Equiv.Perm (Fin input.val.dartCount) := input.val.pairingPermutation input.property.1

private noncomputable def incidenceSystem (input : PlanarPottsInput) :=
  BipartiteDegreeTwo.system (Equiv.refl (Fin 3 × Fin input.val.dartCount))
    (incidenceLeft input.val.dartCount) (incidenceRight (sourceTurn input) (sourcePair input))

set_option backward.isDefEq.respectTransparency false in
private theorem cubicQueryCode_vertexRows (label : ℕ) (input : PlanarPottsInput) :
    let e := dartSideEquiv input.val.dartCount
    VertexRows (Core.Holant.Bridge.transportPerm e (incidenceSystem input).left)
      ((cubicQueryCode label input).legs.reverse :: (cubicQueryCode label input).vertexDartRows) := by
  let D := input.val.dartCount
  let r := sourceTurn input
  let p := sourcePair input
  let w := wirePortEquiv p
  let R := Core.Holant.Bridge.transportPerm w (Equiv.prodCongr (finRotate 2) (Equiv.refl _))
  have interiors := regularRows w R (fun i d => by simp [R, Core.Holant.Bridge.transportPerm])
  have right := ((sourceRows_vertexRows input).sum interiors).map_equiv
    (edgeClassesEquiv D) (r' := incidenceRight r p) (fun d => by
      simp only [incidenceRight, Core.Holant.Bridge.transportPerm, Equiv.trans_apply]
      cases d <;> rfl)
  have left := regularRows (Equiv.refl (Fin 3 × Fin D)) (incidenceLeft D) (fun _ _ => rfl)
  have rows := (left.sum right).map_equiv (dartSideEquiv D)
    (r' := Core.Holant.Bridge.transportPerm (dartSideEquiv D) (incidenceSystem input).left) (fun d => by
      simp only [incidenceSystem, BipartiteDegreeTwo.system, Core.Holant.Bridge.transportPerm,
        Equiv.trans_apply, Equiv.symm_apply_apply]
      cases d <;> rfl)
  have interior (d : Fin D) : (List.ofFn (fun i => w (i,d))) = [(0,d),(1,p d)] := by
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
    rfl
  have constraint (d : Fin D) : (List.ofFn (fun i : Fin 3 => (i,d))) = [(0,d),(1,d),(2,d)] := by
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
    rfl
  have coded : VertexRows (Core.Holant.Bridge.transportPerm (dartSideEquiv D)
      (incidenceSystem input).left) (cubicQueryCode label input).vertexDartRows := by
    simpa [cubicQueryCode, Code.vertexDartRows, Code.tagDart, cubicQueryWireRow, cubicQueryEdge,
      List.map_map, List.map_append, List.map_ofFn, List.finRange, Function.comp_def, dartSideEquiv,
      edgeClassesEquiv, interior, constraint, w, wirePortEquiv, p, sourcePair] using rows
  refine ⟨coded.nodup, coded.covers, ?_⟩
  intro row mem d hd
  rcases List.mem_cons.mp mem with eq | mem
  · subst row
    contradiction
  · exact coded.follows row mem d hd

variable {K : Type} {p : Palette K 5}

theorem cubicQueryCode_wellFormed [Ring K] (mode : p.equalities = true) (right : p.right = [])
    (j : Fin p.left.length) (signature : p.left.get j = cubicTensor K) (input : PlanarPottsInput) :
    (cubicQueryCode j.val input).WellFormed p := by
  apply (cubicQueryCode j.val input).wellFormed_of_vertexRows
    (cubicQueryCode_vertexRows j.val input) false
  · intro i
    exact Fin.elim0 i
  · intro row mem
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp mem
    exact ⟨j.isLt, (congrArg Signature.arity signature).symm⟩
  · intro row mem
    refine Or.inr ⟨mode, ?_, ?_⟩
    rcases List.mem_append.mp mem with hr | hr
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr
      exact (congrArg List.length right).symm
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr
      exact (congrArg List.length right).symm
    rcases List.mem_append.mp mem with hr | hr
    · obtain ⟨r, hmem, rfl⟩ := List.mem_map.mp hr
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hmem
      exact fun empty => List.ne_nil_of_length_pos
        (input.val.canonicalOrderedRowsCertificate_positive _ i) (List.map_eq_nil_iff.mp empty)
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr
      exact List.cons_ne_nil _ _

private theorem sourcePair_involutive (input : PlanarPottsInput) :
    Function.Involutive (sourcePair input) := input.property.1.2.1

private theorem sourcePair_symm (input : PlanarPottsInput) :
    (sourcePair input).symm = sourcePair input := by
  apply Equiv.ext
  intro d
  apply (sourcePair input).injective
  rw [Equiv.apply_symm_apply, sourcePair_involutive input d]

private theorem sourcePair_orbitCount (input : PlanarPottsInput) :
    Permutation.orbitCount (sourcePair input) = input.val.edgeCount := by
  classical
  let A := FinitePairing.LowerEndpoint input.val.pairing
  let e : Bool × A ≃ Fin input.val.dartCount :=
    FinitePairing.boolProdLowerEndpointEquiv _ input.property.1.2.1 input.property.1.2.2
  let : Finite A := Finite.of_injective Subtype.val Subtype.val_injective
  let : Fintype A := Fintype.ofFinite _
  have hint (x : Bool × A) : e (Permutation.prodIdentity Equiv.boolNot x) = sourcePair input (e x) := by
    obtain ⟨b,d⟩ := x
    cases b
    · rfl
    · exact (input.property.1.2.1 d.val).symm
  have actual := Permutation.orbitCount_conj_equiv e hint
  have notCount : Permutation.orbitCount Equiv.boolNot = 1 := by
    have eq := Permutation.orbitCount_conj_equiv finTwoEquiv
      (first := finRotate 2) (second := Equiv.boolNot) (fun i => by fin_cases i <;> rfl)
    rw [← eq, Permutation.orbitCount_finRotate]
    rfl
  rw [← actual, Permutation.orbitCount_prodCongr_one, notCount, one_mul,
    ← planarPottsEdgeRepresentatives_card_eq_edgeCount input.val input.property.1]
  simp [A, FinitePairing.LowerEndpoint, planarPottsEdgeRepresentatives, Fintype.card_subtype]

private def faceTagsEquiv (D : ℕ) : (Fin D ⊕ Fin D) ⊕ Fin D ≃ Fin 3 × Fin D where
  toFun
    | .inl (.inl d) => (0,d)
    | .inl (.inr d) => (1,d)
    | .inr d => (2,d)
  invFun s := Fin.cases (.inl (.inl s.2))
    (fun j => Fin.cases (.inl (.inr s.2)) (fun _ => .inr s.2) j) s.1
  left_inv := by rintro ((d | d) | d) <;> rfl
  right_inv := by intro ⟨i,d⟩; fin_cases i <;> rfl

private theorem incidence_faceCount (input : PlanarPottsInput) :
    Permutation.orbitCount ((incidenceSystem input).left * (incidenceSystem input).right) =
      input.val.faceCount + input.val.edgeCount := by
  let r := sourceTurn input
  let p := sourcePair input
  let I := Equiv.refl (Fin input.val.dartCount)
  let T := BipartiteDegreeTwo.system I p r
  rw [show incidenceSystem input = BipartiteDegreeTwo.system
      (Equiv.refl _) (incidenceLeft input.val.dartCount) (incidenceRight r p) from rfl,
    BipartiteDegreeTwo.faceOrbitCount_eq]
  change Permutation.orbitCount (incidenceLeft _ * incidenceRight r p) = _
  have conjugate (d : (Fin input.val.dartCount ⊕ Fin input.val.dartCount) ⊕ Fin input.val.dartCount) :
      faceTagsEquiv _ (Equiv.Perm.sumCongr (T.left * T.right) p d) =
        (incidenceLeft input.val.dartCount * incidenceRight r p :
          Equiv.Perm (Fin 3 × Fin input.val.dartCount)) (faceTagsEquiv _ d) := by
    rcases d with (d | d) | d
    · change (1, r d) = incidenceLeft _ (incidenceRight r p (0,d))
      rw [right_zero]
      rfl
    · change (0, p d) = incidenceLeft _ (incidenceRight r p (1,d))
      rw [right_one]
      rfl
    · change (2, p d) = incidenceLeft _ (incidenceRight r p (2,d))
      rw [right_two, show p.symm = p from sourcePair_symm input]
      rfl
  rw [← Permutation.orbitCount_conj_equiv (faceTagsEquiv _) conjugate,
    Permutation.orbitCount_sumCongr, BipartiteDegreeTwo.faceOrbitCount_eq]
  change Permutation.orbitCount (p * r) + Permutation.orbitCount p = _
  rw [sourcePair_orbitCount]
  have flip := Permutation.orbitCount_conj_equiv r (first := p * r) (second := r * p) (fun _ => rfl)
  rw [flip]
  let reverse := input.val.reverseRotation input.property.1
  have wf := input.val.reverseRotation_wellFormed input.property.1
  have ord : reverse.facePermutation wf = r * p := by
    rw [reverse.facePermutation_eq_rotation_mul_pairing wf,
      input.val.reverseRotation_rotationPermutation, input.val.reverseRotation_pairingPermutation]
    rfl
  have face : Permutation.orbitCount (r * p) = reverse.faceCount :=
    (congrArg (fun s : Equiv.Perm (Fin input.val.dartCount) => Permutation.orbitCount s)
      ord.symm).trans (reverse.faceCount_eq_orbitCount wf).symm
  rw [face]
  exact congrArg (· + input.val.edgeCount) (input.val.reverseRotation_faceCount input.property.1)

private theorem incidence_componentCount (input : PlanarPottsInput) :
    (incidenceSystem input).componentCount = 1 := by
  rw [show incidenceSystem input = BipartiteDegreeTwo.system (Equiv.refl _)
      (incidenceLeft _) (incidenceRight (sourceTurn input) (sourcePair input)) from rfl,
    BipartiteDegreeTwo.componentCount_eq]
  let r := sourceTurn input
  let p := sourcePair input
  let T : PermutationSystem (Fin 3 × Fin input.val.dartCount) := ⟨incidenceLeft _, incidenceRight r p⟩
  change T.componentCount = 1
  have tag (i : Fin 3) (d : Fin input.val.dartCount) : T.Connected (0,d) (i,d) := by
    have h01 : T.Connected (0,d) (1,d) := Relation.EqvGen.rel _ _ (Or.inl rfl)
    have h12 : T.Connected (1,d) (2,d) := Relation.EqvGen.rel _ _ (Or.inl rfl)
    fin_cases i
    · exact Relation.EqvGen.refl _
    · exact h01
    · exact Relation.EqvGen.trans _ _ _ h01 h12
  let reverse := input.val.reverseRotation input.property.1
  have wf := input.val.reverseRotation_wellFormed input.property.1
  have connected := ((input.val.reverseRotation_isPlane_iff input.property.1).mpr input.property).2.2.1
  have lift (d e : Fin input.val.dartCount) : T.Connected (0,d) (0,e) := by
    have h := (reverse.mem_reachableFrom_iff_eqvGen wf d e).mp (connected d e)
    induction h with
    | rel d e step =>
      rcases step with hr | hp
      · change r d = e at hr
        exact Relation.EqvGen.rel _ _ (Or.inr ((right_zero r p d).trans (congrArg (0, ·) hr)))
      · change p d = e at hp
        have middle : T.Connected (1,d) (2,e) :=
          Relation.EqvGen.rel _ _ (Or.inr ((right_one r p d).trans (congrArg (2, ·) hp)))
        exact Relation.EqvGen.trans _ _ _ (tag 1 d)
          (Relation.EqvGen.trans _ _ _ middle (Relation.EqvGen.symm _ _ (tag 2 e)))
    | refl d => exact Relation.EqvGen.refl _
    | symm d e _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans d e f _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  let first : Fin input.val.dartCount := ⟨0, input.property.2.1⟩
  let : Fintype T.ComponentQuotient := Fintype.ofFinite _
  unfold PermutationSystem.componentCount
  rw [Nat.card_eq_fintype_card]
  refine Fintype.card_eq_one_iff.mpr ⟨⟦(0,first)⟧, ?_⟩
  refine fun x => Quotient.inductionOn x fun ⟨i,d⟩ => Quotient.sound ?_
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (tag i d)) (lift d first)

private theorem cubicQueryCode_vertexCount (label : ℕ) (input : PlanarPottsInput) :
    (cubicQueryCode label input).vertexCount = input.val.vertexCount + 2 * input.val.dartCount := by
  let A := input.val.canonicalOrderedRowsCertificate input.property.1
  have hrows : A.rows.length = input.val.vertexCount := by
    change (canonicalOrbitRows (input.val.rotationPermutation input.property.1)).length = _
    rw [canonicalOrbitRows, List.length_map, input.val.vertexCount_eq_orbitCount input.property.1,
      ← Permutation.card_orbitQuotient]
    simpa only [Nat.card_fin] using Nat.card_congr (canonicalOrbitEquiv _)
  have filter : (A.rows.filter (fun row => !row.isEmpty)) = A.rows := by
    refine List.filter_eq_self.mpr ?_
    intro row mem
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp mem
    have nonempty := List.ne_nil_of_length_pos (input.val.canonicalOrderedRowsCertificate_positive _ i)
    simpa [List.get_eq_getElem] using nonempty
  unfold Code.vertexCount cubicQueryCode
  simp only [List.filter_append, List.filter_map, Function.comp_def, List.isEmpty_map,
    cubicQueryWireRow, List.isEmpty_cons, Bool.not_false, List.filter_true, List.length_append,
    List.length_map, List.length_finRange, List.isEmpty_nil, ite_true, Nat.add_zero]
  change input.val.dartCount + ((A.rows.filter (fun row => !row.isEmpty)).length +
    input.val.dartCount) = _
  rw [filter, hrows]
  omega

/-- The exact emitted code is planar, including when the source map has loops. -/
theorem cubicQueryCode_isPlane [Ring K] (mode : p.equalities = true) (right : p.right = [])
    (j : Fin p.left.length) (signature : p.left.get j = cubicTensor K) (input : PlanarPottsInput) :
    (cubicQueryCode j.val input).IsPlane := by
  let c := cubicQueryCode j.val input
  let h := cubicQueryCode_wellFormed mode right j signature input
  let m := c.toMapCode h
  let hm := c.toMapCode_wellFormed h
  let e := dartSideEquiv input.val.dartCount
  have turn := (cubicQueryCode_vertexRows j.val input).rotation_eq (c.closedDartRows_vertexRows h)
  let iso : (incidenceSystem input).Isomorphism (m.componentPermutationSystem hm) := {
    pointEquiv := e.trans c.dartNumber
    left_commutes d := by
      have eq := congrFun turn (e d)
      change (Core.Holant.Bridge.transportPerm e (incidenceSystem input).left) (e d) =
        c.canonicalRotation h (e d) at eq
      have q : e ((incidenceSystem input).left d) = c.canonicalRotation h (e d) := by
        simpa only [Core.Holant.Bridge.transportPerm, Equiv.trans_apply, Equiv.symm_apply_apply] using eq
      exact (congrArg c.dartNumber q).trans (c.toMapCode_rotation h _).symm
    right_commutes d := by
      have q : e ((incidenceSystem input).right d) = flipPerm c (e d) := by cases d <;> rfl
      exact (congrArg c.dartNumber q).trans (c.toMapCode_pairing h _).symm
  }
  have faces := Permutation.orbitCount_conj_equiv iso.pointEquiv
    (first := (incidenceSystem input).left * (incidenceSystem input).right)
    (second := (m.componentPermutationSystem hm).left * (m.componentPermutationSystem hm).right)
    (fun d => by rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, iso.left_commutes, iso.right_commutes])
  have hfaces : m.faceCount = input.val.faceCount + input.val.edgeCount := by
    rw [m.faceCount_eq_orbitCount hm, m.facePermutation_eq_rotation_mul_pairing hm]
    exact faces.symm.trans (incidence_faceCount input)
  have hcomponents : m.componentCount = 1 :=
    (m.componentPermutationSystem_componentCount hm).symm.trans
      (iso.componentCount_eq.symm.trans (incidence_componentCount input))
  apply (c.isPlane_iff_toMapCode h).mpr
  refine ⟨hm, ?_⟩
  have heuler := input.property.2.2.2
  have hdarts := Core.Holant.Problem.MapCode.dartCount_eq_two_mul_edgeCount input.val input.property.1
  change m.eulerCharacteristic = 2 * (m.componentCount : ℤ) - 2 * (0 : ℤ)
  rw [hcomponents, MapCode.eulerCharacteristic, c.toMapCode_vertexCount h,
    cubicQueryCode_vertexCount, c.toMapCode_edgeCount h, hfaces]
  unfold MapCode.eulerCharacteristic at heuler
  have codeEdges : c.edgeCount = 3 * input.val.dartCount := rfl
  rw [codeEdges]
  omega

end Undec.IntegerFiveValues
