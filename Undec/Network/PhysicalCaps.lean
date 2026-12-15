module

public import Undec.Network.Caps
public import Undec.Network.Expansion
public import Undec.Core.Holant.Source.BipartiteDegreeTwoCompression

/-! The wire subdivision of a cap picture. -/

@[expose] public section

namespace Undec.Network.Caps

open Undec.Core.Holant.Source
open Permutation

noncomputable section

variable {A : Type} {dual : A → A} {allowed : Set (List A)} {word : List A}

namespace NumberedPicture

variable (P : NumberedPicture dual allowed word)

/-- The less numbered dart names the wire subdividing an edge. -/
abbrev Wire := {d : Fin P.map.dartCount // d < P.map.pairing d}

def wireDarts (wire : P.Wire) : List (Fin P.map.dartCount) :=
  [wire.val, P.map.pairing wire.val]

def wires : List P.Wire :=
  (List.finRange (Fintype.card P.Wire)).map (Fintype.equivFin P.Wire).symm

private theorem mem_wires (wire : P.Wire) : wire ∈ P.wires := by
  let e := Fintype.equivFin P.Wire
  exact List.mem_map.mpr ⟨e wire, List.mem_finRange _, e.symm_apply_apply wire⟩

private theorem wireDarts_disjoint {a b : P.Wire} (hab : a ≠ b) :
    (P.wireDarts a).Disjoint (P.wireDarts b) := by
  have hinv := P.planar.1.2.1
  intro x hx hy
  simp only [wireDarts, List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with ha | ha <;> rcases hy with hb | hb
  · exact hab (Subtype.ext (ha.symm.trans hb))
  · have he := ha.symm.trans hb
    have hr : P.map.pairing a.val = b.val := (congrArg P.map.pairing he).trans (hinv b.val)
    exact (lt_asymm (by simpa only [hr] using a.property)) (by simpa only [← he] using b.property)
  · have he := hb.symm.trans ha
    have hr : P.map.pairing b.val = a.val := (congrArg P.map.pairing he).trans (hinv a.val)
    exact (lt_asymm (by simpa only [hr] using b.property)) (by simpa only [← he] using a.property)
  · exact hab (Subtype.ext (hinv.injective (ha.symm.trans hb)))

private theorem wireDarts_cover (e : Fin P.map.dartCount) :
    e ∈ (P.wires.map P.wireDarts).flatten := by
  by_cases he : e < P.map.pairing e
  · let wire : P.Wire := ⟨e, he⟩
    exact List.mem_flatten.mpr
      ⟨P.wireDarts wire, List.mem_map.mpr ⟨wire, P.mem_wires wire, rfl⟩, List.mem_cons_self⟩
  · have hinv := P.planar.1.2.1 e
    have hlt : P.map.pairing e < e := lt_of_le_of_ne (le_of_not_gt he) (P.planar.1.2.2 e)
    let wire : P.Wire := ⟨P.map.pairing e, hinv.symm ▸ hlt⟩
    refine List.mem_flatten.mpr ⟨P.wireDarts wire,
      List.mem_map.mpr ⟨wire, P.mem_wires wire, rfl⟩, ?_⟩
    exact List.mem_cons_of_mem _ (List.mem_singleton.mpr hinv.symm)

private theorem wireDarts_nodup : (P.wires.map P.wireDarts).flatten.Nodup := by
  rw [← List.flatMap_def, List.nodup_flatMap]
  have hwires : P.wires.Nodup := (List.nodup_finRange _).map (Fintype.equivFin P.Wire).symm.injective
  exact ⟨fun w _ => by simp [wireDarts, (P.planar.1.2.2 w.val).symm],
    hwires.imp P.wireDarts_disjoint⟩

private theorem count_of_nodup_cover {β : Type} [DecidableEq β] {l : List β} (hn : l.Nodup)
    {x : β} (hx : x ∈ l) : l.count x = 1 :=
  Nat.le_antisymm (List.nodup_iff_count_le_one.mp hn x) (List.count_pos_iff.mpr hx)

/-- Each picture dart becomes one code edge. Removing the hub leaves
constraint ends on the boundary in reverse hub order. -/
def capCode (tileLabel : List (Fin P.map.dartCount) → ℕ) (wireLabel : ℕ) : Code where
  edgeCount := P.map.dartCount
  left := P.internalDarts.map fun row => ⟨tileLabel row, row⟩
  right := P.wires.map fun wire => ⟨wireLabel, P.wireDarts wire⟩
  legs := P.hubDarts.reverse.map fun d => (d, false)

theorem capCode_legs_length (tileLabel : List (Fin P.map.dartCount) → ℕ) (wireLabel : ℕ) :
    (P.capCode tileLabel wireLabel).legs.length = word.length := by
  simpa [capCode] using congrArg List.length P.hub_word

theorem capCode_legs_get (tileLabel : List (Fin P.map.dartCount) → ℕ) (wireLabel : ℕ)
    (i : Fin (P.capCode tileLabel wireLabel).legs.length) :
    (P.capCode tileLabel wireLabel).legs.get i =
      (P.hubDarts.reverse.get (i.cast (List.length_map _)), false) :=
  List.getElem_map (fun d => (d, false))

@[simp] theorem capCode_legs_side (tileLabel : List (Fin P.map.dartCount) → ℕ) (wireLabel : ℕ)
    (i : Fin (P.capCode tileLabel wireLabel).legs.length) :
    ((P.capCode tileLabel wireLabel).legs.get i).2 = false := by
  exact congrArg Prod.snd (P.capCode_legs_get tileLabel wireLabel i)

variable (tileLabel : List (Fin P.map.dartCount) → ℕ) (wireLabel : ℕ)

private theorem capCode_leftSidePorts :
    sidePorts (P.capCode tileLabel wireLabel).left = P.internalDarts.flatten := by
  simp [capCode, sidePorts, List.flatMap_def, Function.comp_def]

private theorem capCode_rightSidePorts :
    sidePorts (P.capCode tileLabel wireLabel).right = (P.wires.map P.wireDarts).flatten := by
  simp [capCode, sidePorts, List.flatMap_def, Function.comp_def]

theorem capCode_wellFormed {K : Type} {q : ℕ} (palette : Palette K q)
    (htile : ∀ row ∈ P.internalDarts, (⟨tileLabel row, row⟩ : Row P.map.dartCount).Valid palette.left)
    (hwire : ∀ wire : P.Wire,
      (⟨wireLabel, P.wireDarts wire⟩ : Row P.map.dartCount).ValidStructural palette) :
    (P.capCode tileLabel wireLabel).WellFormed palette := by
  refine ⟨?_, ?_, ?_⟩
  · intro row hr
    obtain ⟨inside, hinside, rfl⟩ := List.mem_map.mp hr
    exact htile inside hinside
  · intro row hr
    obtain ⟨wire, _, rfl⟩ := List.mem_map.mp hr
    exact hwire wire
  · intro dart
    change Fin P.map.dartCount at dart
    have hl := count_of_nodup_cover P.rows.nodup (P.rows.covers dart)
    have hr := count_of_nodup_cover P.wireDarts_nodup (P.wireDarts_cover dart)
    have hboundaryFalse : (P.capCode tileLabel wireLabel).legs.count (dart, false) =
        P.hubDarts.count dart := by
      exact (List.count_map_of_injective P.hubDarts.reverse
        (fun d : Fin P.map.dartCount => (d, false)) (fun _ _ h => congrArg Prod.fst h) dart).trans
          List.count_reverse
    have hboundaryTrue : (P.capCode tileLabel wireLabel).legs.count (dart, true) = 0 := by
      apply List.count_eq_zero_of_not_mem
      intro hm
      obtain ⟨_, _, he⟩ := List.mem_map.mp hm
      cases congrArg Prod.snd he
    rw [List.flatten_cons, List.count_append] at hl
    have hleft := P.capCode_leftSidePorts tileLabel wireLabel
    have hright := P.capCode_rightSidePorts tileLabel wireLabel
    refine ⟨?_, ?_, ?_⟩
    · calc
        _ = P.internalDarts.flatten.count dart + P.hubDarts.count dart :=
          congrArg₂ (· + ·) (congrArg (List.count dart) hleft) hboundaryFalse
        _ = 1 := by omega
    · calc
        _ = (P.wires.map P.wireDarts).flatten.count dart + 0 :=
          congrArg₂ (· + ·) (congrArg (List.count dart) hright) hboundaryTrue
        _ = 1 := by omega
    · have hsum := congrArg₂ (· + ·) hboundaryFalse hboundaryTrue
      exact hsum.symm ▸ (show P.hubDarts.count dart + 0 ≤ 1 by omega)

private def expectedRotation (x : Fin P.map.dartCount × Bool) : Fin P.map.dartCount × Bool :=
  (if x.2 then P.map.pairing x.1 else P.map.rotation x.1, x.2)

private theorem tagged_follows (tag : Bool) {l : List (Fin P.map.dartCount)}
    (hn : (l.map (fun d => (d, tag))).Nodup)
    (hf : ∀ x ∈ l, l.formPerm x = if tag then P.map.pairing x else P.map.rotation x)
    {x : Fin P.map.dartCount × Bool} (hx : x ∈ l.map (fun d => (d, tag))) :
    (l.map (fun d => (d, tag))).formPerm x = P.expectedRotation x := by
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
  rw [formPerm_map_apply_of_mem l _ hn d hd, hf d hd]
  rfl

private theorem wireDarts_follows (wire : P.Wire) {d : Fin P.map.dartCount} (hd : d ∈ P.wireDarts wire) :
    (P.wireDarts wire).formPerm d = P.map.pairing d := by
  simp only [wireDarts, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | hd
  · rw [wireDarts, List.formPerm_pair, Equiv.swap_apply_left]
  · subst d
    rw [wireDarts, List.formPerm_pair, Equiv.swap_apply_right, P.planar.1.2.1]

private theorem capCode_rotation {K : Type} {q : ℕ} {palette : Palette K q}
    (h : (P.capCode tileLabel wireLabel).WellFormed palette)
    (x : Undec.Dart (P.capCode tileLabel wireLabel)) :
    (P.capCode tileLabel wireLabel).canonicalRotation h x = P.expectedRotation x := by
  let c := P.capCode tileLabel wireLabel
  let tag (side : Bool) (d : Fin P.map.dartCount) : Fin P.map.dartCount × Bool := (d, side)
  have hrows : c.legs.reverse :: c.vertexDartRows =
      P.hubDarts.map (tag false) ::
        (P.internalDarts.map (List.map (tag false)) ++
          P.wires.map (fun wire => (P.wireDarts wire).map (tag true))) := by
    simp only [c, Code.vertexDartRows, capCode, ← List.map_reverse, List.reverse_reverse,
      List.map_map, Function.comp_def]
    rfl
  have hr := c.closedDartRows_vertexRows h
  rw [hrows] at hr
  obtain ⟨row, hrow, hx⟩ := List.mem_flatten.mp (hr.covers x)
  rw [← hr.follows row hrow x hx]
  have hn := (List.nodup_flatten.mp hr.nodup).1 row hrow
  rcases List.mem_cons.mp hrow with he | he
  · subst row
    exact P.tagged_follows false hn (fun d hd => P.rows.follows _ List.mem_cons_self d hd) hx
  · rcases List.mem_append.mp he with hl | hw
    · obtain ⟨internal, hi, rfl⟩ := List.mem_map.mp hl
      exact P.tagged_follows false hn
        (fun d hd => P.rows.follows _ (List.mem_cons_of_mem _ hi) d hd) hx
    · obtain ⟨wire, _, rfl⟩ := List.mem_map.mp hw
      exact P.tagged_follows true hn (fun _ hd => P.wireDarts_follows wire hd) hx

private theorem pairing_orbitCount (map : MapCode) (h : map.WellFormed) :
    Permutation.orbitCount (map.pairingPermutation h) = map.edgeCount := by
  let p := map.pairingPermutation h
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hpow : p ^ 2 = 1 := by simpa only [pow_two] using map.pairingPermutation_mul_self h
  have htype := Equiv.Perm.cycleType_of_pow_prime_eq_one hpow
  have hs := p.sum_cycleType
  rw [htype, Multiset.sum_replicate, nsmul_eq_mul,
    map.pairingPermutation_support_eq_univ h, Finset.card_univ, Fintype.card_fin] at hs
  have hempty : IsEmpty {d // p d = d} := ⟨fun d => map.pairingPermutation_ne h d.val d.prop⟩
  change Permutation.orbitCount p = map.edgeCount
  rw [Permutation.orbitCount, Fintype.card_eq_zero_iff.mpr hempty, add_zero]
  change p.cycleType.card = map.dartCount / 2
  calc
    _ = (p.cycleType.card * 2) / 2 := (Nat.mul_div_cancel _ (by decide : 0 < 2)).symm
    _ = map.dartCount / 2 := congrArg (· / 2) hs

/-- The dart system after inserting a bivalent vertex in each edge. -/
def subdividedSystem (map : MapCode) (h : map.WellFormed) :
    PermutationSystem (Fin map.dartCount ⊕ Fin map.dartCount) :=
  BipartiteDegreeTwo.system (Equiv.refl _) (map.rotationPermutation h) (map.pairingPermutation h)

/-- Subdivision preserves the componentwise Euler measure at zero genus. -/
theorem subdivided_euler (map : MapCode) (hp : map.IsPlanar) :
    (subdividedSystem map hp.1).eulerPotential + map.dartCount = 0 := by
  let old := map.componentPermutationSystem hp.1
  let new := subdividedSystem map hp.1
  have hc : new.componentCount = old.componentCount :=
    BipartiteDegreeTwo.componentCount_eq (Equiv.refl _) old.left old.right
  have hf : Permutation.orbitCount (new.left * new.right) =
      Permutation.orbitCount (old.left * old.right) :=
    BipartiteDegreeTwo.faceOrbitCount_eq (Equiv.refl _) old.left old.right
  have hv : Permutation.orbitCount new.left = Permutation.orbitCount old.left + map.edgeCount :=
    (orbitCount_sumCongr old.left old.right).trans
      (congrArg (Permutation.orbitCount old.left + ·) (pairing_orbitCount map hp.1))
  have heuler := (map.isPlanar_iff_componentEulerMeasure_eq_zero hp.1).mp hp
  rw [map.componentEulerMeasure_eq_eulerPotential_add_edgeCount hp.1] at heuler
  change old.eulerPotential + map.edgeCount = 0 at heuler
  obtain ⟨k, hk⟩ := map.dartCount_even hp.1
  have hcount : map.dartCount = 2 * map.edgeCount := by
    unfold MapCode.edgeCount
    omega
  change new.eulerPotential + map.dartCount = 0
  unfold PermutationSystem.eulerPotential at heuler ⊢
  rw [hc, hf, hv]
  have hcount' : (map.dartCount : ℤ) = 2 * map.edgeCount := by exact_mod_cast hcount
  push_cast
  omega

private def sumDartEquiv (n : ℕ) : Fin n ⊕ Fin n ≃ Fin n × Bool where
  toFun
    | .inl d => (d, false)
    | .inr d => (d, true)
  invFun d := if d.2 then .inr d.1 else .inl d.1
  left_inv := by rintro (a | b) <;> rfl
  right_inv := by rintro ⟨d, b⟩; cases b <;> rfl

/-- Wire subdivision and excision of the hub give a plane open code. -/
theorem capCode_isPlane {K : Type} {q : ℕ} {palette : Palette K q}
    (h : (P.capCode tileLabel wireLabel).WellFormed palette) :
    (P.capCode tileLabel wireLabel).IsPlane := by
  let c := P.capCode tileLabel wireLabel
  let map := c.toMapCode h
  let hm := c.toMapCode_wellFormed h
  let e := (sumDartEquiv P.map.dartCount).trans c.dartNumber
  let iso : (subdividedSystem P.map P.planar.1).Isomorphism (map.componentPermutationSystem hm) := by
    refine ⟨e, ?_, ?_⟩
    · intro d
      change _ = (c.toMapCode h).rotation (c.dartNumber (sumDartEquiv _ d))
      rw [c.toMapCode_rotation h, P.capCode_rotation tileLabel wireLabel h]
      cases d <;> rfl
    · intro d
      change _ = (c.toMapCode h).pairing (c.dartNumber (sumDartEquiv _ d))
      rw [c.toMapCode_pairing h]
      cases d <;> rfl
  apply (c.isPlane_iff_toMapCode h).mpr
  apply (map.isPlanar_iff_componentEulerMeasure_eq_zero hm).mpr
  rw [map.componentEulerMeasure_eq_eulerPotential_add_edgeCount hm, ← iso.eulerPotential_eq]
  rw [show map.edgeCount = P.map.dartCount from c.toMapCode_edgeCount h]
  exact subdivided_euler P.map P.planar

end NumberedPicture

open scoped BigOperators

variable {q : ℕ} {Γ : Type}

/-- The ordinary-letter tile on the exposed ports of an open code. -/
def boundaryTile (L : Lettering q Γ) (c : Code) (labels : Fin c.edgeCount → Fin q)
    (state : Fin c.legs.length → Fin q) : Qbar :=
  ∏ i, L.letter (labels (c.legs.get i).1) (state i)

private theorem boundary_contraction (L : Lettering q Γ) (c : Code)
    (hside : ∀ i : Fin c.legs.length, (c.legs.get i).2 = false)
    (labels fixed : Fin c.edgeCount → Fin q) :
    (∑ state : Fin c.legs.length → Fin q,
      c.boundaryFactor L state labels * boundaryTile L c fixed state) =
      if ∀ i : Fin c.legs.length, labels (c.legs.get i).1 = fixed (c.legs.get i).1 then 1 else 0 := by
  classical
  simp only [Code.boundaryFactor, boundaryTile, hside, Bool.false_eq_true, ↓reduceIte,
    ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (i : Fin c.legs.length) (x : Fin q) =>
    L.dualLetter (labels (c.legs.get i).1) x * L.letter (fixed (c.legs.get i).1) x)]
  have hd (i : Fin c.legs.length) :
      (∑ x : Fin q, L.dualLetter (labels (c.legs.get i).1) x *
          L.letter (fixed (c.legs.get i).1) x) =
        if labels (c.legs.get i).1 = fixed (c.legs.get i).1 then 1 else 0 := by
    simpa only [mul_comm, eq_comm] using
      L.sum_letter_mul_dualLetter (fixed (c.legs.get i).1) (labels (c.legs.get i).1)
  simp_rw [hd, Fintype.prod_boole]
  by_cases h : ∀ i : Fin c.legs.length, labels (c.legs.get i).1 = fixed (c.legs.get i).1
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]

private theorem contract_boundary_tile (L : Lettering q Γ) (palette : Palette Qbar q) (c : Code)
    (h : c.WellFormed palette) (hside : ∀ i : Fin c.legs.length, (c.legs.get i).2 = false)
    (fixed : Fin c.edgeCount → Fin q)
    (hunique : ∀ a, c.Supported L palette a →
      (∀ i : Fin c.legs.length, a (c.legs.get i).1 = fixed (c.legs.get i).1) → a = fixed) :
    (∑ state : Fin c.legs.length → Fin q,
      gadgetValue palette c state * boundaryTile L c fixed state) =
      c.configurationWeight L palette fixed := by
  classical
  let weight := c.configurationWeight L palette
  calc
    _ = ∑ a : Fin c.edgeCount → Fin q, weight a *
        (∑ state : Fin c.legs.length → Fin q,
          c.boundaryFactor L state a * boundaryTile L c fixed state) := by
      simp_rw [c.gadget_expansion L palette h, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum, weight]
    _ = ∑ a : Fin c.edgeCount → Fin q, weight a *
        (if ∀ i : Fin c.legs.length, a (c.legs.get i).1 = fixed (c.legs.get i).1 then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [boundary_contraction L c hside]
    _ = _ := by
      rw [Finset.sum_eq_single fixed]
      · simp [weight]
      · intro a _ ha
        by_cases he : ∀ i : Fin c.legs.length, a (c.legs.get i).1 = fixed (c.legs.get i).1
        · have hz : weight a = 0 := by
            by_contra hne
            exact ha (hunique a ((c.configurationWeight_ne_zero_iff L palette _).mp hne) he)
          simp [hz]
        · rw [ite_eq_right he, mul_zero]
      · simp

namespace NumberedPicture

variable (P : NumberedPicture dual allowed word)
variable (tileLabel : List (Fin P.map.dartCount) → ℕ) (wireLabel : ℕ)
variable (L : Lettering q Γ) (palette : Palette Qbar q) (colour : A → Fin q)

private theorem coefficient_of_listed_tile {e : ℕ} (r : Row e)
    {tile actual : Fin r.ports.length → Fin q}
    (ht : r.listedTensor palette.left = L.tile tile) :
    L.coefficient (r.listedTensor palette.left) actual = if tile = actual then 1 else 0 := by
  change (⟨r.ports.length, (r.listedTensor palette.left).table⟩ : Signature Qbar q) =
    ⟨r.ports.length, (L.tile tile).table⟩ at ht
  have ht' : (r.listedTensor palette.left).table = (L.tile tile).table :=
    eq_of_heq (Signature.mk.inj ht).2
  unfold Lettering.coefficient Signature.onLetters
  rw [ht']
  exact L.coefficient_tile tile actual

/-- The letters shown on the subdivided edges of the cap. -/
def capLetters : Fin (P.capCode tileLabel wireLabel).edgeCount → Fin q := colour ∘ P.letter

private theorem capCode_unique_when_pinned
    (htile : ∀ row ∈ (P.capCode tileLabel wireLabel).left, row.listedTensor palette.left =
      L.tile (row.onPorts (P.capLetters tileLabel wireLabel colour)))
    (a : Fin (P.capCode tileLabel wireLabel).edgeCount → Fin q)
    (ha : (P.capCode tileLabel wireLabel).Supported L palette a)
    (hpin : ∀ i : Fin (P.capCode tileLabel wireLabel).legs.length,
      a ((P.capCode tileLabel wireLabel).legs.get i).1 =
        P.capLetters tileLabel wireLabel colour ((P.capCode tileLabel wireLabel).legs.get i).1) :
    a = P.capLetters tileLabel wireLabel colour := by
  classical
  let c := P.capCode tileLabel wireLabel
  let fixed := P.capLetters tileLabel wireLabel colour
  funext dart
  change Fin P.map.dartCount at dart
  have hm := P.rows.covers dart
  rw [List.flatten_cons, List.mem_append] at hm
  rcases hm with hhub | hins
  · have hd : (dart, false) ∈ c.legs :=
      List.mem_map.mpr ⟨dart, List.mem_reverse.mpr hhub, rfl⟩
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hd
    have hdart : (c.legs.get i).1 = dart := congrArg Prod.fst hi
    change a dart = fixed dart
    rw [← hdart]
    exact hpin i
  · obtain ⟨ports, hports, hmem⟩ := List.mem_flatten.mp hins
    let row : Row c.edgeCount := ⟨tileLabel ports, ports⟩
    have hr : row ∈ c.left := List.mem_map.mpr ⟨ports, hports, rfl⟩
    have hnonnull := ha.1 row hr
    change L.coefficient (row.listedTensor palette.left) (row.onPorts a) ≠ 0 at hnonnull
    rw [coefficient_of_listed_tile L palette row (htile row hr)] at hnonnull
    have heq : row.onPorts fixed = row.onPorts a := by
      by_contra hn
      exact hnonnull (ite_eq_right hn)
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hmem
    have hs : a (ports.get i) = fixed (ports.get i) := (congrFun heq i).symm
    simpa only [hi] using hs

/-- Capping the displayed hub tile multiplies an arbitrary payload by a
nonzero scalar. The state on the removed hub ports is summed over. -/
theorem capCode_capping_value
    (h : (P.capCode tileLabel wireLabel).WellFormed palette)
    (htile : ∀ row ∈ (P.capCode tileLabel wireLabel).left, row.listedTensor palette.left =
      L.tile (row.onPorts (P.capLetters tileLabel wireLabel colour)))
    (hwire : ∀ row ∈ (P.capCode tileLabel wireLabel).right,
      (P.capCode tileLabel wireLabel).structuralFactor L palette row
        (P.capLetters tileLabel wireLabel colour) ≠ 0)
    {n : ℕ} (payload : (Fin n → Fin q) → Qbar) :
    ∃ scalar : Qbar, scalar ≠ 0 ∧ ∀ output,
      (∑ state : Fin (P.capCode tileLabel wireLabel).legs.length → Fin q,
        gadgetValue palette (P.capCode tileLabel wireLabel) state *
          boundaryTile L (P.capCode tileLabel wireLabel)
            (P.capLetters tileLabel wireLabel colour) state * payload output) =
        scalar * payload output := by
  let c := P.capCode tileLabel wireLabel
  let fixed := P.capLetters tileLabel wireLabel colour
  have hsup : c.Supported L palette fixed := by
    refine ⟨?_, hwire⟩
    intro row hr
    change L.coefficient (row.listedTensor palette.left) (row.onPorts fixed) ≠ 0
    rw [coefficient_of_listed_tile L palette row (htile row hr)]
    simp [fixed]
  refine ⟨c.configurationWeight L palette fixed,
    (c.configurationWeight_ne_zero_iff L palette fixed).mpr hsup, ?_⟩
  intro output
  rw [← Finset.sum_mul, contract_boundary_tile L palette c h
    (P.capCode_legs_side tileLabel wireLabel) fixed
    (P.capCode_unique_when_pinned tileLabel wireLabel L palette colour htile)]

end NumberedPicture

end

end Undec.Network.Caps
