module

public import Undec.Network.BlockSelectorReadings
public import Undec.Network.Reflection.TileAlgorithm
public import Undec.Network.BinaryWireCaps
public import Undec.Network.FiniteType
public import Undec.Network.TileTractability

/-! A word tile followed by a selector, together with its reflected tensor. -/

@[expose] public section

namespace Undec.Network.MirrorSwitch

open Caps
open Undec.Core.Holant.Complexity.Structured (reverseOfFnRev)
open TileAlgorithm
open scoped BigOperators

variable {q : ℕ} {A Γ : Type}

/-- The two orientations of each relator, in their palette order. -/
def relatorOrientations (dual : A → A) (relators : List (List A)) : List (List A) :=
  relators ++ relators.map (inverseWord dual)

variable (L : Lettering q Γ) (colour : A → Fin q) (first second : Finset (Fin q))

/-- The test-word tile and the eight-port selector. -/
noncomputable def signature (word : List A) : Signature Qbar q :=
  tiledSwitch L colour word (BlockSelector.selector Qbar first second).table

/-- The switch, its mirror, and the tiles of the two orientations of each relator. -/
noncomputable def constraints (dual : A → A) (relators : List (List A)) (word : List A) : List (Signature Qbar q) :=
  let S := signature L colour first second word
  S :: S.reflect :: (relatorOrientations dual relators).map (fun u => L.tile (colour ∘ u.get))

/-- Choose binary equality or all positive-arity equalities as the structural side. -/
noncomputable def palette (implicitEqualities : Bool) (dual : A → A) (relators : List (List A)) (word : List A) :
    Palette Qbar q :=
  let left := constraints L colour first second dual relators word
  if implicitEqualities then allEqualitiesPalette left else binaryEqualityPalette left

theorem palette_left (implicitEqualities : Bool) (dual : A → A) (relators : List (List A)) (word : List A) :
    (palette L colour first second implicitEqualities dual relators word).left =
      constraints L colour first second dual relators word := by
  cases implicitEqualities <;> rfl

private theorem reverse_mem_orientations (dual : A → A) (involutive : Function.Involutive dual)
    (relators : List (List A)) (closed : ∀ r ∈ relators, r.map dual ∈ relators)
    (word : List A) (mem : word ∈ relatorOrientations dual relators) :
    word.reverse ∈ relatorOrientations dual relators := by
  rcases List.mem_append.mp mem with h | h
  · apply List.mem_append_right
    refine List.mem_map.mpr ⟨word.map dual, closed word h, ?_⟩
    simp [inverseWord, List.map_reverse, List.map_map, involutive]
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
    exact List.mem_append_left _ (by simpa [inverseWord, List.map_reverse] using closed r hr)

/-- The left list contains the reflection of every listed tensor. -/
theorem reflection_closed (implicitEqualities : Bool) (dual : A → A) (involutive : Function.Involutive dual)
    (relators : List (List A)) (closed : ∀ r ∈ relators, r.map dual ∈ relators) (word : List A) :
    (palette L colour first second implicitEqualities dual relators word).ReflectionClosed := by
  constructor
  · rw [palette_left]
    intro S hS
    change S ∈ signature L colour first second word :: (signature L colour first second word).reflect ::
      (relatorOrientations dual relators).map (fun u => L.tile (colour ∘ u.get)) at hS
    rcases List.mem_cons.mp hS with rfl | hS
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · rcases List.mem_cons.mp hS with rfl | hS
      · rw [Signature.reflect_reflect]
        exact List.mem_cons_self
      · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hS
        rw [Lettering.wordTile_reflect]
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_map_of_mem (reverse_mem_orientations dual involutive relators closed r hr)))
  · intro S hS
    cases implicitEqualities
    · change S ∈ [equality Qbar q 2] at hS
      obtain rfl := List.mem_singleton.mp hS
      exact List.mem_singleton.mpr (Signature.reflect_equality 2)
    · exact (List.not_mem_nil hS).elim

variable [Group Γ]

/-- The group element spelled by a word of selected letters. -/
def readWord (word : List A) : Γ := (word.map (L.deg ∘ colour)).prod

theorem read_inverseWord (dual : A → A)
    (inverseDegree : ∀ a, L.deg (colour (dual a)) = (L.deg (colour a))⁻¹) (word : List A) :
    readWord L colour (inverseWord dual word) = (readWord L colour word)⁻¹ := by
  unfold readWord
  rw [inverseWord, List.map_map, List.map_reverse, List.prod_inv_reverse]
  congr 2
  rw [List.map_map]
  exact List.map_congr_left fun a _ => inverseDegree a

private theorem wordTile_readings (word : List A) (a : Fin word.length → Fin q)
    (support : L.coefficient (L.tile (colour ∘ word.get)) a ≠ 0) :
    L.constraintReading a = readWord L colour word ∧
      L.constraintReading (a ∘ Fin.rev) = readWord L colour word.reverse := by
  have same : colour ∘ word.get = a := by
    by_contra different
    exact support ((L.coefficient_tile _ _).trans (ite_eq_right different))
  subst a
  constructor
  · change (List.ofFn ((L.deg ∘ colour) ∘ word.get)).prod = _
    rw [← List.map_ofFn, List.ofFn_get]
    rfl
  · change (List.ofFn (fun i => (L.deg ∘ colour ∘ word.get) (Fin.rev i))).prod = _
    rw [← reverseOfFnRev]
    change (List.ofFn ((L.deg ∘ colour) ∘ word.get)).reverse.prod = _
    rw [← List.map_ofFn, List.ofFn_get, ← List.map_reverse]
    rfl

omit [Group Γ] in
private theorem signature_coefficient (word : List A) (a : Fin (word.length + 8) → Fin q) :
    L.coefficient (signature L colour first second word) a =
      L.coefficient (L.tile (colour ∘ word.get)) (a ∘ Fin.castAdd 8) *
        L.coefficient (BlockSelector.selector Qbar first second) (a ∘ Fin.natAdd word.length) := by
  let front (x : Fin word.length → Fin q) :=
    (L.tile (colour ∘ word.get)).table x * ∏ j, L.dualLetter (a (Fin.castAdd 8 j)) (x j)
  let rear (y : Fin 8 → Fin q) :=
    (BlockSelector.selector Qbar first second).table y * ∏ j : Fin 8, L.dualLetter (a (Fin.natAdd word.length j)) (y j)
  let split : (Fin (word.length + 8) → Fin q) ≃ ((Fin word.length → Fin q) × (Fin 8 → Fin q)) :=
    (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl _)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  change (∑ x : Fin (word.length + 8) → Fin q,
    ((L.tile (colour ∘ word.get)).table (x ∘ Fin.castAdd 8) *
      (BlockSelector.selector Qbar first second).table (x ∘ Fin.natAdd word.length)) *
        ∏ j : Fin (word.length + 8), L.dualLetter (a j) (x j)) = (∑ x, front x) * ∑ y, rear y
  calc
    _ = ∑ s : (Fin word.length → Fin q) × (Fin 8 → Fin q), front s.1 * rear s.2 := by
      refine Fintype.sum_equiv split _ _ fun x => ?_
      rw [Fin.prod_univ_add]
      change _ = front (x ∘ Fin.castAdd 8) * rear (x ∘ Fin.natAdd word.length)
      dsimp [front, rear]
      ac_rfl
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [← Finset.mul_sum, ← Finset.sum_mul]

variable (dualIndex : Fin q → Fin q) (compatible : BlockSelector.Compatible L dualIndex first second)
  (inverse : ∀ a, L.deg (dualIndex a) = (L.deg a)⁻¹)

include compatible inverse in
private theorem signature_readings (word : List A) (a : Fin (word.length + 8) → Fin q)
    (support : L.coefficient (signature L colour first second word) a ≠ 0) :
    L.constraintReading a = readWord L colour word ∧
      L.constraintReading (a ∘ Fin.rev) = readWord L colour word.reverse := by
  obtain ⟨front, rear⟩ := mul_ne_zero_iff.mp ((signature_coefficient L colour first second word a) ▸ support)
  have head := wordTile_readings L colour word (a ∘ Fin.castAdd 8) front
  have tail := BlockSelector.selector_readings L dualIndex first second compatible inverse
    (a ∘ Fin.natAdd word.length) rear
  constructor
  · calc
      _ = L.constraintReading (a ∘ Fin.castAdd 8) * L.constraintReading (a ∘ Fin.natAdd word.length) := by
        unfold Lettering.constraintReading
        rw [List.ofFn_add, List.prod_append]
        rfl
      _ = _ := by rw [head.1, tail.1, mul_one]
  · have split : L.constraintReading (a ∘ Fin.rev) =
        L.constraintReading ((a ∘ Fin.natAdd word.length) ∘ Fin.rev) *
          L.constraintReading ((a ∘ Fin.castAdd 8) ∘ Fin.rev) := by
        unfold Lettering.constraintReading
        simp only [Function.comp_apply]
        rw [← reverseOfFnRev (fun i => L.deg (a i)), List.ofFn_add, List.reverse_append, List.prod_append,
          reverseOfFnRev, reverseOfFnRev]
        rfl
    rw [split, head.2, tail.2, one_mul]

private theorem reflected_reading (S : Signature Qbar q) (value : Γ)
    (reading : ∀ a : Fin S.arity → Fin q, L.coefficient S a ≠ 0 →
      L.constraintReading (a ∘ Fin.rev) = value)
    (a : Fin S.arity → Fin q) (nz : L.coefficient S.reflect a ≠ 0) : L.constraintReading a = value := by
  have support : L.coefficient S (a ∘ Fin.rev) ≠ 0 := fun hz => nz ((L.coefficient_reflect S a).trans hz)
  have twice : (a ∘ Fin.rev) ∘ Fin.rev = a := by
    funext i
    simp [Function.comp_def]
  exact (congrArg (L.constraintReading (n := S.arity)) twice).symm.trans (reading _ support)

include compatible inverse in
/-- The switch reads the test word and its reflected tensor reads the reversal. -/
theorem switch_and_mirror_readings (word : List A) :
    (∀ a : Fin (word.length + 8) → Fin q, L.coefficient (signature L colour first second word) a ≠ 0 →
      L.constraintReading a = readWord L colour word) ∧
    (∀ a : Fin (word.length + 8) → Fin q, L.coefficient (signature L colour first second word).reflect a ≠ 0 →
      L.constraintReading a = readWord L colour word.reverse) := by
  let S := signature L colour first second word
  have h (a : Fin (word.length + 8) → Fin q) (nz : L.coefficient S a ≠ 0) :
      L.constraintReading a = readWord L colour word ∧
        L.constraintReading (a ∘ Fin.rev) = readWord L colour word.reverse :=
    signature_readings L colour first second dualIndex compatible inverse word a nz
  exact ⟨fun a nz => (h a nz).1, reflected_reading L S _ fun a nz => (h a nz).2⟩

/-- The two orientations of each displayed relator read trivially. -/
theorem relator_orientations_read (dual : A → A)
    (dualDegree : ∀ a, L.deg (colour (dual a)) = (L.deg (colour a))⁻¹)
    (relators : List (List A)) (neutral : ∀ r ∈ relators, readWord L colour r = 1)
    (r : List A) (mem : r ∈ relatorOrientations dual relators) :
    readWord L colour r = 1 := by
  rcases List.mem_append.mp mem with h | h
  · exact neutral r h
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
    rw [read_inverseWord L colour dual dualDegree, neutral v hv, inv_one]

/-- Every configuration of an oriented relator tile reads the identity. -/
theorem relatorTile_readsTrivially (dual : A → A)
    (dualDegree : ∀ a, L.deg (colour (dual a)) = (L.deg (colour a))⁻¹)
    (relators : List (List A)) (neutral : ∀ r ∈ relators, readWord L colour r = 1)
    (r : List A) (mem : r ∈ relatorOrientations dual relators) :
    L.ConstraintReadsTrivially (L.tile (colour ∘ r.get)) := by
  intro a support
  exact (wordTile_readings L colour r a support).1.trans
    (relator_orientations_read L colour dual dualDegree relators neutral r mem)

private theorem lower_bound_of_same {H : Subgroup Γ} {f : Quasimorphism H} {μ : ℝ} {a b : Γ}
    (same : a = b) (bound : ∃ h : b ∈ H, μ ≤ f ⟨b, h⟩) : ∃ h : a ∈ H, μ ≤ f ⟨a, h⟩ := by
  subst a
  exact bound

include compatible inverse in
/-- Positive readings of the two words give the subgroup switch certificate for both marked labels. -/
theorem subgroup_readings (implicitEqualities : Bool) (dual : A → A)
    (dualDegree : ∀ a, L.deg (colour (dual a)) = (L.deg (colour a))⁻¹)
    (relators : List (List A)) (neutral : ∀ r ∈ relators, readWord L colour r = 1) (word : List A)
    (structural : ∀ k, 0 < k → (implicitEqualities = true ∨ k = 2) →
      L.ReadsTrivially (equality Qbar q k))
    (H : Subgroup Γ) (f : Quasimorphism H) (μ : ℝ)
    (front : ∃ h : readWord L colour word ∈ H, μ ≤ f ⟨_, h⟩)
    (rear : ∃ h : readWord L colour word.reverse ∈ H, μ ≤ f ⟨_, h⟩) :
    (palette L colour first second implicitEqualities dual relators word).SubgroupSwitchReadings L
      (prefixLabels 2) H f μ := by
  have readings := switch_and_mirror_readings L colour first second dualIndex compatible inverse word
  constructor
  · rw [palette_left]
    intro j
    let S := signature L colour first second word
    let bg := (relatorOrientations dual relators).map fun u => L.tile (colour ∘ u.get)
    change Fin (S :: S.reflect :: bg).length at j
    change if prefixLabels 2 j.val then
      L.ConstraintReadsAtLeastOn H f μ ((S :: S.reflect :: bg).get j) else
        L.ConstraintReadsTrivially ((S :: S.reflect :: bg).get j)
    refine Fin.cases ?_ (fun i => ?_) j
    · change L.ConstraintReadsAtLeastOn H f μ S
      intro a nz
      exact lower_bound_of_same (readings.1 a nz) front
    · refine Fin.cases ?_ (fun i => ?_) i
      · change L.ConstraintReadsAtLeastOn H f μ S.reflect
        intro a nz
        exact lower_bound_of_same (readings.2 a nz) rear
      · have outside : ¬ prefixLabels 2 i.succ.succ.val := by simp [prefixLabels]
        rw [ite_eq_right outside]
        change L.ConstraintReadsTrivially (bg.get i)
        obtain ⟨u, hu, same⟩ := List.mem_map.mp (List.get_mem bg i)
        rw [← same]
        exact relatorTile_readsTrivially L colour dual dualDegree relators neutral u hu
  · intro S mem
    cases implicitEqualities
    · change S ∈ [equality Qbar q 2] at mem
      obtain rfl := List.mem_singleton.mp mem
      exact structural 2 (by decide) (Or.inr rfl)
    · exact (List.not_mem_nil mem).elim
  · intro mode k positive
    cases implicitEqualities
    · cases mode
    · exact structural k positive (Or.inl rfl)

omit [Group Γ] in
/-- The only constraints after the two marked labels are exact tiles. -/
theorem tiledOutside (implicitEqualities : Bool) (dual : A → A)
    (relators : List (List A)) (word : List A) :
    L.TiledOutside (palette L colour first second implicitEqualities dual relators word) (prefixLabels 2) := by
  unfold Lettering.TiledOutside
  rw [palette_left]
  intro j
  let S := signature L colour first second word
  let bg := (relatorOrientations dual relators).map fun u => L.tile (colour ∘ u.get)
  change Fin (S :: S.reflect :: bg).length at j
  change ¬ prefixLabels 2 j.val → Nonempty (L.TileCertificate ((S :: S.reflect :: bg).get j))
  refine Fin.cases (fun h => (h rfl).elim) (fun i => ?_) j
  refine Fin.cases (fun h => (h rfl).elim) (fun i _ => ?_) i
  change Nonempty (L.TileCertificate (bg.get i))
  obtain ⟨u, _, same⟩ := List.mem_map.mp (List.get_mem bg i)
  rw [← same]
  exact ⟨L.tileCertificate (colour ∘ u.get)⟩

omit [Group Γ] in
/-- The switch bound and tameness imply vanishing, polynomial time, and finite type. -/
theorem easy_of_inert (implicitEqualities : Bool) (dual : A → A) (relators : List (List A))
    (word : List A) (inert : (palette L colour first second implicitEqualities dual relators word).Inert (prefixLabels 2))
    (tame : L.Tame (palette L colour first second implicitEqualities dual relators word)) :
    let p := palette L colour first second implicitEqualities dual relators word
    p.Vanishes 0 ∧ p.Vanishes 1 ∧ p.PolynomialTime ∧ p.FiniteType := by
  have tiles := tiledOutside L colour first second implicitEqualities dual relators word
  exact ⟨inert.vanishes 0 (by decide), inert.vanishes 1 (by decide),
    Palette.polynomialTime_of_inert_tiles _ L inert tiles, Palette.finiteType_of_inert L inert tiles tame⟩

/-- The two positive readings under a finite-index subgroup quasimorphism give the full easy side. -/
theorem easy_of_subgroup_readings (implicitEqualities : Bool) (dual : A → A) (relators : List (List A))
    (word : List A) {H : Subgroup Γ} [H.Normal] [H.FiniteIndex] {f : Quasimorphism H} {μ : ℝ}
    (readings : (palette L colour first second implicitEqualities dual relators word).SubgroupSwitchReadings L
      (prefixLabels 2) H f μ)
    (invariant : ∀ (t : Γ) (g : H),
      f ⟨t * g.val * t⁻¹, Subgroup.Normal.conj_mem inferInstance _ g.property t⟩ = f g)
    (homogeneous : Quasimorphism.Homogeneous f) (strict : f.defectBound < μ)
    (tame : L.Tame (palette L colour first second implicitEqualities dual relators word)) :
    let p := palette L colour first second implicitEqualities dual relators word
    p.Vanishes 0 ∧ p.Vanishes 1 ∧ p.PolynomialTime ∧ p.FiniteType :=
  easy_of_inert L colour first second implicitEqualities dual relators word
    (readings.inert invariant homogeneous strict) tame

end Undec.Network.MirrorSwitch
