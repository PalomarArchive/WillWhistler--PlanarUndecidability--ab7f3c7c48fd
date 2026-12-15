module

public import Undec.Network.Reflection.FivePalettes
public import Undec.Network.Reflection.TileAlgorithm
public import Undec.Network.FiveValueSwitchReadings
public import Undec.Network.FourierTileProgram
public import Undec.Network.FiniteType
public import Undec.Network.PresentationAlgorithms

/-! The switch lemma and the exact evaluator for reflected five-value palettes. -/

@[expose] public section

namespace Undec.Reflection.FiveValues

open TileAlgorithm (prefixLabels)
open Undec.FiveValues (activeLetter inverseString)

variable {Γ : Type} [Group Γ] (A : Undec.FiveValues.Alphabet Γ) (ω : Qbar) (hω : IsPrimitiveRoot ω 3)
  (caps : List (List (Fin 3))) (nonempty : ∀ word ∈ caps, word ≠ [])

local notation "L" => A.lettering ω hω

private theorem oriented_readings (neutral : ∀ word ∈ caps, A.read word = 1)
    (reverse_neutral : ∀ word ∈ caps, A.read word.reverse = 1)
    {word : List (Fin 3)} (h : word ∈ orientedWords caps) : A.read word = 1 ∧ A.read word.reverse = 1 := by
  obtain ⟨cap, hcap, orientations⟩ := List.mem_flatMap.mp h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at orientations
  rcases orientations with rfl | rfl
  · exact ⟨neutral _ hcap, reverse_neutral _ hcap⟩
  · have swap : (inverseString cap).reverse = inverseString cap.reverse := by simp [inverseString]
    exact ⟨by rw [A.read_inverseString, neutral cap hcap, inv_one],
      by rw [swap, A.read_inverseString, reverse_neutral cap hcap, inv_one]⟩

private theorem background_reading (neutral : ∀ word ∈ caps, A.read word = 1)
    (reverse_neutral : ∀ word ∈ caps, A.read word.reverse = 1)
    {word : List (Fin 3)} (h : word ∈ backgroundWords caps) : A.read word = 1 := by
  rcases List.mem_append.mp h with h | h
  · exact (oriented_readings A caps neutral reverse_neutral h).1
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h
    exact (oriented_readings A caps neutral reverse_neutral hu).2

private theorem tile_reading (word : List (Fin 3)) (neutral : A.read word = 1) :
    (L).ConstraintReadsTrivially (A.wordTile ω hω word) := by
  intro a support
  change Fin word.length → Fin 5 at a
  have hcoef := (L).coefficient_tile (fun j => activeLetter (word.get j)) a
  have same : (fun j => activeLetter (word.get j)) = a := by
    by_contra h
    exact support (hcoef.trans (ite_eq_right h))
  change (L).constraintReading (n := word.length) a = 1
  rw [← same, A.reading_activeString ω hω, neutral]

include nonempty in
/-- The tests in both orientations count positively and all background vertices read trivially. -/
theorem family_switchReadings (word : List (Fin 3)) (H : Subgroup Γ) (f : Quasimorphism H) (μ : ℝ)
    (neutral : ∀ word ∈ caps, A.read word = 1) (reverse_neutral : ∀ word ∈ caps, A.read word.reverse = 1)
    (forward : ∃ h : A.read word ∈ H, μ ≤ f ⟨A.read word, h⟩)
    (backward : ∃ h : A.read word.reverse ∈ H, μ ≤ f ⟨A.read word.reverse, h⟩) :
    (family ω caps word).SubgroupSwitchReadings L (prefixLabels 2) H f μ := by
  let S := A.tileSelector ω hω word
  let accepted (g : Γ) : Prop := ∃ h : g ∈ H, μ ≤ f ⟨g, h⟩
  have positive : (L).ConstraintReadsAtLeastOn H f μ S := by
    intro a support
    have reading := (A.tileSelector_readings ω hω word a support).1
    exact (congrArg accepted reading).mpr forward
  have positiveMirror : (L).ConstraintReadsAtLeastOn H f μ S.reflect := by
    intro a support
    change Fin (word.length + 8) → Fin 5 at a
    have support' := ((L).coefficient_reflect S a) ▸ support
    have reading := (A.tileSelector_readings ω hω word (a ∘ Fin.rev) support').2
    have cancel : (a ∘ Fin.rev) ∘ Fin.rev = a := funext fun j => congrArg a (Fin.rev_rev j)
    have precise := (congrArg (fun v : Fin (word.length + 8) → Fin 5 =>
      (L).constraintReading v) cancel).symm.trans reading
    exact (congrArg accepted precise).mpr backward
  constructor
  · rw [family_left A ω hω caps nonempty]
    intro j
    refine Fin.cases positive (fun k => Fin.cases positiveMirror (fun l => ?_) k) j
    have outside : ¬prefixLabels 2 l.succ.succ.val := by simp [prefixLabels]
    rw [ite_eq_right outside]
    change (L).ConstraintReadsTrivially (((backgroundWords caps).map (A.wordTile ω hω)).get l)
    obtain ⟨tile, htile, ht⟩ := List.mem_map.mp (List.get_mem _ l)
    rw [← ht]
    exact tile_reading A ω hω tile (background_reading A caps neutral reverse_neutral htile)
  · intro s hs
    rw [family_right] at hs
    exact (List.not_mem_nil hs).elim
  · intro _ k hk
    exact A.lettering_grades ω hω k hk

include hω nonempty in
/-- Both switch labels are inert under the finite-index quasimorphism hypotheses. -/
theorem family_inert (word : List (Fin 3)) (H : Subgroup Γ) [H.Normal] [H.FiniteIndex]
    (f : Quasimorphism H) (μ : ℝ)
    (neutral : ∀ word ∈ caps, A.read word = 1) (reverse_neutral : ∀ word ∈ caps, A.read word.reverse = 1)
    (forward : ∃ h : A.read word ∈ H, μ ≤ f ⟨A.read word, h⟩)
    (backward : ∃ h : A.read word.reverse ∈ H, μ ≤ f ⟨A.read word.reverse, h⟩)
    (invariant : ∀ (t : Γ) (g : H),
      f ⟨t * g.val * t⁻¹, Subgroup.Normal.conj_mem inferInstance _ g.property t⟩ = f g)
    (homogeneous : Quasimorphism.Homogeneous f) (strict : f.defectBound < μ) :
    (family ω caps word).Inert (prefixLabels 2) :=
  (family_switchReadings A ω hω caps nonempty word H f μ neutral reverse_neutral forward backward).inert
    invariant homogeneous strict

include A hω nonempty in
/-- Inertness gives vanishing, polynomial time in every exact presentation, and finite type. -/
theorem family_easy (word : List (Fin 3)) (inert : (family ω caps word).Inert (prefixLabels 2)) :
    (family ω caps word).Vanishes 0 ∧ (family ω caps word).Vanishes 1 ∧
    (family ω caps word).PolynomialTime ∧ (family ω caps word).FiniteType := by
  let Q := familyPresentation ω hω caps word
  let S := A.tileSelector ω hω word
  let switches := [S, S.reflect]
  let words := tileWords caps
  have denotes : Q.denotation = family ω caps word := familyPresentation_denotation ω hω caps word
  have left : Q.denotation.left = switches ++ words.map (fun word => (L).tile word.get) :=
    (congrArg Palette.left denotes).trans (family_left_tiles A ω hω caps nonempty word)
  have right : Q.denotation.right = [] := (congrArg Palette.right denotes).trans (family_right ω caps word)
  have correct := Undec.FiveValues.structuralProgram_correct Q ω hω
    (Fourier.cyclicDegree _ A.square) (Fourier.cyclicDegree _ A.cube) right
  let data := TileAlgorithm.unitBackground_prefix switches words left (Undec.FiveValues.structuralWeights Q)
    (Undec.FiveValues.structuralWeights_zero Q) (Undec.FiveValues.structuralWeights_one Q)
    (Undec.FiveValues.structuralProgram Q) correct
  refine ⟨inert.vanishes 0 (by decide), inert.vanishes 1 (by decide), ?_, ?_⟩
  · rw [← denotes]
    exact Q.polynomialTime_iff.mpr (data.hasPolynomialTimeAlgorithm (denotes.symm ▸ inert))
  · have tiles : (L).TiledOutside (family ω caps word) (prefixLabels 2) :=
      denotes ▸ TileAlgorithm.tiledOutside_prefix switches words left
    have tame : (L).Tame (family ω caps word) :=
      Fourier.lettering_tame (-1) ω (IsPrimitiveRoot.neg_one 0 (by decide)) hω
        (Fourier.cyclicDegree _ A.square) (Fourier.cyclicDegree _ A.cube) _
        (family_right ω caps word) (family_equalities ω caps word)
    exact (family ω caps word).finiteType_of_inert L inert tiles tame

end Undec.Reflection.FiveValues
