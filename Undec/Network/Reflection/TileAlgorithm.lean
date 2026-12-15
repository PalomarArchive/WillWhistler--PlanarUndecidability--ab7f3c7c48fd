module

public import Undec.Network.TilePrograms

/-! Tile certificates and a costed evaluator for a palette with a prefix of switches. -/

@[expose] public section

namespace Undec.TileAlgorithm

open Undec.Core.Holant
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Bridge.ClosedPortTableUniform

noncomputable section

/-- Select the initial labels reserved for switches and their reflected tensors. -/
def prefixLabels (length label : ℕ) : Bool := decide (label < length)

variable {q : ℕ} {Γ : Type} {P : Presentation q} {L : Lettering q Γ}
  (switches : List (Signature Qbar q)) (words : List (List (Fin q)))
  (left : P.denotation.left = switches ++ words.map (fun w => L.tile w.get))

include left in
private theorem prefixTileLabel (j : Fin P.denotation.left.length)
    (outside : ¬prefixLabels switches.length j.val) :
    ∃ i : Fin words.length, j.val - switches.length = i.val ∧
      P.denotation.left.get j = L.tile (words.get i).get := by
  have hlo : switches.length ≤ j.val :=
    Nat.le_of_not_gt fun h => outside (decide_eq_true h)
  have hlen : P.denotation.left.length = switches.length + words.length :=
    (congrArg List.length left).trans (by simp)
  let i : Fin words.length := ⟨j.val - switches.length, by omega⟩
  refine ⟨i, rfl, Option.some_injective _ ?_⟩
  calc
    some (P.denotation.left.get j) = P.denotation.left[j.val]? :=
      (List.getElem?_eq_getElem j.isLt).symm
    _ = (switches ++ words.map (fun w => L.tile w.get))[j.val]? :=
      congrArg (fun signatures : List (Signature Qbar q) => signatures[j.val]?) left
    _ = some (L.tile (words.get i).get) := by
      rw [List.getElem?_append_right hlo]
      simp only [← show i.val = j.val - switches.length from rfl,
        List.getElem?_map, List.getElem?_eq_getElem i.isLt, Option.map_some,
        List.get_eq_getElem]

include left in
/-- Every constraint after the switch prefix has an exact tile certificate. -/
theorem tiledOutside_prefix : L.TiledOutside P.denotation (prefixLabels switches.length) := by
  intro j hj
  obtain ⟨i, _, atLabel⟩ := prefixTileLabel switches words left j hj
  rw [atLabel]
  exact ⟨L.tileCertificate (words.get i).get⟩

/-- Assign zero to the switch prefix and unit weight to each remaining constraint tile. -/
def unitBackground_prefix (weights : Finset P.K)
    (zero : (0 : P.K) ∈ weights) (one : (1 : P.K) ∈ weights)
    (right : Program FlatRow (Bridge.FiniteWeight P.toHolant weights)
      flatRowEncoding (Bridge.finiteWeightEncoding P.toHolant weights))
    (right_correct : ∀ (e : ℕ) (r : Row e), r.ValidStructural P.denotation →
      ∀ a : Fin e → Fin q,
        P.intoQbar (right.run (r.label, r.ports.map fun j => (a j).val)).val =
          (r.structuralTensor P.denotation).onLetters (fun j => L.letter (r.onPorts a j))) :
    Data P L (prefixLabels switches.length) where
  weights := weights
  zero_mem := zero
  words := List.replicate switches.length [] ++ words.map (List.map Fin.val)
  scalars := List.replicate switches.length ⟨0, zero⟩ ++ words.map (fun _ => ⟨1, one⟩)
  right := right
  switch_zero := by
    intro i chosen
    have hi : i < switches.length := of_decide_eq_true chosen
    rw [List.getElem?_append_left (by simpa using hi), List.getElem?_replicate_of_lt hi]
    rfl
  tile := by
    intro j hj
    obtain ⟨i, index, atLabel⟩ := prefixTileLabel switches words left j hj
    let word := words.get i
    have hi : switches.length ≤ j.val := Nat.le_of_not_gt fun h => hj (decide_eq_true h)
    let zeroWeight : Bridge.FiniteWeight P.toHolant weights := ⟨0, zero⟩
    let oneWeight : Bridge.FiniteWeight P.toHolant weights := ⟨1, one⟩
    let same (S : Signature Qbar q) : Prop := ∃ cert : L.TileCertificate S,
      ((List.replicate switches.length [] ++ words.map (List.map Fin.val))[j.val]?).getD [] =
        List.ofFn (fun l => (cert.letters l).val) ∧
      P.intoQbar (((List.replicate switches.length zeroWeight ++
        words.map (fun _ => oneWeight))[j.val]?).getD zeroWeight).val = cert.scalar
    change same (P.denotation.left.get j)
    rw [atLabel]
    refine ⟨L.tileCertificate word.get, ?_, ?_⟩
    · rw [List.getElem?_append_right (by simpa using hi)]
      simp only [List.length_replicate, index, List.getElem?_map, List.getElem?_eq_getElem i.isLt,
        Option.map_some, Option.getD_some, Lettering.tileCertificate]
      change word.map Fin.val = List.ofFn (Fin.val ∘ word.get)
      rw [← List.map_ofFn, List.ofFn_get]
    · rw [List.getElem?_append_right (by simpa using hi)]
      simp [index, i.isLt, oneWeight, Lettering.tileCertificate]
      exact map_one P.intoQbar
  right_correct := right_correct

end

end Undec.TileAlgorithm

namespace Undec.Palette

/-- Whole-group readings for several labels give the same vanishing and boundary bound. -/
theorem inert_of_readings {q : ℕ} {Γ : Type} [Group Γ] {p : Palette Qbar q}
    {L : Lettering q Γ} {selected : ℕ → Bool} {f : Quasimorphism Γ} {μ : ℝ}
    (constraint : ∀ j : Fin p.left.length,
      if selected j.val then L.ConstraintReadsAtLeast f μ (p.left.get j)
      else L.ConstraintReadsTrivially (p.left.get j))
    (structural : ∀ S ∈ p.right, L.ReadsTrivially S)
    (equalities : p.equalities = true → ∀ k : ℕ, 0 < k → L.ReadsTrivially (equality Qbar q k))
    (hf : Quasimorphism.Homogeneous f) (strict : f.defectBound < μ) : p.Inert selected := by
  let count : Quasimorphism (⊤ : Subgroup Γ) :=
    ⟨fun x => f x.val, f.defectBound, f.defectBound_nonneg,
      fun x y => f.defect_le x.val y.val⟩
  have readings : p.SubgroupSwitchReadings L selected ⊤ count μ := by
    refine ⟨?_, structural, equalities⟩
    intro j
    have h := constraint j
    by_cases active : selected j.val
    · rw [ite_eq_left active] at h ⊢
      exact fun a support => ⟨Subgroup.mem_top _, h a support⟩
    · rw [ite_eq_right active] at h ⊢
      exact h
  exact readings.inert (fun t g => f.map_conj hf g.val t) (fun x k => hf x.val k) strict

end Undec.Palette
