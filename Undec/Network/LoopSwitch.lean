module

public import Undec.Network.StandardSwitch
public import Undec.Network.RankOneTensor
public import Undec.Network.Reflection.TileAlgorithm
public import Undec.Network.EqualitySelectorHard
public import Undec.Network.BinaryWireCaps
public import Undec.Medial.InverseWireCorollary

/-! Shared coding and reading lemmas for the original switches with loop payloads. -/

@[expose] public section

namespace Undec.Network.LoopSwitch

open Caps (tiledSwitch)
open TileAlgorithm (firstLabel)
open EqualitySelectorClosure (payload table_payload)
open scoped BigOperators Matrix

variable {q : ℕ} {Γ A : Type}

/-- The number of smoothings supported by an entry of the ordinary equality loop. -/
def smoothingCount (x : Fin 4 → Fin q) : Fin 3 :=
  ⟨(if x 0 = x 3 ∧ x 1 = x 2 then 1 else 0) + (if x 0 = x 1 ∧ x 2 = x 3 then 1 else 0), by
    split_ifs <;> decide⟩

theorem smoothingCount_value (K : Type) [Semiring K] (x : Fin 4 → Fin q) :
    ((smoothingCount x).val : K) = (payload K q).table x := by
  rw [table_payload]
  simp only [smoothingCount, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

/-- A supported configuration of a word tile followed by a neutral payload reads the word. -/
theorem tiledSwitch_reading [Group Γ] (L : Lettering q Γ) (colour : A → Fin q)
    (word : List A) (F : Signature Qbar q) (neutral : L.ConstraintReadsTrivially F)
    (a : Fin (word.length + F.arity) → Fin q)
    (supported : L.coefficient (tiledSwitch L colour word F.table) a ≠ 0) :
    L.constraintReading a = (word.map (L.deg ∘ colour)).prod := by
  let front := a ∘ Fin.castAdd F.arity
  let rear := a ∘ Fin.natAdd word.length
  let factors (i : Fin word.length) := L.letter (colour (word.get i))
  have formula : L.coefficient (tiledSwitch L colour word F.table) a =
      L.coefficient (Signature.rankOneTensorProduct 1 factors F) a := by
    unfold Lettering.coefficient Signature.onLetters
    refine Finset.sum_congr rfl fun x _ => ?_
    change _ = ((1 * ∏ i, factors i (x (Fin.castAdd F.arity i))) * F.table (x ∘ Fin.natAdd word.length)) * _
    rw [one_mul]
    rfl
  have append : Fin.append front rear = a := Fin.append_castAdd_natAdd
  have coefficients := L.coefficient_rankOneTensorProduct 1 factors F front rear
  rw [append, one_mul] at coefficients
  obtain ⟨headSupport, tailSupport⟩ := mul_ne_zero_iff.mp (coefficients ▸ (formula ▸ supported))
  have fixed : front = colour ∘ word.get := by
    funext i
    by_contra different
    change front i ≠ colour (word.get i) at different
    have entry := Finset.prod_ne_zero_iff.mp headSupport i (Finset.mem_univ i)
    apply entry
    rw [show factors i = L.basis (colour (word.get i)) from (L.basis_apply _).symm,
      Module.Basis.repr_self_apply, ite_eq_right (Ne.symm different)]
  change (List.ofFn (L.deg ∘ a)).prod = _
  rw [List.ofFn_add, List.prod_append]
  change (List.ofFn (L.deg ∘ front)).prod * L.constraintReading rear = _
  rw [neutral rear tailSupport, mul_one, fixed]
  change (List.ofFn ((L.deg ∘ colour) ∘ word.get)).prod = _
  rw [← List.map_ofFn, List.ofFn_get]

/-- A literal word followed by a fixed table indexed in an expanded entry list. -/
theorem decode_standard_switch (s : Setting) [NeZero s.domain] (degree : Fin s.domain → Γ)
    (zero : s.entries.getD 0 0 = 0) (k : ℕ) (index : (Fin (k + 1) → Fin s.domain) → ℕ)
    (F : (Fin (k + 1) → Fin s.domain) → Qbar) (entries : ∀ x, s.entries.getD (index x) 0 = F x)
    (word : List (Fin s.domain)) :
    s.tensor (BooleanTensors.indexedSwitchCode s.domain k index word) =
      tiledSwitch (Lettering.standard s.domain degree) id word F := by
  rw [BooleanTensors.decode_indexedSwitchCode]
  apply congrArg (Signature.mk (word.length + (k + 1)))
  funext state
  let front := state ∘ Fin.castAdd (k + 1)
  let rear := state ∘ Fin.natAdd word.length
  have tile : ((Lettering.standard s.domain degree).tile word.get).table front =
      if List.ofFn front = word then 1 else 0 := by
    have tables : (BooleanTensors.tensor Qbar (BooleanTensors.wordGate word)).table =
        ((Lettering.standard s.domain degree).tile word.get).table :=
      eq_of_heq (Signature.mk.inj (Lettering.standard_wordTile degree word)).2
    simpa [BooleanTensors.tensor, BooleanTensors.wordGate] using (congrFun tables front).symm
  change (if List.ofFn front = word then s.entries.getD (index rear) 0 else s.entries.getD 0 0) =
    ((Lettering.standard s.domain degree).tile word.get).table front * F rear
  rw [tile, entries, zero]
  split_ifs <;> simp

/-- Replace the first constraint of a subgroup switch while keeping its background reading proof. -/
theorem subgroupReadings_replaceFirst [Group Γ] {old new : Signature Qbar q}
    {left right : List (Signature Qbar q)} {mode : Bool} {L : Lettering q Γ} {H : Subgroup Γ}
    {f : Quasimorphism H} {μ : ℝ}
    (reading : (⟨old :: left, right, mode⟩ : Palette Qbar q).SubgroupSwitchReadings L firstLabel H f μ)
    (front : L.ConstraintReadsAtLeastOn H f μ new) :
    (⟨new :: left, right, mode⟩ : Palette Qbar q).SubgroupSwitchReadings L firstLabel H f μ := by
  refine ⟨?_, reading.structural, reading.equalities⟩
  intro j
  refine Fin.cases ?_ (fun i => ?_) j
  · exact front
  · exact reading.constraint i.succ

/-- Replace the first whole-group switch and obtain the resulting inertness certificate. -/
theorem inert_replaceFirst [Group Γ] {old new : Signature Qbar q} {left right : List (Signature Qbar q)}
    {mode : Bool} {L : Lettering q Γ} {f : Quasimorphism Γ} {μ : ℝ}
    (reading : (⟨old :: left, right, mode⟩ : Palette Qbar q).SwitchReadings L 0 f μ)
    (front : L.ConstraintReadsAtLeast f μ new) (hf : Quasimorphism.Homogeneous f)
    (strict : f.defectBound < μ) : (⟨new :: left, right, mode⟩ : Palette Qbar q).Inert firstLabel := by
  refine Palette.inert_of_readings (L := L) (f := f) ?_ reading.structural reading.equalities hf strict
  intro j
  refine Fin.cases ?_ (fun i => ?_) j
  · exact front
  · exact reading.background i.succ (Nat.succ_ne_zero _)

/-- Label zero in the listed binary equality palette is the equality wire. -/
theorem binaryEquality_wire (left : List (Signature Qbar q)) {e : ℕ} (r : Row e)
    (label : r.label = 0) (arity : r.ports.length = 2) :
    r.ValidStructural (binaryEqualityPalette left) ∧
      r.structuralTensor (binaryEqualityPalette left) = equality Qbar q 2 := by
  let p := binaryEqualityPalette left
  have listed : r.label < p.right.length := by change r.label < 1; omega
  have atWire : p.right.get ⟨r.label, listed⟩ = equality Qbar q 2 := by
    have lookup : p.right[r.label]? = some (equality Qbar q 2) := by rw [label]; rfl
    exact Option.some.inj ((List.getElem?_eq_getElem listed).symm.trans lookup)
  exact ⟨Or.inl ⟨listed, arity.trans (congrArg Signature.arity atWire).symm⟩,
    (r.structuralTensor_eq_listed p listed).trans
      ((r.listedTensor_eq p.right listed (arity.trans (congrArg Signature.arity atWire).symm)).trans atWire)⟩

/-- A marked loop cap gives all hard-side consequences for ordinary planar Holant. -/
theorem binaryEquality_hard (two : 2 ≤ q) {left : List (Signature Qbar q)} {c : Code} {factor : Qbar}
    (nonzero : factor ≠ 0) (present : c.Contains 0)
    (cap : c.Realizes (binaryEqualityPalette left) (fun a => factor * (payload Qbar q).table a)) :
    ¬ (binaryEqualityPalette left).Vanishes 0 ∧ (binaryEqualityPalette left).SharpPHard ∧
      ¬ (binaryEqualityPalette left).FiniteType := by
  let p := binaryEqualityPalette left
  let j : Fin p.right.length := ⟨0, Nat.succ_pos _⟩
  let B : Matrix (Fin q) (Fin q) Qbar := 1
  classical
  have wire : p.right.get j = Medial.matrixWire B := by
    change equality Qbar q 2 = Medial.matrixWire B
    apply congrArg (Signature.mk 2)
    funext x
    change (if ∀ i j, x i = x j then 1 else 0) = B (x 0) (x 1)
    simp [B, Matrix.one_apply, Fin.forall_fin_two, eq_comm]
  have payloadEq : Medial.inverseLoopTensor B = payload Qbar q := by
    have entries : (1 : Matrix (Fin q) (Fin q) Qbar) = fun i j => if i = j then 1 else 0 := by
      ext i j
      exact Matrix.one_apply
    unfold Medial.inverseLoopTensor EqualitySelectorClosure.payload
    rw [show B⁻¹ = 1 from Matrix.inv_eq_right_inv (by simp [B]), entries]
  have tables : (Medial.inverseLoopTensor B).table = (payload Qbar q).table :=
    eq_of_heq (Signature.mk.inj payloadEq).2
  have realize : c.Realizes p (fun a => factor * (Medial.inverseLoopTensor B).table a) := by
    exact cap.congr fun a => congrArg (factor * ·) (congrFun tables a).symm
  obtain ⟨closed, kept, value, hard, infinite⟩ := Medial.inverseWire_cap_results two rfl B
    (Matrix.transpose_one) (by simp [B]) j wire nonzero realize
  refine ⟨fun vanish => value (vanish _ closed ?_), hard, infinite⟩
  obtain ⟨r, hr, label⟩ := present
  exact ⟨r, kept.symm ▸ hr, label⟩

end Undec.Network.LoopSwitch
