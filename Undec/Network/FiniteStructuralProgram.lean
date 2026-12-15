module

public import Undec.Network.TilePrograms
public import Undec.Network.StandardSwitch

/-! The structural evaluator for a finite side with the standard lettering. -/

@[expose] public section

namespace Undec.TileAlgorithm.FiniteStructural

open Undec.Core.Holant
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Bridge.ClosedPortTableUniform
open TileRouting

set_option allowUnsafeReducibility true in
attribute [local reducible] Presentation.toHolant

noncomputable section

variable {q : ℕ} (P : Presentation q)

private abbrev Entry := Σ i : Fin P.palette.right.length, Fin (P.palette.right.get i).arity → Fin q

private def key (entry : Entry P) : FlatRow := (entry.1.val, List.ofFn fun j => (entry.2 j).val)

private theorem key_injective : Function.Injective (key P) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ h
  have label : i = j := Fin.ext (congrArg Prod.fst h)
  subst j
  have words : List.ofFn (fun k => (a k).val) = List.ofFn (fun k => (b k).val) := congrArg Prod.snd h
  have letters : a = b := funext fun k => Fin.ext (congrFun (List.ofFn_inj.mp words) k)
  subst b
  rfl

private def value (entry : Entry P) : P.K := (P.palette.right.get entry.1).table entry.2

/-- A fixed vocabulary for every listed structural tensor and the two
literal values used on the constraint side. -/
@[no_expose]
def weights : Finset P.K := by
  classical
  exact insert 0 (insert 1 ((Finset.univ : Finset (Entry P)).image (value P)))

theorem zero_mem : (0 : P.K) ∈ weights P := by classical simp [weights]

theorem one_mem : (1 : P.K) ∈ weights P := by classical simp [weights]

private abbrev Weight := Bridge.FiniteWeight P.toHolant (weights P)

private def entryWeight (entry : Entry P) : Weight P :=
  ⟨value P entry, by classical simp [weights]⟩

private def entries : List (Entry P) := (Finset.univ : Finset (Entry P)).toList

private def lookupEncoding : BitEncoding (List FlatRow × List (Weight P)) :=
  prodBitEncoding (listBitEncoding flatRowEncoding)
    (listBitEncoding (Bridge.finiteWeightEncoding P.toHolant (weights P)))

/-- Lookup by the entire record of the label and the ordered letter word. -/
@[no_expose]
def program : Program FlatRow (Bridge.FiniteWeight P.toHolant (weights P))
    flatRowEncoding (Bridge.finiteWeightEncoding P.toHolant (weights P)) :=
  (firstValueForKey flatRowEncoding (Bridge.finiteWeightEncoding P.toHolant (weights P)) ⟨0, zero_mem P⟩).comp
    ((Program.identity flatRowEncoding).fanout (constant flatRowEncoding (lookupEncoding P)
      ((entries P).map (key P), (entries P).map (entryWeight P))))

private theorem program_run_key (entry : Entry P) : (program P).run (key P entry) = entryWeight P entry := by
  let list := entries P
  have hmem : entry ∈ list := by simp [list, entries]
  let query := key P entry
  let i := (list.map (key P)).idxOf query
  have isKey : query ∈ list.map (key P) := List.mem_map_of_mem hmem
  have bound : i < (list.map (key P)).length := List.idxOf_lt_length_iff.mpr isKey
  have boundEntries : i < list.length := by simpa using bound
  have found : list[i] = entry := (key_injective P) (by
    calc
      key P list[i] = (list.map (key P))[i]'bound := by rw [List.getElem_map]
      _ = query := List.getElem_idxOf bound)
  change ((list.map (entryWeight P))[i]?.getD ⟨0, zero_mem P⟩) = _
  rw [List.getElem?_eq_getElem (by simpa using boundEntries), Option.getD_some, List.getElem_map, found]

set_option maxHeartbeats 500000 in
/-- The program implements the value on standard letters at every legal
structural vertex. -/
theorem correct {Γ : Type} (degree : Fin q → Γ) (finite : P.palette.equalities = false)
    (e : ℕ) (r : Row e) (legal : r.ValidStructural P.denotation) (a : Fin e → Fin q) :
    P.intoQbar ((program P).run (r.label, r.ports.map fun i => (a i).val)).val =
      (r.structuralTensor P.denotation).onLetters (fun i => (Lettering.standard q degree).letter (r.onPorts a i)) := by
  have valid : r.ValidStructural P.palette := (Row.validStructural_map_iff P.intoQbar P.palette r).mp legal
  obtain ⟨label, arity⟩ : r.Valid P.palette.right := by simpa [Row.ValidStructural, finite] using valid
  let j : Fin P.palette.right.length := ⟨r.label, label⟩
  let tuple : Fin (P.palette.right.get j).arity → Fin q := fun i => r.onPorts a (i.cast arity.symm)
  let entry : Entry P := ⟨j, tuple⟩
  have query : key P entry = (r.label, r.ports.map fun i => (a i).val) := by
    change (r.label, List.ofFn (fun i => (tuple i).val)) = (r.label, r.ports.map fun i => (a i).val)
    apply congrArg (Prod.mk r.label)
    apply List.ext_getElem
    · simpa using arity.symm
    · intro i hi hj
      simp [tuple, Row.onPorts]
  rw [← query, program_run_key]
  have raw : value P entry = structuralValue P.palette a r := by
    unfold structuralValue
    rw [ite_eq_right (by simp [finite])]
    unfold rowValue
    rw [dite_eq_left label, dite_eq_left arity]
    rfl
  calc
    _ = P.intoQbar (structuralValue P.palette a r) := congrArg P.intoQbar raw
    _ = structuralValue P.denotation a r := (structuralValue_map P.intoQbar P.palette a r).symm
    _ = _ := ((Lettering.standard_onLetters degree (r.structuralTensor P.denotation) (r.onPorts a)).trans
      (r.structuralTensor_onPorts P.denotation a)).symm

end

end Undec.TileAlgorithm.FiniteStructural
