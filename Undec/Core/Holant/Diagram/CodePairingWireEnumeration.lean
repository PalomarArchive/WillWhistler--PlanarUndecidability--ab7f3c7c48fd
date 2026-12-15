module

public import Undec.Core.Holant.Diagram.Code
public import Mathlib.Data.List.NodupEquivFin

/-!
# Canonical wires of a numeric shape code

Each nonfixed pairing orbit has two flags. The lower numbered flag
is its representative. Filtering the finite flag range in its
existing order gives a code-only ordered wire table. These are
physical paired-flag wires; explicit free circles have no flags and
must be excluded separately when a closed numeric code is used as a
mixed-network input.
-/

@[expose] public section

namespace Undec.Core.Holant.Diagram.ShapeCode

/-- The lower numbered flag of a pairing orbit. -/
def pairingWireRepresentative (code : ShapeCode)
    (flag : Fin code.flagCount) : Fin code.flagCount :=
  if flag.val < (code.pairing flag).val then flag else code.pairing flag

/-- Canonical wire names in ascending representative-flag order. -/
def pairingWireList (code : ShapeCode) : List (Fin code.flagCount) :=
  (List.finRange code.flagCount).filter
    (fun flag => flag.val < (code.pairing flag).val)

theorem pairingWireRepresentative_mem
    (code : ShapeCode) (hwell : code.WellFormed)
    (flag : Fin code.flagCount) :
    code.pairingWireRepresentative flag ∈ code.pairingWireList := by
  have hneq : flag.val ≠ (code.pairing flag).val := by
    intro heq
    exact hwell.pairing_fixedPointFree flag (Fin.ext heq.symm)
  by_cases hlt : flag.val < (code.pairing flag).val
  · simp only [pairingWireRepresentative, ite_eq_left hlt,
      pairingWireList]
    rw [List.mem_filter]
    exact ⟨List.mem_finRange flag, by simp [hlt]⟩
  · have hrev : (code.pairing flag).val < flag.val := by omega
    have hinv : code.pairing (code.pairing flag) = flag :=
      hwell.pairing_involutive flag
    simp only [pairingWireRepresentative, ite_eq_right hlt,
      pairingWireList]
    rw [List.mem_filter]
    refine ⟨List.mem_finRange _, ?_⟩
    simp [hinv, hrev]

/-- Both flags of one wire select the same canonical representative. -/
theorem pairingWireRepresentative_pairing
    (code : ShapeCode) (hwell : code.WellFormed)
    (flag : Fin code.flagCount) :
    code.pairingWireRepresentative (code.pairing flag) =
      code.pairingWireRepresentative flag := by
  have hneq : flag.val ≠ (code.pairing flag).val := by
    intro heq
    exact hwell.pairing_fixedPointFree flag (Fin.ext heq.symm)
  have hinv : code.pairing (code.pairing flag) = flag :=
    hwell.pairing_involutive flag
  by_cases hlt : flag.val < (code.pairing flag).val
  · have hnot : ¬ (code.pairing flag).val < flag.val := by omega
    simp [pairingWireRepresentative, hlt, hinv, hnot]
  · have hrev : (code.pairing flag).val < flag.val := by omega
    simp [pairingWireRepresentative, hlt, hinv, hrev]

/-- The finite table contains no duplicate representative flags. -/
theorem pairingWireList_nodup (code : ShapeCode) :
    code.pairingWireList.Nodup := by
  exact (List.nodup_finRange code.flagCount).filter _

/-- A code-only numeric wire name for any physical flag. -/
def pairingWireIndex (code : ShapeCode) (hwell : code.WellFormed)
    (flag : Fin code.flagCount) : Fin code.pairingWireList.length :=
  ⟨code.pairingWireList.idxOf (code.pairingWireRepresentative flag),
    List.idxOf_lt_length_of_mem
      (code.pairingWireRepresentative_mem hwell flag)⟩

/-- Read the representative flag of one canonical wire name. -/
def pairingWireFlag (code : ShapeCode)
    (wire : Fin code.pairingWireList.length) : Fin code.flagCount :=
  code.pairingWireList.get wire

/-- Looking up a flag's canonical wire recovers the lower of its two
paired flags. -/
theorem pairingWireFlag_index
    (code : ShapeCode) (hwell : code.WellFormed)
    (flag : Fin code.flagCount) :
    code.pairingWireFlag (code.pairingWireIndex hwell flag) =
      code.pairingWireRepresentative flag := by
  exact List.idxOf_get
    (List.idxOf_lt_length_of_mem
      (code.pairingWireRepresentative_mem hwell flag))

/-- Every listed wire flag is already the lower member of its pair. -/
theorem pairingWireRepresentative_wireFlag
    (code : ShapeCode)
    (wire : Fin code.pairingWireList.length) :
    code.pairingWireRepresentative (code.pairingWireFlag wire) =
      code.pairingWireFlag wire := by
  have hmem : code.pairingWireFlag wire ∈ code.pairingWireList :=
    List.get_mem _ _
  simp only [pairingWireList, List.mem_filter] at hmem
  have hlt : (code.pairingWireFlag wire).val <
      (code.pairing (code.pairingWireFlag wire)).val := by
    exact of_decide_eq_true hmem.2
  simp [pairingWireRepresentative, hlt]

/-- A canonical wire name round-trips through its listed flag. -/
theorem pairingWireIndex_flag
    (code : ShapeCode) (hwell : code.WellFormed)
    (wire : Fin code.pairingWireList.length) :
    code.pairingWireIndex hwell (code.pairingWireFlag wire) = wire := by
  apply Fin.ext
  change code.pairingWireList.idxOf
      (code.pairingWireRepresentative (code.pairingWireFlag wire)) =
    wire.val
  rw [code.pairingWireRepresentative_wireFlag]
  exact List.get_idxOf (code.pairingWireList_nodup) wire

/-- A paired flag has the same code-only wire name. -/
theorem pairingWireIndex_pairing
    (code : ShapeCode) (hwell : code.WellFormed)
    (flag : Fin code.flagCount) :
    code.pairingWireIndex hwell (code.pairing flag) =
      code.pairingWireIndex hwell flag := by
  apply Fin.ext
  exact congrArg (fun rep => code.pairingWireList.idxOf rep)
    (code.pairingWireRepresentative_pairing hwell flag)

/-- Each flag is either its canonical representative or the mate of
that representative. -/
theorem flag_or_pairing_eq_wireFlag
    (code : ShapeCode) (hwell : code.WellFormed)
    (flag : Fin code.flagCount) :
    flag = code.pairingWireFlag (code.pairingWireIndex hwell flag) ∨
      code.pairing flag =
        code.pairingWireFlag (code.pairingWireIndex hwell flag) := by
  rw [code.pairingWireFlag_index hwell]
  by_cases hlt : flag.val < (code.pairing flag).val
  · exact .inl (by simp [pairingWireRepresentative, hlt])
  · exact .inr (by simp [pairingWireRepresentative, hlt])

/-- Equal canonical numeric wire names are exactly membership in the
same two-flag pairing orbit. -/
theorem pairingWireIndex_eq_iff
    (code : ShapeCode) (hwell : code.WellFormed)
    (first second : Fin code.flagCount) :
    code.pairingWireIndex hwell first =
      code.pairingWireIndex hwell second ↔
        first = second ∨ first = code.pairing second := by
  constructor
  · intro hindex
    have hrep := congrArg code.pairingWireFlag hindex
    rcases code.flag_or_pairing_eq_wireFlag hwell first with hf | hf
    · rcases code.flag_or_pairing_eq_wireFlag hwell second with hs | hs
      · exact .inl (hf.trans (hrep.trans hs.symm))
      · exact .inr (hf.trans (hrep.trans hs.symm))
    · rcases code.flag_or_pairing_eq_wireFlag hwell second with hs | hs
      · have hpair : code.pairing first = second :=
          hf.trans (hrep.trans hs.symm)
        have h := congrArg code.pairing hpair
        rw [hwell.pairing_involutive] at h
        exact .inr h
      · have hpair : code.pairing first = code.pairing second :=
          hf.trans (hrep.trans hs.symm)
        have h := congrArg code.pairing hpair
        rw [hwell.pairing_involutive,
          hwell.pairing_involutive] at h
        exact .inl h
  · rintro (rfl | h)
    · rfl
    · rw [h, code.pairingWireIndex_pairing hwell]

/-- The representative table uses no more entries than the numeric
flag table. This is the elementary output-size bound for wire names. -/
theorem pairingWireList_length_le_flagCount (code : ShapeCode) :
    code.pairingWireList.length ≤ code.flagCount := by
  simpa [pairingWireList] using
    (List.length_filter_le
      (fun flag : Fin code.flagCount =>
        flag.val < (code.pairing flag).val)
      (List.finRange code.flagCount))

/-- In a closed well-formed numeric shape, every flag is an actual
ordered vertex port. Self-loops and parallel wires are included. -/
theorem closed_flag_is_port
    (code : ShapeCode) (hwell : code.WellFormed)
    (hclosed : code.boundaryCount = 0)
    (flag : Fin code.flagCount) :
    ∃ (vertex : Fin code.vertexCount)
      (port : Fin (code.arity vertex)),
      code.portFlag vertex port = flag := by
  cases hattach : code.attach flag with
  | inl vertex =>
      obtain ⟨port, hport⟩ := hwell.portFlag_complete vertex flag hattach
      exact ⟨vertex, port, hport⟩
  | inr boundary =>
      exact (Fin.elim0 (Fin.cast hclosed boundary))

/-- Both ends of every canonically named wire of a closed shape are
actual ordered vertex ports. The code's separate circle counter is
not part of this paired-flag enumeration. -/
theorem closed_pairingWire_ends
    (code : ShapeCode) (hwell : code.WellFormed)
    (hclosed : code.boundaryCount = 0)
    (wire : Fin code.pairingWireList.length) :
    ∃ (first : Fin code.vertexCount)
      (firstPort : Fin (code.arity first))
      (second : Fin code.vertexCount)
      (secondPort : Fin (code.arity second)),
      code.portFlag first firstPort = code.pairingWireFlag wire ∧
      code.portFlag second secondPort =
        code.pairing (code.pairingWireFlag wire) := by
  obtain ⟨first, firstPort, hfirst⟩ :=
    code.closed_flag_is_port hwell hclosed (code.pairingWireFlag wire)
  obtain ⟨second, secondPort, hsecond⟩ :=
    code.closed_flag_is_port hwell hclosed
      (code.pairing (code.pairingWireFlag wire))
  exact ⟨first, firstPort, second, secondPort, hfirst, hsecond⟩

end Undec.Core.Holant.Diagram.ShapeCode
