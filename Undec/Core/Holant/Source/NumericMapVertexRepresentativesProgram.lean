module

public import Undec.Core.Holant.Algorithm.Pfaffian.NumericOrbitIdentifierProgram
public import Undec.Core.Holant.Complexity.Structured.FramedListEnumerate
public import Undec.Core.Holant.Complexity.Structured.FramedListFilter
public import Undec.Core.Holant.Complexity.Structured.RetainedWordRow

/-!
# Costed vertex-orbit representatives from a numbered rotation table

The ordered-presentation writer needs one canonical starting dart per
rotation orbit. The existing finite orbit-scan TM2 gives the least
number in each orbit. Here a retained row computes all vertex IDs,
and a framed filter emits each least dart exactly once in source order.
The program consumes a framed rotation table, so its cost is paid by
the complete table rather than by an implicit finite quotient.
-/

@[expose] public section

namespace Undec.Core.Holant.Source

open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Algorithm.Pfaffian

local notation "N" => natBitEncoding
local notation "NL" => listBitEncoding N
local notation "NN" => prodBitEncoding N N

/-- Reuse the checked orbit scanner at one physically enumerated
rotation-table index. -/
noncomputable def numericVertexIndexedIdentifier :
    Program (List ℕ × (ℕ × ℕ)) ℕ
      (prodBitEncoding NL NN) N := by
  let table : Program _ _ _ NL := projectFirst NL NN
  let indexed : Program _ _ _ NN := projectSecond NL NN
  let dart : Program _ _ _ N :=
    (projectFirst N N).comp indexed
  exact numericOrbitIdentifierProgram.comp (table.fanout dart)

@[simp] theorem numericVertexIndexedIdentifier_run
    (table : List ℕ) (dart value : ℕ) :
    numericVertexIndexedIdentifier.run (table, (dart, value)) =
      numericOrbitIdentifierProgram.run (table, dart) :=
  rfl

/-- One canonical vertex-orbit number for every dart of the supplied
rotation table, in dart order. -/
noncomputable def numericVertexAllIdentifiers :
    Program (List ℕ) (List ℕ) NL NL := by
  let indexed : Program _ _ NL (listBitEncoding NN) :=
    enumerateFramedList N
  exact (retainedWordRow numericVertexIndexedIdentifier).comp
    ((Program.identity NL).fanout indexed)

theorem numericVertexAllIdentifiers_run (table : List ℕ) :
    numericVertexAllIdentifiers.run table =
      table.mapIdx fun dart _ =>
        numericOrbitIdentifierProgram.run (table, dart) := by
  simp only [numericVertexAllIdentifiers, Program.comp_run,
    Program.fanout_run, Program.identity_run,
    retainedWordRow_run, enumerateFramedList_run]
  rw [List.mapIdx_eq_ofFn, List.map_ofFn,
    List.mapIdx_eq_ofFn]
  rfl

theorem numericVertexAllIdentifiers_mapCode (code : MapCode) :
    numericVertexAllIdentifiers.run
        (numericSuccessorTable code.rotation) =
      List.ofFn (fun dart : Fin code.dartCount =>
        (permutationOrbitId code.rotation dart).val) := by
  rw [numericVertexAllIdentifiers_run, List.mapIdx_eq_ofFn]
  simp only [numericSuccessorTable_length]
  congr 1
  funext dart
  exact numericOrbitIdentifierProgram_permutation
    code.rotation dart

/-- The canonical orbit minimum appears once, at its own dart index. -/
noncomputable def numericVertexRepresentatives :
    Program (List ℕ) (List ℕ) NL NL := by
  let indexed : Program _ _ NL (listBitEncoding NN) :=
    (enumerateFramedList N).comp numericVertexAllIdentifiers
  let selected : Program _ _ NL (listBitEncoding NN) :=
    (filterFramedList equal).comp indexed
  exact (mapFramedList (projectFirst N N)).comp selected

theorem numericVertexRepresentatives_run (table : List ℕ) :
    numericVertexRepresentatives.run table =
      (((numericVertexAllIdentifiers.run table).mapIdx
        fun dart identifier => (dart, identifier)).filter
          (fun indexed => decide (indexed.1 = indexed.2))).map Prod.fst := by
  have hequal : equal.run =
      (fun indexed : ℕ × ℕ => decide (indexed.1 = indexed.2)) := by
    funext ⟨first, second⟩
    exact equal_run first second
  have hfirst : (projectFirst N N).run = (Prod.fst : ℕ × ℕ → ℕ) := by
    funext indexed
    rfl
  simp [numericVertexRepresentatives, hequal, hfirst]

theorem numericVertexRepresentatives_mapCode (code : MapCode) :
    numericVertexRepresentatives.run
        (numericSuccessorTable code.rotation) =
      ((List.finRange code.dartCount).filter
        (fun dart => decide
          (dart.val = (permutationOrbitId code.rotation dart).val))).map
            Fin.val := by
  rw [numericVertexRepresentatives_run,
    numericVertexAllIdentifiers_mapCode]
  have hindexed :
      ((List.ofFn (fun dart : Fin code.dartCount =>
          (permutationOrbitId code.rotation dart).val)).mapIdx
            fun dart identifier => (dart, identifier)) =
        List.ofFn (fun dart : Fin code.dartCount =>
          (dart.val, (permutationOrbitId code.rotation dart).val)) := by
    simp [List.mapIdx_eq_ofFn]
  rw [hindexed, List.ofFn_eq_map]
  induction List.finRange code.dartCount with
  | nil => rfl
  | cons dart rest ih =>
      by_cases h : dart.val =
          (permutationOrbitId code.rotation dart).val
      · simp [List.filter, h, ih]
      · simp [List.filter, h, ih]

/-- Membership is exactly the fixed-point condition for one rotation
orbit minimum. -/
theorem mem_numericVertexRepresentatives_mapCode
    (code : MapCode) (value : ℕ) :
    value ∈ numericVertexRepresentatives.run
        (numericSuccessorTable code.rotation) ↔
      ∃ dart : Fin code.dartCount,
        dart.val = value ∧
        permutationOrbitId code.rotation dart = dart := by
  rw [numericVertexRepresentatives_mapCode]
  simp only [List.mem_map, List.mem_filter, List.mem_finRange]
  constructor
  · rintro ⟨dart, ⟨_, hfixed⟩, hvalue⟩
    have heq : dart.val =
        (permutationOrbitId code.rotation dart).val := by
      simpa using hfixed
    exact ⟨dart, hvalue, Fin.ext heq.symm⟩
  · rintro ⟨dart, hvalue, hfixed⟩
    refine ⟨dart, ⟨trivial, ?_⟩, hvalue⟩
    simpa using (congrArg Fin.val hfixed).symm

/-- The representative of every dart's rotation orbit is physically
present in the source-paid row. -/
theorem vertexOrbitId_mem_numericVertexRepresentatives
    (code : MapCode) (dart : Fin code.dartCount)
    (hwell : code.WellFormed) :
    (permutationOrbitId code.rotation dart).val ∈
      numericVertexRepresentatives.run
        (numericSuccessorTable code.rotation) := by
  apply (mem_numericVertexRepresentatives_mapCode code _).2
  refine ⟨permutationOrbitId code.rotation dart, rfl, ?_⟩
  have hrotation : code.rotation =
      (code.rotationPermutation hwell : Fin code.dartCount → Fin code.dartCount) :=
    funext (code.rotationPermutation_apply hwell)
  simpa only [hrotation] using
    permutationOrbitId_idempotent
      (code.rotationPermutation hwell) dart

/-- The machine emits no duplicate vertex seeds. -/
theorem numericVertexRepresentatives_nodup (code : MapCode) :
    (numericVertexRepresentatives.run
      (numericSuccessorTable code.rotation)).Nodup := by
  rw [numericVertexRepresentatives_mapCode]
  exact ((List.nodup_finRange code.dartCount).filter _).map
    Fin.val_injective

end Undec.Core.Holant.Source
