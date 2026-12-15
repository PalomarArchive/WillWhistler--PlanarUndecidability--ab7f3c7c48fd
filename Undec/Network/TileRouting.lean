module

public import Undec.Statement.Complexity
public import Undec.Network.Expansion
public import Undec.Core.Holant.Bridge.ChallengeClosedOfficialEncoding
public import Undec.Core.Holant.Bridge.ChallengeClosedPortTableUniform
public import Undec.Core.Holant.Complexity.Structured.FramedListLookup
public import Undec.Core.Holant.Complexity.Structured.FramedListZipDefault

/-! The costed incidence lookups for the tile algorithm. -/

@[expose] public section

namespace Undec.TileRouting

open Undec.Core.Holant
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Bridge.ClosedPortTableUniform

noncomputable section

/-- The Boolean wrapper around the actual public input encoding. -/
def inputBits {q : ℕ} (P : Presentation q) : BitEncoding (PlaneInput P) :=
  Bridge.bitizedEncoding (encodePlaneInput P) (encodePlaneInput_injective P)

/-- Decode the input and erase its certificate. The raw grammar is the same
for finite structural sides and for the implicit equality side. -/
def readCode {q : ℕ} (P : Presentation q) :
    Program (PlaneInput P) Statement.RawCode (inputBits P) Statement.rawCodeBitEncoding where
  run := fun input => input.val.toHolant
  outputSize := by
    refine ⟨3, 1, fun input => ?_⟩
    have h := Statement.rawCodeBitEncoding_size_le_encodeRawCode_length input.val.toHolant
    rw [encodeRawCode_toHolant] at h
    change Statement.rawCodeBitEncoding.size input.val.toHolant ≤ 3 * ((inputBits P).size input + 1) ^ 1
    rw [inputBits, Bridge.bitizedEncoding_size]
    simp only [encodePlaneInput, Nat.pow_one]
    omega
  polytime :=
    PolytimeComputable.transport_encoding
      (rawInputEncoding := Bridge.bitizedEncoding Statement.encodeRawCode Statement.encodeRawCode_injective)
      (rawFunction := id) (inputMap := fun input : PlaneInput P => input.val.toHolant)
      (function := fun input : PlaneInput P => input.val.toHolant)
      (fun input => by simp [inputBits, Bridge.bitizedEncoding_encode, encodePlaneInput])
      (fun _ => rfl) Bridge.ClosedOfficialEncoding.rawCode_bitized_translation_polytime

def flatRows :
    Program Statement.RawCode (List FlatRow × List FlatRow) Statement.rawCodeBitEncoding flatSidesEncoding where
  run := fun raw => (flattenCode raw).2
  outputSize := PolynomialOutputSize.transport_encoding flattenCode (fun raw => (flattenCode raw).2)
    flattenCode_encode_eq (fun _ => rfl) (projectSecond natBitEncoding flatSidesEncoding).outputSize
  polytime := PolytimeComputable.transport_encoding flattenCode (fun raw => (flattenCode raw).2)
    flattenCode_encode_eq (fun _ => rfl) (projectSecond natBitEncoding flatSidesEncoding).polytime

abbrev wordsEncoding : BitEncoding (List ℕ) := listBitEncoding natBitEncoding

/-- Look up one of the words stored in a finite palette table. -/
def constantLookup {A : Type} (E : BitEncoding A) (default : A) (table : List A) :
    Program ℕ A natBitEncoding E :=
  (selectFramedListGetD E default).comp
    ((Program.identity natBitEncoding).fanout (constant natBitEncoding (listBitEncoding E) table))

@[simp] theorem constantLookup_run {A : Type} (E : BitEncoding A) (default : A)
    (table : List A) (i : ℕ) : (constantLookup E default table).run i = table[i]?.getD default := rfl

abbrev incidenceEncoding : BitEncoding (ℕ × ℕ) := prodBitEncoding natBitEncoding natBitEncoding

/-- Write each left port as a pair of the edge number and the letter of its tile. -/
def recordLeftRow (table : List (List ℕ)) :
    Program FlatRow (List (ℕ × ℕ)) flatRowEncoding (listBitEncoding incidenceEncoding) :=
  (zipFramedListsWithDefault natBitEncoding natBitEncoding 0).comp
    ((projectSecond natBitEncoding wordsEncoding).fanout
      ((constantLookup wordsEncoding [] table).comp (projectFirst natBitEncoding wordsEncoding)))

@[simp] theorem recordLeftRow_run (table : List (List ℕ)) (r : FlatRow) :
    (recordLeftRow table).run r = r.2.mapIdx fun i e => (e, (table[r.1]?.getD [])[i]?.getD 0) := rfl

def recordLeft (table : List (List ℕ)) :
    Program (List FlatRow) (List (ℕ × ℕ)) (listBitEncoding flatRowEncoding)
      (listBitEncoding incidenceEncoding) :=
  (flattenFramedList incidenceEncoding).comp (mapFramedList (recordLeftRow table))

@[simp] theorem recordLeft_run (table : List (List ℕ)) (rows : List FlatRow) :
    (recordLeft table).run rows = rows.flatMap (recordLeftRow table).run := rfl

abbrev lookupEncoding : BitEncoding (List ℕ × List ℕ) := prodBitEncoding wordsEncoding wordsEncoding

/-- The parallel index and letter lists for the incidence lookup. -/
def lookupTable (table : List (List ℕ)) :
    Program (List FlatRow) (List ℕ × List ℕ) (listBitEncoding flatRowEncoding) lookupEncoding :=
  ((mapFramedList (projectFirst natBitEncoding natBitEncoding)).fanout
    (mapFramedList (projectSecond natBitEncoding natBitEncoding))).comp (recordLeft table)

@[simp] theorem lookupTable_run (table : List (List ℕ)) (rows : List FlatRow) :
    (lookupTable table).run rows =
      let incidence := (recordLeft table).run rows
      (incidence.map Prod.fst, incidence.map Prod.snd) := rfl

def readPort : Program ((List ℕ × List ℕ) × ℕ) ℕ
    (prodBitEncoding lookupEncoding natBitEncoding) natBitEncoding :=
  (firstValueForKey natBitEncoding natBitEncoding 0).comp (swapProduct lookupEncoding natBitEncoding)

@[simp] theorem readPort_run (table : List ℕ × List ℕ) (e : ℕ) :
    readPort.run (table, e) = table.2[table.1.idxOf e]?.getD 0 := rfl

/-- Keep the structural label and replace the edge numbers by their letters. -/
def readStructuralRow : Program ((List ℕ × List ℕ) × FlatRow) FlatRow
    (prodBitEncoding lookupEncoding flatRowEncoding) flatRowEncoding := by
  let getTable := projectFirst lookupEncoding flatRowEncoding
  let getRow := projectSecond lookupEncoding flatRowEncoding
  let label := (projectFirst natBitEncoding wordsEncoding).comp getRow
  let ports := (projectSecond natBitEncoding wordsEncoding).comp getRow
  exact label.fanout ((retainedWordRow readPort).comp (getTable.fanout ports))

@[simp] theorem readStructuralRow_run (table : List ℕ × List ℕ) (r : FlatRow) :
    readStructuralRow.run (table, r) = (r.1, r.2.map fun e => table.2[table.1.idxOf e]?.getD 0) := rfl

/-- Annotate all structural rows in the order of the input. -/
def readStructural (tiles : List (List ℕ)) :
    Program (List FlatRow × List FlatRow) (List FlatRow) flatSidesEncoding (listBitEncoding flatRowEncoding) :=
  (retainedWordRow readStructuralRow).comp ((lookupTable tiles).mapFirst (listBitEncoding flatRowEncoding))

@[simp] theorem readStructural_run (tiles : List (List ℕ)) (left right : List FlatRow) :
    (readStructural tiles).run (left, right) = right.map (fun r => readStructuralRow.run ((lookupTable tiles).run left, r)) := rfl

private theorem recordLeftRow_of_assignment {e q : ℕ} (tiles : List (List ℕ)) (r : Row e)
    (a : Fin e → Fin q) (h : tiles[r.label]?.getD [] = List.ofFn fun j => (r.onPorts a j).val) :
    (recordLeftRow tiles).run (flattenRow r.toHolant) = r.ports.map fun j => (j.val, (a j).val) := by
  rw [recordLeftRow_run]
  change (r.ports.map Fin.val).mapIdx (fun i j => (j, (tiles[r.label]?.getD [])[i]?.getD 0)) = _
  rw [h]
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have bounded : i < r.ports.length := by simpa using hj
    simp [bounded, Row.onPorts]

private theorem recordLeft_of_assignment {e q : ℕ} (tiles : List (List ℕ)) (rows : List (Row e))
    (a : Fin e → Fin q)
    (h : ∀ r ∈ rows, tiles[r.label]?.getD [] = List.ofFn fun j => (r.onPorts a j).val) :
    (recordLeft tiles).run (rows.map (flattenRow ∘ Row.toHolant)) =
      (sidePorts rows).map fun e => (e.val, (a e).val) := by
  induction rows with
  | nil => rfl
  | cons r rows ih =>
    simp only [List.map_cons, recordLeft_run, List.flatMap_cons, sidePorts, List.map_append,
      Function.comp_apply] at ih ⊢
    rw [recordLeftRow_of_assignment tiles r a (h r (List.mem_cons_self ..)), ih]
    exact fun r hr => h r (List.mem_cons_of_mem _ hr)

private theorem readPort_of_assignment {e q : ℕ} (ports : List (Fin e)) (a : Fin e → Fin q)
    (i : Fin e) (hi : i ∈ ports) :
    readPort.run ((ports.map Fin.val, ports.map fun j => (a j).val), i.val) = (a i).val := by
  rw [readPort_run]
  let keys := ports.map Fin.val
  let j := keys.idxOf i.val
  have mem : i.val ∈ keys := List.mem_map_of_mem hi
  have hj : j < ports.length := by simpa [j, keys] using List.idxOf_lt_length_iff.mpr mem
  have found : ports[j] = i := by
    apply Fin.ext
    have kvalid : j < (ports.map Fin.val).length := by simpa using hj
    calc
      ports[j].val = (ports.map Fin.val)[j]'kvalid := by rw [List.getElem_map]
      _ = i.val := List.getElem_idxOf kvalid
  change (ports.map (fun x => (a x).val))[j]?.getD 0 = _
  rw [List.getElem?_eq_getElem (by simpa using hj), Option.getD_some, List.getElem_map, found]

/-- On valid input the writer supplies every structural vertex with the
letter list determined by the constraint tiles incident to its ports. -/
theorem readStructural_of_assignment {q : ℕ} {K : Type} (p : Palette K q) (c : Code)
    (valid : c.WellFormed p) (closed : c.legs = []) (tiles : List (List ℕ))
    (a : Fin c.edgeCount → Fin q)
    (h : ∀ r ∈ c.left, tiles[r.label]?.getD [] = List.ofFn fun j => (r.onPorts a j).val) :
    (readStructural tiles).run (flatRows.run c.toHolant) =
      c.right.map fun r => (r.label, r.ports.map fun e => (a e).val) := by
  change (readStructural tiles).run ((c.left.map Row.toHolant).map flattenRow,
    (c.right.map Row.toHolant).map flattenRow) = _
  simp only [List.map_map]
  rw [readStructural_run, lookupTable_run, recordLeft_of_assignment _ _ a h, List.map_map]
  apply List.map_congr_left
  intro r _
  simp only [Function.comp_apply]
  rw [readStructuralRow_run]
  congr 1
  rw [show (flattenRow (r.toHolant)).2 = r.ports.map Fin.val from rfl, List.map_map]
  apply List.map_congr_left
  intro e _
  have count : (sidePorts c.left).count e = 1 := by simpa [closed] using (valid.2.2 e).1
  have leftMem : e ∈ sidePorts c.left := List.count_pos_iff.mp (by rw [count]; decide)
  simpa only [Function.comp_def, List.map_map, readPort_run] using readPort_of_assignment _ a e leftMem

end

end Undec.TileRouting
