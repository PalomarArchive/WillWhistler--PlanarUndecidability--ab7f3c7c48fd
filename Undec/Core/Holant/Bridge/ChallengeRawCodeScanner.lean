module

public import Undec.Core.Holant.Statement.RawCodeEncoding
public import Mathlib.Tactic

/-!
# Streaming specification for the official raw-code reserializer

The statement's bracketed alphabet has fixed nesting depth for raw codes.
This finite-state scanner translates each source symbol into at most a fixed
number of Boolean output bits. Its phases record only which field is being
read and whether the row list is the left or right one; they do not store a
number or a row. The semantic proof below covers arbitrary raw codes, even
ones that fail the planar-input validity predicate.

The scanner is a word-level specification. A later module can implement its
finite transitions with a standard TM2 and prove a linear running time.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge.RawCodeScanner

open Undec.Core.Holant.Statement

inductive Phase
  | outerStart
  | edgeCount
  | sideStart (left : Bool)
  | betweenRows (left : Bool)
  | rowStart (left : Bool)
  | rowLabel (left : Bool)
  | portStart (left : Bool)
  | betweenPorts (left : Bool)
  | portBits (left : Bool)
  | afterPort (left : Bool)
  | afterLeft
  | afterRight
  | done
  deriving DecidableEq, Repr, Fintype

/-- Doubling a payload is the common primitive of product and list frames. -/
def frame (bits : List Bool) : List Bool :=
  framedListPayload bits

/-- The left row list is itself the first component of a product. -/
def sideFrame (left : Bool) (bits : List Bool) : List Bool :=
  if left then frame bits else bits

@[simp] theorem frame_append (first second : List Bool) :
    frame (first ++ second) = frame first ++ frame second := by
  exact framedListPayload_append first second

@[simp] theorem sideFrame_append (left : Bool)
    (first second : List Bool) :
    sideFrame left (first ++ second) =
      sideFrame left first ++ sideFrame left second := by
  cases left <;> simp [sideFrame]

/-- One bounded emission and one control-state update. Unexpected source
symbols are ignored, making the scanner total on arbitrary alphabet words. -/
def transition : Phase → Alphabet → Phase × List Bool
  | .outerStart, .bra => (.edgeCount, [])
  | .edgeCount, .bit bit => (.edgeCount, frame [bit])
  | .edgeCount, .comma => (.sideStart true, [true])
  | .sideStart left, .bra => (.betweenRows left, [])
  | .betweenRows left, .comma => (.rowStart left, [])
  | .betweenRows true, .ket => (.afterLeft, sideFrame true [true, true])
  | .betweenRows false, .ket => (.afterRight, [true, true])
  | .rowStart left, .bra => (.rowLabel left, [])
  | .rowLabel left, .bit bit =>
      (.rowLabel left, sideFrame left (frame (frame [bit])))
  | .rowLabel left, .comma =>
      (.portStart left, sideFrame left (frame [true]))
  | .portStart left, .bra => (.betweenPorts left, [])
  | .betweenPorts left, .comma => (.portBits left, [])
  | .betweenPorts left, .ket =>
      (.afterPort left, sideFrame left (frame [true, true]))
  | .portBits left, .bit bit =>
      (.portBits left, sideFrame left (frame (frame [bit])))
  | .portBits left, .comma =>
      (.portBits left, sideFrame left (frame [true, false]))
  | .portBits left, .ket =>
      (.afterPort left,
        sideFrame left (frame [true, false, true, true]))
  | .afterPort left, .ket =>
      (.betweenRows left, sideFrame left [true, false])
  | .afterLeft, .comma => (.sideStart false, [true])
  | .afterRight, .ket => (.done, [])
  | phase, _ => (phase, [])

/-- One source symbol emits no more than sixteen target bits. -/
theorem transition_output_length_le_sixteen
    (phase : Phase) (symbol : Alphabet) :
    (transition phase symbol).2.length ≤ 16 := by
  cases phase <;> cases symbol <;>
    simp [transition, sideFrame, frame, framedListPayload] <;>
      (try split_ifs) <;> (try simp_all)
  case betweenRows.ket left =>
    cases left <;>
      decide

/-- Output is assembled in source order, so concatenation of source words
is represented by concatenation of their emitted words. -/
def scan : Phase → List Alphabet → Phase × List Bool
  | phase, [] => (phase, [])
  | phase, symbol :: rest =>
      let first := transition phase symbol
      let later := scan first.1 rest
      (later.1, first.2 ++ later.2)

@[simp] theorem scan_nil (phase : Phase) :
    scan phase [] = (phase, []) := rfl

theorem scan_append (phase : Phase)
    (first second : List Alphabet) :
    scan phase (first ++ second) =
      let firstRun := scan phase first
      let suffix := scan firstRun.1 second
      (suffix.1, firstRun.2 ++ suffix.2) := by
  induction first generalizing phase with
  | nil => simp [scan]
  | cons symbol first ih =>
      simp only [List.cons_append, scan]
      cases h : transition phase symbol with
      | mk next chunk =>
          rw [ih]
          cases hfirst : scan next first with
          | mk middle out =>
              simp [List.append_assoc]

theorem scan_concat (phase middle ending : Phase)
    (first second : List Alphabet)
    (firstBits secondBits : List Bool)
    (hfirst : scan phase first = (middle, firstBits))
    (hsecond : scan middle second = (ending, secondBits)) :
    scan phase (first ++ second) =
      (ending, firstBits ++ secondBits) := by
  simp [scan_append, hfirst, hsecond]

/-- The accumulated output grows linearly with the number of source
symbols, uniformly over every starting phase and malformed source word. -/
theorem scan_output_length_le (phase : Phase)
    (word : List Alphabet) :
    (scan phase word).2.length ≤ 16 * word.length := by
  induction word generalizing phase with
  | nil => simp [scan]
  | cons symbol rest ih =>
      cases h : transition phase symbol with
      | mk next chunk =>
          have hchunk : chunk.length ≤ 16 := by
            simpa only [h] using
              transition_output_length_le_sixteen phase symbol
          have hrest := ih next
          simpa [scan, h, List.length_append] using
            (show chunk.length + (scan next rest).2.length ≤
              16 * (rest.length + 1) by omega)

theorem frame_eq_flatMap (bits : List Bool) :
    frame bits = bits.flatMap (fun bit => [false, bit]) := by
  induction bits with
  | nil => rfl
  | cons bit bits ih =>
      simp only [frame] at ih
      simp [frame, framedListPayload, ih]

theorem frame_eq_productFirstPayload (bits : List Bool) :
    frame bits = productFirstPayload bits := by
  induction bits with
  | nil => rfl
  | cons bit bits ih =>
      simpa [frame, framedListPayload,
        productFirstPayload] using
        congrArg (fun rest => false :: bit :: rest) ih

theorem scan_bitMap (phase : Phase)
    (chunk : Bool → List Bool)
    (hstep : ∀ bit, transition phase (.bit bit) =
      (phase, chunk bit)) (bits : List Bool) :
    scan phase (bits.map Computability.Γ'.bit) =
      (phase, bits.flatMap chunk) := by
  induction bits with
  | nil => rfl
  | cons bit bits ih =>
      simp [scan, hstep, ih]

theorem scan_edgeBits (bits : List Bool) :
    scan .edgeCount (bits.map Computability.Γ'.bit) =
      (.edgeCount, frame bits) := by
  rw [frame_eq_flatMap]
  exact scan_bitMap .edgeCount (fun bit => frame [bit])
    (by intro bit; rfl) bits

theorem scan_rowBits (left : Bool) (bits : List Bool) :
    scan (.rowLabel left) (bits.map Computability.Γ'.bit) =
      (.rowLabel left, sideFrame left (frame (frame bits))) := by
  induction bits with
  | nil => cases left <;> rfl
  | cons bit bits ih =>
      cases left <;>
        simp [scan, transition, ih, frame,
          sideFrame, framedListPayload]

theorem scan_portBits (left : Bool) (bits : List Bool) :
    scan (.portBits left) (bits.map Computability.Γ'.bit) =
      (.portBits left, sideFrame left (frame (frame bits))) := by
  induction bits with
  | nil => cases left <;> rfl
  | cons bit bits ih =>
      cases left <;>
        simp [scan, transition, ih, frame,
          sideFrame, framedListPayload]

@[simp] theorem scan_edgeNat (n : ℕ) :
    scan .edgeCount (encodeNat n) =
      (.edgeCount, frame (natBitEncoding.encode n)) := by
  simpa only [encodeNat, natBitEncoding_encode]
    using scan_edgeBits (Computability.encodeNat n)

@[simp] theorem scan_rowNat (left : Bool) (n : ℕ) :
    scan (.rowLabel left) (encodeNat n) =
      (.rowLabel left,
        sideFrame left (frame (frame (natBitEncoding.encode n)))) := by
  simpa only [encodeNat, natBitEncoding_encode]
    using scan_rowBits left (Computability.encodeNat n)

@[simp] theorem scan_portNat (left : Bool) (n : ℕ) :
    scan (.portBits left) (encodeNat n) =
      (.portBits left,
        sideFrame left (frame (frame (natBitEncoding.encode n)))) := by
  simpa only [encodeNat, natBitEncoding_encode]
    using scan_portBits left (Computability.encodeNat n)

/-- The target format is one dependent-pair frame around a product of the
two row lists. -/
theorem rawCodeBitEncoding_encode_eq (code : RawCode) :
    rawCodeBitEncoding.encode code =
      productFirstFrame (natBitEncoding.encode code.edgeCount) ++
      (productFirstFrame
        ((listBitEncoding (rowBitEncoding code.edgeCount)).encode
          code.left) ++
        (listBitEncoding (rowBitEncoding code.edgeCount)).encode
          code.right) := by
  rfl

theorem rowBitEncoding_encode_eq {edgeCount : ℕ}
    (row : Row edgeCount) :
    (rowBitEncoding edgeCount).encode row =
      productFirstFrame (natBitEncoding.encode row.label) ++
      (listBitEncoding (finBitEncoding edgeCount)).encode
        row.ports := by
  rfl

/-- The comma-prefixed source words for a row's ports. -/
def portSource {edgeCount : ℕ}
    (ports : List (Fin edgeCount)) : List Alphabet :=
  ports.flatMap (fun port => .comma :: encodeNat port.val)

private theorem portSource_cons {edgeCount : ℕ}
    (port : Fin edgeCount) (ports : List (Fin edgeCount)) :
    portSource (port :: ports) =
      (.comma :: encodeNat port.val) ++ portSource ports := rfl

/-- A pending port is terminated by the next comma or the list's closing
bracket. This lemma also handles empty binary encodings. -/
theorem scan_portTail {edgeCount : ℕ} (left : Bool)
    (ports : List (Fin edgeCount)) :
    scan (.portBits left) (portSource ports ++ [.ket]) =
      (.afterPort left,
        sideFrame left
          (frame
            ([true, false] ++
              framedListBody (finBitEncoding edgeCount) ports ++
              [true, true]))) := by
  induction ports with
  | nil =>
      cases left <;> rfl
  | cons port ports ih =>
      have hcomma :
          scan (.portBits left) [.comma] =
            (.portBits left,
              sideFrame left (frame [true, false])) := by
        cases left <;> rfl
      have hprefix :=
        scan_concat (.portBits left) (.portBits left)
          (.portBits left) [.comma] (encodeNat port.val)
          (sideFrame left (frame [true, false]))
          (sideFrame left
            (frame (frame (natBitEncoding.encode port.val))))
          hcomma (scan_portNat left port.val)
      have hwhole :=
        scan_concat (.portBits left) (.portBits left)
          (.afterPort left)
          ([.comma] ++ encodeNat port.val)
          (portSource ports ++ [.ket])
          (sideFrame left (frame [true, false]) ++
            sideFrame left
              (frame (frame (natBitEncoding.encode port.val))))
          (sideFrame left
            (frame
              ([true, false] ++
                framedListBody (finBitEncoding edgeCount) ports ++
                [true, true])))
          hprefix ih
      cases left <;>
        simpa [portSource_cons, framedListBody_cons,
          framedListElement, finBitEncoding_encode, frame,
          sideFrame, List.append_assoc] using hwhole

/-- The first port has no predecessor separator. -/
theorem scan_portsFromBetween {edgeCount : ℕ}
    (left : Bool) (ports : List (Fin edgeCount)) :
    scan (.betweenPorts left)
      (portSource ports ++ [.ket]) =
      (.afterPort left,
        sideFrame left
          (frame
            (framedListBody (finBitEncoding edgeCount) ports ++
              [true, true]))) := by
  cases ports with
  | nil => cases left <;> rfl
  | cons port ports =>
      have hcomma :
          scan (.betweenPorts left) [.comma] =
            (.portBits left, []) := rfl
      have hnat := scan_portNat left port.val
      have hprefix :=
        scan_concat (.betweenPorts left) (.portBits left)
          (.portBits left) [.comma] (encodeNat port.val)
          []
          (sideFrame left
            (frame (frame (natBitEncoding.encode port.val))))
          hcomma hnat
      have hwhole :=
        scan_concat (.betweenPorts left) (.portBits left)
          (.afterPort left)
          ([.comma] ++ encodeNat port.val)
          (portSource ports ++ [.ket])
          (sideFrame left
            (frame (frame (natBitEncoding.encode port.val))))
          (sideFrame left
            (frame
              ([true, false] ++
                framedListBody (finBitEncoding edgeCount) ports ++
                [true, true])))
          (by simpa using hprefix) (scan_portTail left ports)
      simpa [portSource_cons, framedListBody_cons,
        framedListElement, finBitEncoding_encode, frame,
        sideFrame_append, frame_append, List.append_assoc]
        using hwhole

/-- Complete nested port-list serialization. -/
theorem scan_portList {edgeCount : ℕ}
    (left : Bool) (ports : List (Fin edgeCount)) :
    scan (.portStart left)
      (encodeList (fun port : Fin edgeCount => encodeNat port.val)
        ports) =
      (.afterPort left,
        sideFrame left
          (frame
            ((listBitEncoding (finBitEncoding edgeCount)).encode
              ports))) := by
  have hbra :
      scan (.portStart left) [.bra] =
        (.betweenPorts left, []) := rfl
  have hwhole :=
    scan_concat (.portStart left) (.betweenPorts left)
      (.afterPort left) [.bra]
      (portSource ports ++ [.ket]) []
      (sideFrame left
        (frame
          (framedListBody (finBitEncoding edgeCount) ports ++
            [true, true])))
      hbra (scan_portsFromBetween left ports)
  simpa [encodeList, portSource,
    listBitEncoding_encode_eq_body] using hwhole

/-- One complete row, including its final list-element separator. -/
theorem scan_row {edgeCount : ℕ}
    (left : Bool) (row : Row edgeCount) :
    scan (.rowStart left) (encodeRow row) =
      (.betweenRows left,
        sideFrame left
          (framedListElement (rowBitEncoding edgeCount) row)) := by
  have hbra :
      scan (.rowStart left) [.bra] =
        (.rowLabel left, []) := by
    cases left <;> rfl
  have hlabel := scan_rowNat left row.label
  have hcomma :
      scan (.rowLabel left) [.comma] =
        (.portStart left, sideFrame left (frame [true])) := by
    cases left <;> rfl
  have hports := scan_portList left row.ports
  have hket :
      scan (.afterPort left) [.ket] =
        (.betweenRows left, sideFrame left [true, false]) := by
    cases left <;> rfl
  have hfirst :=
    scan_concat (.rowStart left) (.rowLabel left)
      (.rowLabel left) [.bra] (encodeNat row.label)
      []
      (sideFrame left
        (frame (frame (natBitEncoding.encode row.label))))
      hbra hlabel
  have hsecond :=
    scan_concat (.rowStart left) (.rowLabel left)
      (.portStart left)
      ([.bra] ++ encodeNat row.label) [.comma]
      (sideFrame left
        (frame (frame (natBitEncoding.encode row.label))))
      (sideFrame left (frame [true]))
      (by simpa using hfirst) hcomma
  have hthird :=
    scan_concat (.rowStart left) (.portStart left)
      (.afterPort left)
      (([.bra] ++ encodeNat row.label) ++ [.comma])
      (encodeList (fun port : Fin edgeCount => encodeNat port.val)
        row.ports)
      (sideFrame left
          (frame (frame (natBitEncoding.encode row.label))) ++
        sideFrame left (frame [true]))
      (sideFrame left
        (frame
          ((listBitEncoding (finBitEncoding edgeCount)).encode
            row.ports)))
      hsecond hports
  have hwhole :=
    scan_concat (.rowStart left) (.afterPort left)
      (.betweenRows left)
      ((([.bra] ++ encodeNat row.label) ++ [.comma]) ++
        encodeList
          (fun port : Fin edgeCount => encodeNat port.val)
          row.ports)
      [.ket]
      ((sideFrame left
            (frame (frame (natBitEncoding.encode row.label))) ++
          sideFrame left (frame [true])) ++
        sideFrame left
          (frame
            ((listBitEncoding (finBitEncoding edgeCount)).encode
              row.ports)))
      (sideFrame left [true, false])
      hthird hket
  cases left <;>
    simpa [encodeRow, encodePair,
      framedListElement, rowBitEncoding_encode_eq,
      productFirstFrame_eq_payload_append,
      ← frame_eq_productFirstPayload, frame,
      sideFrame, List.append_assoc] using hwhole

/-- The comma-prefixed source words for a side's rows. -/
def rowSource {edgeCount : ℕ}
    (rows : List (Row edgeCount)) : List Alphabet :=
  rows.flatMap (fun row => .comma :: encodeRow row)

/-- Scanner phase after closing the selected side. -/
def sideEnd (left : Bool) : Phase :=
  if left then .afterLeft else .afterRight

/-- The scanner emits the framed row-list body and finish token. -/
theorem scan_rowsFromBetween {edgeCount : ℕ}
    (left : Bool) (rows : List (Row edgeCount)) :
    scan (.betweenRows left)
      (rowSource rows ++ [.ket]) =
      (sideEnd left,
        sideFrame left
          (framedListBody (rowBitEncoding edgeCount) rows ++
            [true, true])) := by
  induction rows with
  | nil =>
      cases left <;> rfl
  | cons row rows ih =>
      have hcomma :
          scan (.betweenRows left) [.comma] =
            (.rowStart left, []) := by
        cases left <;> rfl
      have hrow := scan_row left row
      have hprefix :=
        scan_concat (.betweenRows left) (.rowStart left)
          (.betweenRows left) [.comma] (encodeRow row)
          []
          (sideFrame left
            (framedListElement (rowBitEncoding edgeCount) row))
          hcomma hrow
      have hwhole :=
        scan_concat (.betweenRows left) (.betweenRows left)
          (sideEnd left)
          ([.comma] ++ encodeRow row)
          (rowSource rows ++ [.ket])
          (sideFrame left
            (framedListElement (rowBitEncoding edgeCount) row))
          (sideFrame left
            (framedListBody (rowBitEncoding edgeCount) rows ++
              [true, true]))
          (by simpa using hprefix) ih
      cases left <;>
        simpa [rowSource, sideEnd, sideFrame,
          framedListBody_cons, List.append_assoc] using hwhole

/-- Complete bracketed row list on either side of the bipartition. -/
theorem scan_sideList {edgeCount : ℕ}
    (left : Bool) (rows : List (Row edgeCount)) :
    scan (.sideStart left) (encodeList encodeRow rows) =
      (sideEnd left,
        sideFrame left
          ((listBitEncoding (rowBitEncoding edgeCount)).encode
            rows)) := by
  have hbra :
      scan (.sideStart left) [.bra] =
        (.betweenRows left, []) := by
    cases left <;> rfl
  have hwhole :=
    scan_concat (.sideStart left) (.betweenRows left)
      (sideEnd left) [.bra]
      (rowSource rows ++ [.ket]) []
      (sideFrame left
        (framedListBody (rowBitEncoding edgeCount) rows ++
          [true, true]))
      hbra (scan_rowsFromBetween left rows)
  simpa [encodeList, rowSource,
    listBitEncoding_encode_eq_body] using hwhole

/-- The complete finite-state trace agrees byte for byte with the
decodable Boolean raw-code encoding on every raw code. -/
theorem scan_encodeRawCode (code : RawCode) :
    scan .outerStart (encodeRawCode code) =
      (.done, rawCodeBitEncoding.encode code) := by
  rw [rawCodeBitEncoding_encode_eq]
  unfold encodeRawCode
  simp only [scan_append]
  simp [scan, transition, scan_edgeNat, scan_sideList,
    sideEnd, sideFrame, productFirstFrame_eq_payload_append,
    ← frame_eq_productFirstPayload, List.append_assoc]

end Undec.Core.Holant.Bridge.RawCodeScanner
