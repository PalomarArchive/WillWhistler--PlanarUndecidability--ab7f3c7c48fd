module

public import Undec.Core.Holant.Bridge.GadgetForeignPresenceMachine
public import Undec.Core.Holant.Complexity.Structured.FramedListFilter

/-!
# A physically framed driver list for gadget substitution

The driver is obtained from the original host's physical labels: filter
for foreign labels, then replace each retained label by one unit marker.
This avoids materializing a unary number from a binary count. The output
has exactly as many markers as there are adjoined-label occurrences.
-/

@[expose] public section

namespace Undec.Core.Holant.Bridge

open Undec.Core.Holant.Statement
open Undec.Core.Holant.Diagram
open Undec.Core.Holant.Complexity
open Undec.Core.Holant.Complexity.Structured
open Undec.Core.Holant.Encoding

local notation "labelEncoding" =>
  prodBitEncoding boolBitEncoding natBitEncoding

/-- Standard polynomial-time TM2 construction of one framed unit marker
per physically present foreign label. -/
noncomputable def foreignMarkerProgram
    {K : Type} {d : ℕ} (palette : Palette K d) :
    Program (LabelledCode (fun _ => Bool × ℕ))
      (List Unit)
      closedLabelledRawBackedBitEncoding
      (listBitEncoding unitBitEncoding) :=
  (mapFramedList
    (constant labelEncoding unitBitEncoding ())).comp
      ((filterFramedList (foreignLabelProgram palette)).comp
        paletteLabelsCodeProgram)

@[simp]
theorem foreignMarkerProgram_run
    {K : Type} {d : ℕ} (palette : Palette K d)
    (code : LabelledCode (fun _ => Bool × ℕ)) :
    (foreignMarkerProgram palette).run code =
      ((paletteLabels code).filter
        (fun label => decide (IsForeignLabel palette label))).map
          (fun _ => ()) := by
  have hconstant :
      (constant labelEncoding unitBitEncoding ()).run =
        fun _ => () := by
    funext label
    rfl
  have hforeign :
      (foreignLabelProgram palette).run =
        fun label => decide (IsForeignLabel palette label) := by
    funext label
    rfl
  simp [foreignMarkerProgram, paletteLabelsCodeProgram,
    hconstant, hforeign]

/-- Count physical foreign labels in the decoded label list, rather
than in the equivalent framed list of encoded label words. -/
theorem foreignVertexCount_eq_paletteLabels_countP
    {K : Type} {d : ℕ} (palette : Palette K d)
    (code : LabelledCode (fun _ => Bool × ℕ)) :
    foreignVertexCount palette code =
      (paletteLabels code).countP (IsForeignLabel palette) := by
  have hencoded : encodedPaletteLabels code =
      (paletteLabels code).map (labelEncoding).encode := by
    simp [encodedPaletteLabels, paletteLabels,
      LabelledCode.codeWords, closedVertexLabelEncoding,
      List.map_ofFn]
    funext vertex
    rfl
  rw [foreignVertexCount, hencoded, List.countP_map]
  have hpred :
      ((fun b => decide (IsForeignWord palette b)) ∘
          (labelEncoding).encode) =
        fun b => decide (IsForeignLabel palette b) := by
    funext label
    simp only [Function.comp_apply, decide_eq_decide]
    exact isForeignWord_encode (arity := 0) palette label
  rw [hpred]

/-- The driver has exactly one marker per original foreign vertex. -/
theorem foreignMarkerProgram_length
    {K : Type} {d : ℕ} (palette : Palette K d)
    (code : LabelledCode (fun _ => Bool × ℕ)) :
    ((foreignMarkerProgram palette).run code).length =
      foreignVertexCount palette code := by
  rw [foreignMarkerProgram_run, List.length_map]
  rw [← List.countP_eq_length_filter]
  exact (foreignVertexCount_eq_paletteLabels_countP
    palette code).symm

private theorem unitList_eq_replicate
    (markers : List Unit) :
    markers = List.replicate markers.length () := by
  induction markers with
  | nil => rfl
  | cons marker rest ih =>
      cases marker
      change () :: rest = () :: List.replicate rest.length ()
      exact congrArg (List.cons ()) ih

/-- The physically constructed driver is definitionally a list of unit
markers and is equal to the semantic fixed-length driver. -/
theorem foreignMarkerProgram_eq_replicate
    {K : Type} {d : ℕ} (palette : Palette K d)
    (code : LabelledCode (fun _ => Bool × ℕ)) :
    (foreignMarkerProgram palette).run code =
      List.replicate
        (foreignVertexCount palette code) () := by
  calc
    _ = List.replicate
          ((foreignMarkerProgram palette).run code).length () :=
        unitList_eq_replicate _
    _ = _ := by rw [foreignMarkerProgram_length]

end Undec.Core.Holant.Bridge
