module

public import Undec.Core.Holant.Statement.Defs

/-!
# Basic properties of the statement's bit encodings

The alphabet has an explicit bit constructor. Projecting bit symbols back to
Booleans gives left inverses for the raw bit and natural-number encodings.
The integer encoding then separates sign and absolute value.
-/

@[expose] public section

namespace Undec.Core.Holant.Statement

/-- Read bit symbols, mapping delimiters to the arbitrary default bit. -/
def projectBits (code : List Alphabet) : List Bool :=
  code.map Computability.sectionΓ'Bool

@[simp] theorem projectBits_encodeBits (bits : List Bool) :
    projectBits (encodeBits bits) = bits := by
  simp [projectBits, encodeBits, List.map_map,
    Function.comp_def, Computability.sectionΓ'Bool]

theorem encodeBits_injective : Function.Injective encodeBits := by
  intro a b h
  simpa using congrArg projectBits h

@[simp] theorem projectBits_encodeNat (n : ℕ) :
    projectBits (encodeNat n) = Computability.encodeNat n := by
  simp [projectBits, encodeNat, List.map_map,
    Function.comp_def, Computability.sectionΓ'Bool]

/-- Decode the statement's natural-number code through Mathlib's binary
natural-number decoder. -/
def decodeNat (code : List Alphabet) : ℕ :=
  Computability.decodeNat (projectBits code)

@[simp] theorem decodeNat_encodeNat (n : ℕ) :
    decodeNat (encodeNat n) = n := by
  simp [decodeNat]

theorem encodeNat_injective : Function.Injective encodeNat := by
  intro a b h
  simpa using congrArg decodeNat h

private def isBit : Alphabet → Bool
  | .bit _ => true
  | _ => false

private theorem encodeList_injective_of_bits
    {α : Type} (encode : α → List Alphabet)
    (hinj : Function.Injective encode)
    (hbits : ∀ a c, c ∈ encode a → isBit c = true) :
    Function.Injective (encodeList encode) := by
  intro xs ys h
  have hscan (a : α) (rest : List α) :
      List.takeWhile isBit
        (encode a ++ (rest.flatMap (fun z => Computability.Γ'.comma :: encode z) ++
          [Computability.Γ'.ket])) = encode a := by
    rw [List.takeWhile_append]
    have hprefix : List.takeWhile isBit (encode a) = encode a :=
      List.takeWhile_eq_self_iff.mpr (hbits a)
    have htail : List.takeWhile isBit
        (rest.flatMap (fun z => Computability.Γ'.comma :: encode z) ++
          [Computability.Γ'.ket]) = [] := by
      cases rest <;> simp [isBit]
    simp [hprefix, htail]
  induction xs generalizing ys with
  | nil =>
      cases ys with
      | nil => rfl
      | cons y ys => simp [encodeList] at h
  | cons x xs ih =>
      cases ys with
      | nil => simp [encodeList] at h
      | cons y ys =>
          let tx := xs.flatMap (fun z => Computability.Γ'.comma :: encode z) ++
            [Computability.Γ'.ket]
          let ty := ys.flatMap (fun z => Computability.Γ'.comma :: encode z) ++
            [Computability.Γ'.ket]
          have hshape : Computability.Γ'.bra ::
              (Computability.Γ'.comma :: (encode x ++ tx)) =
            Computability.Γ'.bra ::
              (Computability.Γ'.comma :: (encode y ++ ty)) := by
            simpa [encodeList, tx, ty, List.append_assoc] using h
          have hbody : encode x ++ tx = encode y ++ ty :=
            (List.cons.inj (List.cons.inj hshape).2).2
          have henc : encode x = encode y := by
            have htake := congrArg (List.takeWhile isBit) hbody
            simpa only [tx, ty, hscan] using htake
          have hxy : x = y := hinj henc
          subst y
          have ht : tx = ty := by
            exact List.append_cancel_left (by simpa only [henc] using hbody)
          have htail : encodeList encode xs = encodeList encode ys := by
            change Computability.Γ'.bra :: tx = Computability.Γ'.bra :: ty
            rw [ht]
          exact congrArg (x :: ·) (ih htail)

private theorem encodeNat_only_bits (n : ℕ) (c : Alphabet)
    (h : c ∈ encodeNat n) : isBit c = true := by
  simp only [encodeNat, List.mem_map] at h
  obtain ⟨b, _, rfl⟩ := h
  rfl

theorem encodeNatList_injective : Function.Injective (encodeList encodeNat) :=
  encodeList_injective_of_bits encodeNat encodeNat_injective encodeNat_only_bits

theorem encodeBool_injective : Function.Injective encodeBool := by
  intro a b h
  cases a <;> cases b <;> simp [encodeBool] at h ⊢

theorem encodeInt_injective : Function.Injective encodeInt := by
  intro a b h
  have hparts := List.cons.inj (show
      Computability.Γ'.bit (decide (a < 0)) :: encodeNat a.natAbs =
        Computability.Γ'.bit (decide (b < 0)) :: encodeNat b.natAbs from h)
  have hsign : decide (a < 0) = decide (b < 0) := by
    exact Computability.Γ'.bit.inj hparts.1
  have habs : a.natAbs = b.natAbs := encodeNat_injective hparts.2
  have hneg : (a < 0) ↔ (b < 0) := by
    simpa using congrArg (· = true) hsign
  by_cases ha : a < 0
  · exact (Int.natAbs_inj_of_nonpos_of_nonpos
      (le_of_lt ha) (le_of_lt (hneg.mp ha))).mp habs
  · exact (Int.natAbs_inj_of_nonneg_of_nonneg
      (le_of_not_gt ha) (le_of_not_gt (not_congr hneg |>.mp ha))).mp habs

theorem append_marker_inj (marker : Alphabet) :
    ∀ (xs ys xs' ys' : List Alphabet),
      marker ∉ xs →
      marker ∉ xs' →
      xs ++ marker :: ys =
        xs' ++ marker :: ys' →
      xs = xs' ∧ ys = ys' := by
  intro xs
  induction xs with
  | nil =>
      intro ys xs' ys' _ hnone h
      cases xs' with
      | nil =>
          exact ⟨rfl, (List.cons.inj h).2⟩
      | cons a as =>
          have ha : a ≠ marker := by
            intro heq
            exact hnone (by simp [heq])
          exact False.elim (ha (List.cons.inj h).1.symm)
  | cons a as ih =>
      intro ys xs' ys' hnone hnone' h
      cases xs' with
      | nil =>
          have ha : a ≠ marker := by
            intro heq
            exact hnone (by simp [heq])
          exact False.elim (ha (List.cons.inj h).1)
      | cons b bs =>
          obtain ⟨hab, htail⟩ := List.cons.inj h
          subst b
          have hleft : marker ∉ as := by
            intro hm
            exact hnone (by simp [hm])
          have hright : marker ∉ bs := by
            intro hm
            exact hnone' (by simp [hm])
          obtain ⟨hxs, hys⟩ := ih ys bs ys' hleft hright htail
          exact ⟨congrArg (a :: ·) hxs, hys⟩

/-- A comma-free, injective first field makes the bracketed pair encoding
injective when the second field encoding is injective. -/
theorem encodePair_injective_of_noComma
    {α β : Type} (encodeA : α → List Alphabet)
    (encodeB : β → List Alphabet)
    (hinjA : Function.Injective encodeA)
    (hinjB : Function.Injective encodeB)
    (hcomma : ∀ a, Computability.Γ'.comma ∉ encodeA a) :
    Function.Injective (encodePair encodeA encodeB) := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  simp only [encodePair, List.cons_append,
    List.append_assoc] at h
  have htail := (List.cons.inj h).2
  obtain ⟨ha, hb⟩ := append_marker_inj Computability.Γ'.comma
    (encodeA a) (encodeB b ++ [Computability.Γ'.ket])
    (encodeA a') (encodeB b' ++ [Computability.Γ'.ket])
    (hcomma a) (hcomma a') htail
  exact Prod.ext (hinjA ha) (hinjB (List.append_cancel_right hb))

private theorem comma_not_mem_encodeNat (n : ℕ) :
    Computability.Γ'.comma ∉ encodeNat n := by
  simp [encodeNat]

private theorem comma_not_mem_encodeInt (z : ℤ) :
    Computability.Γ'.comma ∉ encodeInt z := by
  simp [encodeInt, comma_not_mem_encodeNat]

private theorem comma_not_mem_encodeBits (bits : List Bool) :
    Computability.Γ'.comma ∉ encodeBits bits := by
  simp [encodeBits]

theorem encodeBitPair_injective : Function.Injective encodeBitPair :=
  encodePair_injective_of_noComma encodeBits encodeBits
    encodeBits_injective encodeBits_injective comma_not_mem_encodeBits

theorem encodeRat_injective : Function.Injective encodeRat := by
  intro a b h
  have hpair : (a.num, a.den) = (b.num, b.den) :=
    encodePair_injective_of_noComma encodeInt encodeNat
      encodeInt_injective encodeNat_injective
      comma_not_mem_encodeInt h
  exact Rat.ext (congrArg Prod.fst hpair) (congrArg Prod.snd hpair)

private def ratPayload (q : ℚ) : List Alphabet :=
  [Computability.Γ'.bra] ++ encodeInt q.num ++
    [Computability.Γ'.comma] ++ encodeNat q.den

private theorem encodeRat_eq_payload (q : ℚ) :
    encodeRat q = ratPayload q ++ [Computability.Γ'.ket] := by
  simp [encodeRat, encodePair, ratPayload, List.append_assoc]

private theorem ket_not_mem_ratPayload (q : ℚ) :
    Computability.Γ'.ket ∉ ratPayload q := by
  simp [ratPayload, encodeInt, encodeNat]

private theorem encodeList_injective_of_terminal
    {α : Type} (encode payload : α → List Alphabet)
    (suffix : List Alphabet)
    (hinj : Function.Injective encode)
    (hterminal : ∀ a, encode a =
      payload a ++ Computability.Γ'.ket :: suffix)
    (hfree : ∀ a, Computability.Γ'.ket ∉ payload a) :
    Function.Injective (encodeList encode) := by
  intro xs ys h
  induction xs generalizing ys with
  | nil =>
      cases ys with
      | nil => rfl
      | cons y ys => simp [encodeList] at h
  | cons x xs ih =>
      cases ys with
      | nil => simp [encodeList] at h
      | cons y ys =>
          let tx := xs.flatMap (fun a => Computability.Γ'.comma :: encode a)
          let ty := ys.flatMap (fun a => Computability.Γ'.comma :: encode a)
          change Computability.Γ'.bra ::
              (Computability.Γ'.comma :: ((encode x ++ tx) ++ [Computability.Γ'.ket])) =
            Computability.Γ'.bra ::
              (Computability.Γ'.comma :: ((encode y ++ ty) ++ [Computability.Γ'.ket])) at h
          have hbody : encode x ++ tx = encode y ++ ty :=
            List.append_cancel_right (List.cons.inj (List.cons.inj h).2).2
          rw [hterminal x, hterminal y] at hbody
          have hsplit : payload x ++ Computability.Γ'.ket :: (suffix ++ tx) =
              payload y ++ Computability.Γ'.ket :: (suffix ++ ty) := by
            simpa only [List.append_assoc, List.cons_append] using hbody
          obtain ⟨hp, hrest⟩ := append_marker_inj Computability.Γ'.ket
            (payload x) (suffix ++ tx) (payload y) (suffix ++ ty)
            (hfree x) (hfree y) hsplit
          have ht : tx = ty := List.append_cancel_left hrest
          have hxy : x = y := hinj (by rw [hterminal x, hterminal y, hp])
          subst y
          have htail : encodeList encode xs = encodeList encode ys := by
            change Computability.Γ'.bra :: (tx ++ [Computability.Γ'.ket]) =
              Computability.Γ'.bra :: (ty ++ [Computability.Γ'.ket])
            rw [ht]
          exact congrArg (x :: ·) (ih htail)

/-- A bracketed list of terminal-delimited elements is self-delimiting: no
encoded list can be a proper prefix of another encoded list. -/
theorem encodeList_prefix_cancel_of_terminal
    {α : Type} (encode payload : α → List Alphabet)
    (suffix : List Alphabet)
    (hinj : Function.Injective encode)
    (hterminal : ∀ a, encode a =
      payload a ++ Computability.Γ'.ket :: suffix)
    (hfree : ∀ a, Computability.Γ'.ket ∉ payload a) :
    ∀ (xs ys : List α) (tail₁ tail₂ : List Alphabet),
      encodeList encode xs ++ tail₁ = encodeList encode ys ++ tail₂ →
      xs = ys ∧ tail₁ = tail₂ := by
  intro xs
  induction xs with
  | nil =>
      intro ys tail₁ tail₂ h
      cases ys with
      | nil =>
          exact ⟨rfl, List.append_cancel_left h⟩
      | cons y ys =>
          simp [encodeList] at h
  | cons x xs ih =>
      intro ys tail₁ tail₂ h
      cases ys with
      | nil => simp [encodeList] at h
      | cons y ys =>
          let tx := (xs.flatMap (fun z => Computability.Γ'.comma :: encode z) ++
            [Computability.Γ'.ket]) ++ tail₁
          let ty := (ys.flatMap (fun z => Computability.Γ'.comma :: encode z) ++
            [Computability.Γ'.ket]) ++ tail₂
          have hshape : Computability.Γ'.bra ::
              (Computability.Γ'.comma :: (encode x ++ tx)) =
            Computability.Γ'.bra ::
              (Computability.Γ'.comma :: (encode y ++ ty)) := by
            simpa [encodeList, tx, ty, List.append_assoc] using h
          have hbody : encode x ++ tx = encode y ++ ty :=
            (List.cons.inj (List.cons.inj hshape).2).2
          rw [hterminal x, hterminal y] at hbody
          have hsplit : payload x ++ Computability.Γ'.ket :: (suffix ++ tx) =
              payload y ++ Computability.Γ'.ket :: (suffix ++ ty) := by
            simpa only [List.append_assoc, List.cons_append] using hbody
          obtain ⟨hp, hrest⟩ := append_marker_inj Computability.Γ'.ket
            (payload x) (suffix ++ tx) (payload y) (suffix ++ ty)
            (hfree x) (hfree y) hsplit
          have ht : tx = ty := List.append_cancel_left hrest
          have hxy : x = y := hinj (by rw [hterminal x, hterminal y, hp])
          subst y
          have htail : encodeList encode xs ++ tail₁ =
              encodeList encode ys ++ tail₂ := by
            change Computability.Γ'.bra :: tx = Computability.Γ'.bra :: ty
            rw [ht]
          obtain ⟨hxs, htails⟩ := ih ys tail₁ tail₂ htail
          exact ⟨congrArg (x :: ·) hxs, htails⟩

/-- Framing a self-delimiting element encoding makes a self-delimiting list
encoding, independently of the element's internal delimiters. -/
theorem encodeList_prefix_cancel_of_element
    {α : Type} (encode : α → List Alphabet)
    (hcancel : ∀ (a b : α) (tail₁ tail₂ : List Alphabet),
      encode a ++ tail₁ = encode b ++ tail₂ →
      a = b ∧ tail₁ = tail₂) :
    ∀ (xs ys : List α) (tail₁ tail₂ : List Alphabet),
      encodeList encode xs ++ tail₁ = encodeList encode ys ++ tail₂ →
      xs = ys ∧ tail₁ = tail₂ := by
  intro xs
  induction xs with
  | nil =>
      intro ys tail₁ tail₂ h
      cases ys with
      | nil => exact ⟨rfl, List.append_cancel_left h⟩
      | cons y ys => simp [encodeList] at h
  | cons x xs ih =>
      intro ys tail₁ tail₂ h
      cases ys with
      | nil => simp [encodeList] at h
      | cons y ys =>
          let tx := (xs.flatMap (fun z => Computability.Γ'.comma :: encode z) ++
            [Computability.Γ'.ket]) ++ tail₁
          let ty := (ys.flatMap (fun z => Computability.Γ'.comma :: encode z) ++
            [Computability.Γ'.ket]) ++ tail₂
          have hshape : Computability.Γ'.bra ::
              (Computability.Γ'.comma :: (encode x ++ tx)) =
            Computability.Γ'.bra ::
              (Computability.Γ'.comma :: (encode y ++ ty)) := by
            simpa [encodeList, tx, ty, List.append_assoc] using h
          have hbody : encode x ++ tx = encode y ++ ty :=
            (List.cons.inj (List.cons.inj hshape).2).2
          obtain ⟨hxy, ht⟩ := hcancel x y tx ty hbody
          subst y
          have htail : encodeList encode xs ++ tail₁ =
              encodeList encode ys ++ tail₂ := by
            change Computability.Γ'.bra :: tx = Computability.Γ'.bra :: ty
            rw [ht]
          obtain ⟨hxs, htails⟩ := ih ys tail₁ tail₂ htail
          exact ⟨congrArg (x :: ·) hxs, htails⟩

theorem encodeRatList_injective : Function.Injective (encodeList encodeRat) :=
  encodeList_injective_of_terminal encodeRat ratPayload []
    encodeRat_injective encodeRat_eq_payload ket_not_mem_ratPayload

/-- A rational row is self-delimiting, even when followed by more symbols. -/
theorem encodeRatList_prefix_cancel
    (first second : List ℚ)
    (tail₁ tail₂ : List Alphabet)
    (h : encodeList encodeRat first ++ tail₁ =
      encodeList encodeRat second ++ tail₂) :
    first = second ∧ tail₁ = tail₂ :=
  encodeList_prefix_cancel_of_terminal encodeRat ratPayload []
    encodeRat_injective encodeRat_eq_payload ket_not_mem_ratPayload
    first second tail₁ tail₂ h

/-- Nested rational rows have an injective public list encoding. -/
theorem encodeRatListList_injective :
    Function.Injective (encodeList (encodeList encodeRat)) := by
  intro first second h
  exact (encodeList_prefix_cancel_of_element
    (encodeList encodeRat) encodeRatList_prefix_cancel
    first second [] [] (by simpa using h)).1

/-- The fixed rational-coordinate encoding distinguishes exact values of a
presentation, including a zero-dimensional coordinate space. -/
theorem encodeValue_injective {d : ℕ} (P : Presentation d) :
    Function.Injective (encodeValue P) := by
  intro x y h
  apply P.coordinates.injective
  apply List.ofFn_injective
  exact encodeRatList_injective h

private theorem encodeValue_prefix_cancel {d : ℕ} (P : Presentation d)
    (a b : P.K) (tail₁ tail₂ : List Alphabet)
    (h : encodeValue P a ++ tail₁ = encodeValue P b ++ tail₂) :
    a = b ∧ tail₁ = tail₂ := by
  have hcode := encodeList_prefix_cancel_of_terminal
    encodeRat ratPayload [] encodeRat_injective
    encodeRat_eq_payload ket_not_mem_ratPayload
    (List.ofFn (P.coordinates a)) (List.ofFn (P.coordinates b))
    tail₁ tail₂ h
  exact ⟨P.coordinates.injective (List.ofFn_injective hcode.1), hcode.2⟩

/-- Lists of exact values inherit the fixed presentation's self-delimiting
serialization. This makes their three-bit representation a `BitEncoding`. -/
theorem encodeValueList_injective {d : ℕ} (P : Presentation d) :
    Function.Injective (encodeList (encodeValue P)) := by
  intro xs ys h
  exact (encodeList_prefix_cancel_of_element (encodeValue P)
    (encodeValue_prefix_cancel P) xs ys [] [] (by simpa using h)).1

theorem encodeRecoveryInput_injective {d : ℕ} (P : Presentation d) :
    Function.Injective (encodeRecoveryInput P) :=
  encodePair_injective_of_noComma encodeBits
    (encodeList (encodeValue P)) encodeBits_injective
    (encodeValueList_injective P) comma_not_mem_encodeBits

private theorem encodeFin_injective {e : ℕ} :
    Function.Injective (fun edge : Fin e => encodeNat edge.val) := by
  intro a b h
  exact Fin.ext (encodeNat_injective h)

private theorem encodeFinList_injective {e : ℕ} :
    Function.Injective
      (encodeList (fun edge : Fin e => encodeNat edge.val)) :=
  encodeList_injective_of_bits
    (fun edge : Fin e => encodeNat edge.val) encodeFin_injective
    (fun edge c h => encodeNat_only_bits edge.val c h)

theorem encodeRow_injective {e : ℕ} : Function.Injective (encodeRow (e := e)) := by
  intro a b h
  have hpair : (a.label, a.ports) = (b.label, b.ports) :=
    encodePair_injective_of_noComma encodeNat
      (encodeList (fun edge : Fin e => encodeNat edge.val))
      encodeNat_injective encodeFinList_injective
      comma_not_mem_encodeNat h
  cases a
  cases b
  cases hpair
  rfl

private def rowPayload {e : ℕ} (row : Row e) : List Alphabet :=
  [Computability.Γ'.bra] ++ encodeNat row.label ++
    [Computability.Γ'.comma, Computability.Γ'.bra] ++
    row.ports.flatMap (fun edge => Computability.Γ'.comma :: encodeNat edge.val)

private theorem encodeRow_eq_payload {e : ℕ} (row : Row e) :
    encodeRow row = rowPayload row ++
      [Computability.Γ'.ket, Computability.Γ'.ket] := by
  simp [encodeRow, encodePair, encodeList, rowPayload, List.append_assoc]

private theorem ket_not_mem_rowPayload {e : ℕ} (row : Row e) :
    Computability.Γ'.ket ∉ rowPayload row := by
  simp [rowPayload, encodeNat, List.mem_flatMap]

theorem encodeRowList_injective {e : ℕ} :
    Function.Injective (encodeList (encodeRow (e := e))) :=
  encodeList_injective_of_terminal encodeRow rowPayload
    [Computability.Γ'.ket] encodeRow_injective
    encodeRow_eq_payload ket_not_mem_rowPayload

private theorem encodeRowList_prefix_cancel {e : ℕ}
    (xs ys : List (Row e)) (tail₁ tail₂ : List Alphabet)
    (h : encodeList encodeRow xs ++ tail₁ =
      encodeList encodeRow ys ++ tail₂) :
    xs = ys ∧ tail₁ = tail₂ :=
  encodeList_prefix_cancel_of_terminal encodeRow rowPayload
    [Computability.Γ'.ket] encodeRow_injective
    encodeRow_eq_payload ket_not_mem_rowPayload xs ys tail₁ tail₂ h

private theorem encodeRawCode_format (code : RawCode) :
    encodeRawCode code = Computability.Γ'.bra ::
      (encodeNat code.edgeCount ++ Computability.Γ'.comma ::
        (encodeList encodeRow code.left ++ Computability.Γ'.comma ::
          (encodeList encodeRow code.right ++ [Computability.Γ'.ket]))) := by
  simp [encodeRawCode, List.append_assoc]

/-- The serialized raw instance determines the edge count and both ordered
vertex-row lists. -/
theorem encodeRawCode_injective : Function.Injective encodeRawCode := by
  intro a b h
  cases a with
  | mk e left right =>
      cases b with
      | mk e' left' right' =>
          rw [encodeRawCode_format, encodeRawCode_format] at h
          have hbody := (List.cons.inj h).2
          obtain ⟨hnat, htail⟩ := append_marker_inj Computability.Γ'.comma
            (encodeNat e)
            (encodeList encodeRow left ++ Computability.Γ'.comma ::
              (encodeList encodeRow right ++ [Computability.Γ'.ket]))
            (encodeNat e')
            (encodeList encodeRow left' ++ Computability.Γ'.comma ::
              (encodeList encodeRow right' ++ [Computability.Γ'.ket]))
            (comma_not_mem_encodeNat e) (comma_not_mem_encodeNat e') hbody
          have he : e = e' := encodeNat_injective hnat
          subst e'
          obtain ⟨hl, hrightTail⟩ := encodeRowList_prefix_cancel
            left left'
            (Computability.Γ'.comma ::
              (encodeList encodeRow right ++ [Computability.Γ'.ket]))
            (Computability.Γ'.comma ::
              (encodeList encodeRow right' ++ [Computability.Γ'.ket]))
            htail
          have hr : right = right' := by
            apply encodeRowList_injective
            exact List.append_cancel_right (List.cons.inj hrightTail).2
          subst left'
          subst right'
          rfl

theorem encodePlaneInput_injective {d : ℕ} (P : Presentation d) :
    Function.Injective (encodePlaneInput P) := by
  intro a b h
  apply Subtype.ext
  exact encodeRawCode_injective h

end Undec.Core.Holant.Statement
