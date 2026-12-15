module

public import Undec.Network.Pictures
public import SmallPresentation.SmallCancellationGeometryIdentityPlanarity

/-! Literal plane pictures for words trivial in a presentation with duality. -/

@[expose] public section

namespace Undec.Network.Caps

open SmallPresentationStatements.RelationCoordinates
open SmallPresentationStatements.RelativeSmallCancellation.Geometry
open Undec.Core.Holant.Source

noncomputable section

variable {A : Type}

/-- Reverse the order of a word and replace each letter by its dual. -/
def inverseWord (dual : A → A) (word : List A) : List A :=
  word.reverse.map dual

/-- The relator words available at vertices, in both orientations. -/
def orientedRelators (dual : A → A) (relations : Set (List A)) : Set (List A) :=
  relations ∪ inverseWord dual '' relations

/-- Relations making each dual letter the inverse of its partner. -/
def dualityRelations (dual : A → A) : Set (List A) :=
  Set.range (fun a => [a, dual a])

/-- View each typed letter as a positive generator in the free group. -/
def positiveWord (word : List A) : List (SignedLetter A) :=
  word.map fun a => (a, true)

/-- The free-group value of a word on an alphabet with duality. The duality
laws hold after passing to the presented group. -/
def freeWord (word : List A) : FreeGroup A := FreeGroup.mk (positiveWord word)

/-- The relators of the presentation include the displayed duality laws. -/
def presentationRelators (dual : A → A) (relations : Set (List A)) : Set (FreeGroup A) :=
  Set.range (fun r : {r // r ∈ relations ∪ dualityRelations dual} => freeWord r.val)

/-- The literal word evaluated in the alphabet's presented group. -/
def wordValue (dual : A → A) (relations : Set (List A)) (word : List A) :
    PresentedGroup (presentationRelators dual relations) :=
  PresentedGroup.mk _ (freeWord word)

private def interpretLetter (dual : A → A) (letter : SignedLetter A) : A :=
  if letter.2 then letter.1 else dual letter.1

private theorem interpretLetter_reverseLetter (dual : A → A) (hdual : Function.Involutive dual)
    (a : SignedLetter A) : interpretLetter dual (reverseLetter a) = dual (interpretLetter dual a) := by
  obtain ⟨a, sign⟩ := a
  cases sign <;> simp [interpretLetter, reverseLetter, hdual a]

private theorem interpret_orientedWord (dual : A → A) (word : List A) (sign : Bool) :
    (IdentityBoundary.orientedWord (positiveWord word) sign).map (interpretLetter dual) =
      if sign then word else inverseWord dual word := by
  cases sign <;> simp [IdentityBoundary.orientedWord, positiveWord, interpretLetter,
    FreeGroup.invRev, inverseWord, List.map_map, Function.comp_def]

private theorem oriented_bigons (dual : A → A) (hdual : Function.Involutive dual)
    (a : A) : inverseWord dual [a, dual a] = [a, dual a] := by
  simp [inverseWord, hdual a]

/-- A dart holds an exact word position at its vertex. -/
abbrev Dart {I : Type} (words : I → List A) := Σ vertex, Fin (words vertex).length

def dartLetter {I : Type} (words : I → List A) (dart : Dart words) : A :=
  (words dart.1).get dart.2

def turn {I : Type} (words : I → List A) : Equiv.Perm (Dart words) :=
  Equiv.sigmaCongrRight fun vertex => finRotate (words vertex).length

/-- A spherical ribbon map with a literal cyclic order at each indexed vertex. -/
structure IndexedPicture {I : Type} [Fintype I] (dual : A → A) (words : I → List A) where
  ribbon : RibbonMap (Dart words)
  rotation_eq : ribbon.rotation = turn words
  letter_pair : ∀ dart, dartLetter words (ribbon.edge dart) = dual (dartLetter words dart)
  euler : ribbon.EulerEquality

/-- A literal cap picture includes a specified first corner at the hub. -/
structure Picture (dual : A → A) (allowed : Set (List A)) (hubWord : List A) where
  Vertex : Type
  finiteVertex : Fintype Vertex
  words : Vertex → List A
  hub : Vertex
  hub_word : words hub = hubWord
  internal : ∀ vertex ≠ hub, words vertex ∈ allowed
  drawing : letI := finiteVertex; IndexedPicture dual words

private def relabelRibbon {D E : Type} (P : RibbonMap D) (e : D ≃ E) : RibbonMap E where
  edge := e.permCongr P.edge
  edge_involutive x := by
    obtain ⟨d, rfl⟩ := e.surjective x
    change e (P.edge (e.symm (e (P.edge (e.symm (e d)))))) = e d
    rw [e.symm_apply_apply, e.symm_apply_apply, P.edge_involutive]
  edge_ne x := by
    obtain ⟨d, rfl⟩ := e.surjective x
    change e (P.edge (e.symm (e d))) ≠ e d
    rw [e.symm_apply_apply]
    exact e.injective.ne (P.edge_ne d)
  rotation := e.permCongr P.rotation

private theorem relabelRibbon_edge {D E : Type} (P : RibbonMap D) (e : D ≃ E) (x : D) :
    (relabelRibbon P e).edge (e x) = e (P.edge x) := by
  change e (P.edge (e.symm (e x))) = e (P.edge x)
  rw [e.symm_apply_apply]

private theorem relabelRibbon_rotation {D E : Type} (P : RibbonMap D) (e : D ≃ E) (x : D) :
    (relabelRibbon P e).rotation (e x) = e (P.rotation x) := by
  change e (P.rotation (e.symm (e x))) = e (P.rotation x)
  rw [e.symm_apply_apply]

private theorem relabelRibbon_euler {D E : Type} [Finite D] [Finite E]
    (P : RibbonMap D) (e : D ≃ E) (he : P.EulerEquality) : (relabelRibbon P e).EulerEquality :=
  (P.relabel_euler_iff (relabelRibbon P e) e
    (fun x => (relabelRibbon_edge P e x).symm)
    (fun x => (relabelRibbon_rotation P e x).symm)).mp he

private theorem rotate_cast {n m : ℕ} (h : n = m) (i : Fin n) :
    finRotate m (i.cast h) = (finRotate n i).cast h := by
  subst m
  rfl

private def sequenceWords {J : Type} (dual : A → A) (rows : J → List (SignedLetter A))
    (sequence : Peiffer.Sequence (FreeGroup A) J) (i : Fin sequence.length) : List A :=
  (IdentityBoundary.orientedWord (rows sequence[i].1.2) sequence[i].2).map (interpretLetter dual)

private def sequenceCorners {J : Type} (dual : A → A) (rows : J → List (SignedLetter A))
    (sequence : Peiffer.Sequence (FreeGroup A) J) :
    Dart (sequenceWords dual rows sequence) ≃ IdentityBoundary.DiscDarts rows sequence :=
  (Equiv.sigmaCongrRight (fun i => finCongr (show
    (sequenceWords dual rows sequence i).length =
      (IdentityBoundary.orientedWord (rows sequence[i].1.2) sequence[i].2).length from
        List.length_map (interpretLetter dual))))
    |>.trans (IdentityBoundary.discCornerEquiv rows sequence)

private def sequencePicture {J : Type} (dual : A → A) (hdual : Function.Involutive dual)
    (rows : J → List (SignedLetter A)) (sequence : Peiffer.Sequence (FreeGroup A) J)
    (he : Peiffer.evaluation (fun i => FreeGroup.mk (rows i)) sequence = 1) :
    IndexedPicture dual (sequenceWords dual rows sequence) := by
  let paths := IdentityBoundary.chosenSection A
  let P := IdentityBoundary.relatorRibbon paths rows sequence he
  let e := sequenceCorners dual rows sequence
  have hread (d : Dart (sequenceWords dual rows sequence)) :
      dartLetter (sequenceWords dual rows sequence) d =
        interpretLetter dual (IdentityBoundary.discRead paths rows sequence (e d)) := by
    obtain ⟨i, p⟩ := d
    let q := p.cast (List.length_map (interpretLetter dual))
    change (sequenceWords dual rows sequence i).get p =
      interpretLetter dual (IdentityBoundary.discRead paths rows sequence (IdentityBoundary.discAt rows sequence i q))
    rw [IdentityBoundary.discRead_at]
    exact List.getElem_map (interpretLetter dual)
  refine ⟨relabelRibbon P e.symm, ?_, ?_, relabelRibbon_euler P e.symm
    (IdentityBoundary.relatorRibbon_euler paths rows sequence he)⟩
  · apply Equiv.ext
    intro d
    apply e.injective
    change e (e.symm (P.rotation (e d))) = e (turn (sequenceWords dual rows sequence) d)
    rw [e.apply_symm_apply]
    obtain ⟨i, p⟩ := d
    have hlen : (sequenceWords dual rows sequence i).length =
        (IdentityBoundary.orientedWord (rows sequence[i].1.2) sequence[i].2).length :=
      List.length_map (interpretLetter dual)
    change IdentityBoundary.discRotation rows sequence (IdentityBoundary.discAt rows sequence i (p.cast hlen)) =
      IdentityBoundary.discAt rows sequence i ((finRotate _ p).cast hlen)
    rw [IdentityBoundary.discRotation_at]
    exact congrArg (IdentityBoundary.discAt rows sequence i) (rotate_cast hlen p)
  · intro d
    rw [hread, hread]
    change interpretLetter dual (IdentityBoundary.discRead paths rows sequence (e (e.symm (P.edge (e d))))) =
      dual (interpretLetter dual (IdentityBoundary.discRead paths rows sequence (e d)))
    rw [e.apply_symm_apply, IdentityBoundary.relatorRibbon_edge_read, interpretLetter_reverseLetter dual hdual]

private theorem exists_inverse_sequence {J : Type} (rel : J → FreeGroup A) (g : FreeGroup A)
    (h : PresentedGroup.mk (Set.range rel) g = 1) :
    ∃ sequence : Peiffer.Sequence (FreeGroup A) J, Peiffer.evaluation rel sequence = g⁻¹ := by
  have hnormal : g ∈ Relations rel := PresentedGroup.mk_eq_one_iff.mp h
  have hmem := (Relations rel).inv_mem hnormal
  rw [← conjugateEvaluation_range] at hmem
  obtain ⟨word, hword⟩ := hmem
  induction word using Quot.inductionOn with
  | h sequence =>
      exact ⟨sequence, (Peiffer.evaluation_mk rel sequence).trans hword⟩

private def includeOccurrence {J : Type} (a : Peiffer.Occurrence (FreeGroup A) J) :
    Peiffer.Occurrence (FreeGroup A) (Option J) :=
  ((a.1.1, some a.1.2), a.2)

private theorem marked_evaluation {J : Type}
    (rel : J → FreeGroup A) (hub : FreeGroup A)
    (sequence : Peiffer.Sequence (FreeGroup A) J) (he : Peiffer.evaluation rel sequence = hub⁻¹) :
    Peiffer.evaluation (fun j => j.elim hub rel)
      (((1, none), true) :: sequence.map includeOccurrence) = 1 := by
  have ht : Peiffer.evaluation (fun j => j.elim hub rel) (sequence.map includeOccurrence) =
      Peiffer.evaluation rel sequence := by
    clear he
    induction sequence with
    | nil => rfl
    | cons a tail ih =>
        simp only [Peiffer.evaluation, List.map_cons, List.prod_cons] at ih ⊢
        rw [ih]
        rfl
  change Peiffer.term (fun j : Option J => j.elim hub rel) ((1, none), true) *
    Peiffer.evaluation _ (sequence.map includeOccurrence) = 1
  rw [ht, he]
  simp [Peiffer.term]

private theorem interpreted_relator (dual : A → A) (hdual : Function.Involutive dual)
    (relations : Set (List A)) {word : List A} (hw : word ∈ relations ∪ dualityRelations dual)
    (sign : Bool) :
    (IdentityBoundary.orientedWord (positiveWord word) sign).map (interpretLetter dual) ∈
      orientedRelators dual relations ∪ dualityRelations dual := by
  rw [interpret_orientedWord]
  rcases hw with hr | ⟨a, rfl⟩
  · cases sign
    · exact Or.inl (Or.inr ⟨word, hr, rfl⟩)
    · exact Or.inl (Or.inl hr)
  · cases sign
    · simpa [oriented_bigons dual hdual a] using
        (show [a, dual a] ∈ orientedRelators dual relations ∪ dualityRelations dual from
          Or.inr ⟨a, rfl⟩)
    · exact Or.inr ⟨a, rfl⟩

/-- The normal-closure proof gives a literal spherical picture, initially
including the two-letter duality relators. -/
theorem picture_with_duality_of_trivial (dual : A → A) (hdual : Function.Involutive dual)
    (relations : Set (List A)) (word : List A) (hword : wordValue dual relations word = 1) :
    Nonempty (Picture dual (orientedRelators dual relations ∪ dualityRelations dual) word) := by
  let J := {r // r ∈ relations ∪ dualityRelations dual}
  let rel : J → FreeGroup A := fun j => freeWord j.val
  have hv : PresentedGroup.mk (Set.range rel) (freeWord word) = 1 := hword
  obtain ⟨seq, hseq⟩ := exists_inverse_sequence rel (freeWord word) hv
  let rows : Option J → List (SignedLetter A) := fun i => positiveWord (i.elim word Subtype.val)
  let marked : Peiffer.Sequence (FreeGroup A) (Option J) :=
    ((1, none), true) :: seq.map includeOccurrence
  have he : Peiffer.evaluation (fun i => FreeGroup.mk (rows i)) marked = 1 := by
    have hr : (fun i => FreeGroup.mk (rows i)) = fun i => i.elim (freeWord word) rel := by
      funext i
      cases i <;> rfl
    rw [hr]
    exact marked_evaluation rel (freeWord word) seq hseq
  let hub : Fin marked.length := ⟨0, by simp [marked]⟩
  have hhub : sequenceWords dual rows marked hub = word := by
    change (IdentityBoundary.orientedWord (positiveWord word) true).map (interpretLetter dual) = word
    rw [interpret_orientedWord]
    rfl
  refine ⟨⟨Fin marked.length, inferInstance, sequenceWords dual rows marked, hub, hhub, ?_,
    sequencePicture dual hdual rows marked he⟩⟩
  intro i hi
  refine Fin.cases (fun hn => (hn rfl).elim) ?_ i hi
  intro j _
  let k : Fin seq.length := j.cast (List.length_map includeOccurrence)
  have hat : marked[j.succ] = includeOccurrence seq[k] := by
    change (seq.map includeOccurrence).get j = includeOccurrence (seq.get k)
    exact List.getElem_map includeOccurrence
  rw [sequenceWords, hat]
  exact interpreted_relator dual hdual relations seq[k].1.2.property seq[k].2

private theorem preserves_surviving_darts {D : Type} (r : Equiv.Perm D) {a b : D}
    (hab : r a = b) (hba : r b = a) (d : D) :
    (r d ≠ a ∧ r d ≠ b) ↔ (d ≠ a ∧ d ≠ b) := by
  have ha : r d ≠ a ↔ d ≠ b := by simp only [← hba, r.injective.ne_iff]
  have hb : r d ≠ b ↔ d ≠ a := by simp only [← hab, r.injective.ne_iff]
  rw [ha, hb, and_comm]

private theorem suppress_labelled_twoCycle {D : Type} [Finite D]
    (P : RibbonMap D) (heuler : P.EulerEquality)
    (dual : A → A) (hdual : Function.Involutive dual) (label : D → A)
    (hlabel : ∀ d, label (P.edge d) = dual (label d)) {a b : D} (hne : a ≠ b)
    (hab : P.rotation a = b) (hba : P.rotation b = a) (hlab : label b = dual (label a)) :
    ∃ Q : RibbonMap {d : D // d ≠ a ∧ d ≠ b},
      Q.EulerEquality ∧
      (∀ d, (Q.rotation d).val = P.rotation d.val) ∧
      (∀ d, label (Q.edge d).val = dual (label d.val)) := by
  by_cases hp : P.edge a = b
  · have hp' : P.edge b = a := hp ▸ P.edge_involutive a
    let keeps := fun d : D => d ≠ a ∧ d ≠ b
    have hedge : ∀ d, keeps (P.edge d) ↔ keeps d := preserves_surviving_darts P.edge hp hp'
    have hrotation : ∀ d, keeps (P.rotation d) ↔ keeps d :=
      preserves_surviving_darts P.rotation hab hba
    let Q := P.restrict keeps hedge hrotation
    let := Fintype.ofFinite D
    exact ⟨Q, P.restrict_euler keeps hedge hrotation heuler, fun _ => rfl, fun d => hlabel d.val⟩
  let C : DegreeTwoVertex P := ⟨a, b, hne, hab, hba, hp⟩
  let B := C.dualBigon
  let e := C.dartEquiv
  let Q := relabelRibbon C.suppress e
  refine ⟨Q, relabelRibbon_euler C.suppress e (C.euler_iff.mpr heuler), ?_, ?_⟩
  · intro d
    obtain ⟨old, rfl⟩ := e.surjective d
    rw [show Q.rotation (e old) = e (C.suppress.rotation old) from relabelRibbon_rotation _ _ _]
    exact C.rotation_val old
  · intro d
    obtain ⟨old, rfl⟩ := e.surjective d
    rw [show Q.edge (e old) = e (C.suppress.edge old) from relabelRibbon_edge _ _ _]
    change label (B.edge old).val = dual (label old.val)
    have hj : label (P.edge b) = dual (label (P.edge a)) := by
      rw [hlabel b, hlabel a, hlab]
    by_cases ha : old.val = P.edge a
    · have h : old = B.leftDart := Subtype.ext ha
      rw [h, B.edge_leftDart]
      exact hj
    by_cases hb : old.val = P.edge b
    · have h : old = B.rightDart := Subtype.ext hb
      rw [h, B.edge_rightDart]
      change label (P.edge a) = dual (label (P.edge b))
      rw [hj, hdual]
    rw [B.edge_val_of_ne old ha hb]
    exact hlabel old.val

private def withoutVertex {I : Type} (words : I → List A) (vertex : I) :
    {i // i ≠ vertex} → List A := fun i => words i.val

private def cornerAt {I : Type} (words : I → List A) (vertex : I)
    (h : (words vertex).length = 2) (n : Fin 2) : Dart words :=
  ⟨vertex, n.cast h.symm⟩

private def remainingCorners {I : Type} (words : I → List A) (vertex : I)
    (h : (words vertex).length = 2) :
    Dart (withoutVertex words vertex) ≃
      {dart : Dart words // dart ≠ cornerAt words vertex h 0 ∧ dart ≠ cornerAt words vertex h 1} where
  toFun dart :=
    ⟨⟨dart.1.val, dart.2⟩, fun he => dart.1.property (congrArg Sigma.fst he),
      fun he => dart.1.property (congrArg Sigma.fst he)⟩
  invFun dart :=
    ⟨⟨dart.val.1, by
      rcases dart with ⟨⟨i, p⟩, hp⟩
      intro hi
      change i = vertex at hi
      subst i
      have hlt : p.val < 2 := lt_of_lt_of_eq p.isLt h
      by_cases hz : p.val = 0
      · exact hp.1 (congrArg (Sigma.mk vertex) (Fin.ext hz))
      · have hone : p.val = 1 := by omega
        exact hp.2 (congrArg (Sigma.mk vertex) (Fin.ext hone))⟩, dart.val.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem remove_duality_vertex {I : Type} [Fintype I] (dual : A → A)
    (hdual : Function.Involutive dual) (words : I → List A) (P : IndexedPicture dual words)
    (vertex : I) (letter : A) (hword : words vertex = [letter, dual letter]) :
    letI := Classical.decEq I
    Nonempty (IndexedPicture dual (withoutVertex words vertex)) := by
  classical
  have hlen : (words vertex).length = 2 := by rw [hword]; rfl
  let a := cornerAt words vertex hlen 0
  let b := cornerAt words vertex hlen 1
  let e := remainingCorners words vertex hlen
  have hne : a ≠ b := fun he =>
    Nat.zero_ne_one (congrArg (fun dart : Dart words => dart.2.val) he)
  have hturn : ∀ n : Fin 2, P.ribbon.rotation (cornerAt words vertex hlen n) =
      cornerAt words vertex hlen (finRotate 2 n) := by
    intro n
    rw [P.rotation_eq]
    change (⟨vertex, finRotate _ (n.cast hlen.symm)⟩ : Dart words) =
      ⟨vertex, (finRotate 2 n).cast hlen.symm⟩
    rw [rotate_cast]
  have ha : P.ribbon.rotation a = b := by
    exact (hturn 0).trans (congrArg (cornerAt words vertex hlen) (by decide))
  have hb : P.ribbon.rotation b = a := by
    exact (hturn 1).trans (congrArg (cornerAt words vertex hlen) (by decide))
  have hget (n : ℕ) (hn : n < (words vertex).length) (x : A)
      (hx : (words vertex)[n]? = some x) : (words vertex)[n] = x :=
    Option.some.inj ((List.getElem?_eq_getElem hn).symm.trans hx)
  have hletterA : dartLetter words a = letter := by
    exact hget 0 (by omega) letter (by simp [hword])
  have hletterB : dartLetter words b = dual letter := by
    exact hget 1 (by omega) (dual letter) (by simp [hword])
  obtain ⟨Q, hplanar, hrotation, hlabel⟩ :=
    suppress_labelled_twoCycle P.ribbon P.euler dual hdual (dartLetter words) P.letter_pair
      hne ha hb (hletterB.trans (congrArg dual hletterA.symm))
  refine ⟨⟨relabelRibbon Q e.symm, ?_, ?_, relabelRibbon_euler Q e.symm hplanar⟩⟩
  · apply Equiv.ext
    intro dart
    apply e.injective
    apply Subtype.ext
    change (e (e.symm (Q.rotation (e dart)))).val = (e (turn (withoutVertex words vertex) dart)).val
    rw [e.apply_symm_apply, hrotation, P.rotation_eq]
    rfl
  · intro dart
    change dartLetter words (e (e.symm (Q.edge (e dart)))).val =
      dual (dartLetter words (e dart).val)
    rw [e.apply_symm_apply]
    exact hlabel (e dart)

private def Picture.removeDualityVertex {dual : A → A} {allowed : Set (List A)} {word : List A}
    (P : Picture dual allowed word) (hdual : Function.Involutive dual)
    (vertex : P.Vertex) (hv : vertex ≠ P.hub) (letter : A)
    (hword : P.words vertex = [letter, dual letter]) : Picture dual allowed word := by
  classical
  letI := P.finiteVertex
  let newHub : {i : P.Vertex // i ≠ vertex} := ⟨P.hub, hv.symm⟩
  exact ⟨{i : P.Vertex // i ≠ vertex}, inferInstance, withoutVertex P.words vertex,
    newHub, P.hub_word, fun v hne => P.internal v.val (fun he => hne (Subtype.ext he)),
    Classical.choice (remove_duality_vertex dual hdual P.words P.drawing vertex letter hword)⟩

private theorem eliminate_duality_vertices {dual : A → A} (hdual : Function.Involutive dual)
    {allowed : Set (List A)} {word : List A} (P : Picture dual (allowed ∪ dualityRelations dual) word) :
    Nonempty (Picture dual allowed word) := by
  classical
  by_cases h : ∃ v, v ≠ P.hub ∧ P.words v ∉ allowed
  · obtain ⟨v, hv, hn⟩ := h
    obtain ⟨letter, hword⟩ := (P.internal v hv).resolve_left hn
    exact eliminate_duality_vertices hdual (P.removeDualityVertex hdual v hv letter hword.symm)
  · exact ⟨⟨P.Vertex, P.finiteVertex, P.words, P.hub, P.hub_word,
      fun v hv => Classical.byContradiction (fun hn => h ⟨v, hv, hn⟩), P.drawing⟩⟩
termination_by Nat.card P.Vertex
decreasing_by
  classical
  let := P.finiteVertex
  change Nat.card {i : P.Vertex // i ≠ v} < Nat.card P.Vertex
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_subtype_lt (not_not.mpr rfl)

/-- The caps lemma. A literal trivial word is the marked hub word of a
plane picture whose remaining vertices read the given relators in either
orientation. -/
theorem picture_of_trivial (dual : A → A) (hdual : Function.Involutive dual)
    (relations : Set (List A)) (word : List A) (hword : wordValue dual relations word = 1) :
    Nonempty (Picture dual (orientedRelators dual relations) word) := by
  obtain ⟨picture⟩ := picture_with_duality_of_trivial dual hdual relations word hword
  exact eliminate_duality_vertices hdual picture

/-- Retain the rotation and edge pairing of a ribbon map. -/
def ribbonSystem {D : Type} (P : RibbonMap D) : PermutationSystem D :=
  ⟨P.rotation, P.edge⟩

private def ribbonComponents {D : Type} (P : RibbonMap D) :
    (ribbonSystem P).ComponentQuotient ≃ P.Component :=
  Quotient.congrRight fun _ _ => by
    constructor
    · exact Permutation.eqvGen_map_of_rel id (fun a b h =>
        Relation.EqvGen.rel a b (Or.symm h))
    · exact Permutation.eqvGen_map_of_rel id (fun a b h =>
        Relation.EqvGen.rel a b (Or.symm h))

/-- Package a finite ribbon map for the numbered finite-map construction. -/
def ribbonState {D : Type} [Fintype D] (P : RibbonMap D) : FiniteContractionState where
  carrier := D
  finite := inferInstance
  decEq := Classical.decEq D
  system := ribbonSystem P
  edgeCount := Fintype.card P.Edge

private theorem ribbonState_euler {D : Type} [Fintype D] (P : RibbonMap D)
    (hp : P.EulerEquality) : (ribbonState P).eulerMeasure = 0 := by
  classical
  have hc : (ribbonSystem P).componentCount = Fintype.card P.Component := by
    rw [PermutationSystem.componentCount, Nat.card_congr (ribbonComponents P),
      Nat.card_eq_fintype_card]
  have hv : Permutation.orbitCount P.rotation = Fintype.card P.Vertex := by
    rw [← Permutation.card_orbitQuotient, Nat.card_eq_fintype_card]
  have hf : Permutation.orbitCount (P.rotation * P.edge) = Fintype.card P.Face := by
    have hface := Permutation.orbitCount_conj_equiv (first := P.rotation * P.edge)
      (second := P.face⁻¹) P.edge (fun d => (P.face_symm_apply (P.edge d)).symm)
    rw [Permutation.orbitCount_inv] at hface
    rw [hface, ← Permutation.card_orbitQuotient, Nat.card_eq_fintype_card]
  change 2 * ((ribbonSystem P).componentCount : ℤ) - Permutation.orbitCount P.rotation -
    Permutation.orbitCount (P.rotation * P.edge) + Fintype.card P.Edge = 0
  rw [hc, hv, hf]
  change Fintype.card P.Vertex + Fintype.card P.Face =
    Fintype.card P.Edge + 2 * Fintype.card P.Component at hp
  omega

namespace IndexedPicture

variable {I : Type} [Fintype I] {dual : A → A} {words : I → List A}
variable (P : IndexedPicture dual words)

/-- Number all darts in the core finite-map encoding. -/
def toMapCode : MapCode := (ribbonState P.ribbon).numberedMap

def dartNumber : Dart words ≃ Fin P.toMapCode.dartCount := (ribbonState P.ribbon).numbering

theorem toMapCode_isPlanar : P.toMapCode.IsPlanar :=
  (ribbonState P.ribbon).numberedMap_isPlanar P.ribbon.edge_involutive P.ribbon.edge_ne
    P.ribbon.card_darts (ribbonState_euler P.ribbon P.euler)

theorem rotation_dartNumber (d : Dart words) :
    P.toMapCode.rotation (P.dartNumber d) = P.dartNumber (P.ribbon.rotation d) :=
  (ribbonState P.ribbon).numberedMap_rotation d

theorem pairing_dartNumber (d : Dart words) :
    P.toMapCode.pairing (P.dartNumber d) = P.dartNumber (P.ribbon.edge d) :=
  (ribbonState P.ribbon).numberedMap_pairing d

def numberedLetter (d : Fin P.toMapCode.dartCount) : A := dartLetter words (P.dartNumber.symm d)

theorem numberedLetter_pair (d : Fin P.toMapCode.dartCount) :
    P.numberedLetter (P.toMapCode.pairing d) = dual (P.numberedLetter d) := by
  obtain ⟨dart, rfl⟩ := P.dartNumber.surjective d
  rw [P.pairing_dartNumber]
  simpa [numberedLetter] using P.letter_pair dart

/-- A numbered vertex retains the corner where its literal word begins. -/
def numberedDarts (v : I) : List (Fin P.toMapCode.dartCount) :=
  List.ofFn fun corner : Fin (words v).length => P.dartNumber ⟨v, corner⟩

theorem numberedDarts_word (v : I) : (P.numberedDarts v).map P.numberedLetter = words v := by
  have hletter (dart : Dart words) : P.numberedLetter (P.dartNumber dart) = dartLetter words dart := by
    rw [numberedLetter, Equiv.symm_apply_apply]
  simp only [numberedDarts, List.map_ofFn, Function.comp_def, hletter, dartLetter]
  exact List.ofFn_get (words v)

private theorem numberedDarts_nodup (v : I) : (P.numberedDarts v).Nodup := by
  apply List.nodup_ofFn_ofInjective
  intro a b h
  apply Fin.ext
  exact congrArg (fun dart : Dart words => dart.2.val) (P.dartNumber.injective h)

private theorem numberedDarts_follows (v : I) (dart : Fin P.toMapCode.dartCount)
    (hd : dart ∈ P.numberedDarts v) :
    (P.numberedDarts v).formPerm dart = P.toMapCode.rotation dart := by
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hd
  have hrow := List.formPerm_apply_getElem (P.numberedDarts v) (P.numberedDarts_nodup v)
    i.val (by simp [numberedDarts])
  have hr := P.rotation_dartNumber ⟨v, i⟩
  rw [P.rotation_eq] at hr
  rw [hr]
  simp only [numberedDarts, List.getElem_ofFn, List.length_ofFn] at hrow
  have hi : (finRotate (words v).length i).val = (i.val + 1) % (words v).length := by
    simp [finRotate_apply, Fin.add_def]
  let j : Fin (words v).length := ⟨(i.val + 1) % (words v).length, Nat.mod_lt _ i.pos⟩
  change (P.numberedDarts v).formPerm (P.dartNumber ⟨v, i⟩) = P.dartNumber ⟨v, j⟩ at hrow
  have hj : j = finRotate (words v).length i := Fin.ext hi.symm
  exact hrow.trans (congrArg (fun k => P.dartNumber ⟨v, k⟩) hj)

theorem numberedDarts_vertexRows (vertices : List I) (hn : vertices.Nodup)
    (hc : ∀ v, v ∈ vertices) :
    VertexRows P.toMapCode.rotation (vertices.map P.numberedDarts) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← List.flatMap_def, List.nodup_flatMap]
    refine ⟨fun v _ => P.numberedDarts_nodup v, hn.imp ?_⟩
    intro a b hab dart hfirst hsecond
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp hfirst
    obtain ⟨j, hj⟩ := List.mem_ofFn.mp hsecond
    exact hab (congrArg Sigma.fst (P.dartNumber.injective (hi.trans hj.symm)))
  · intro dart
    obtain ⟨⟨v, i⟩, rfl⟩ := P.dartNumber.surjective dart
    exact List.mem_flatten.mpr
      ⟨P.numberedDarts v, List.mem_map.mpr ⟨v, hc v, rfl⟩, List.mem_ofFn.mpr ⟨i, rfl⟩⟩
  · intro row hrow dart hdart
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hrow
    exact P.numberedDarts_follows v dart hdart

end IndexedPicture

/-- A cap picture on the core's numbered dart carrier. -/
structure NumberedPicture (dual : A → A) (allowed : Set (List A)) (hubWord : List A) where
  map : MapCode
  planar : map.IsPlanar
  hubDarts : List (Fin map.dartCount)
  internalDarts : List (List (Fin map.dartCount))
  rows : VertexRows map.rotation (hubDarts :: internalDarts)
  letter : Fin map.dartCount → A
  letter_pair : ∀ d, letter (map.pairing d) = dual (letter d)
  hub_word : hubDarts.map letter = hubWord
  internal_words : ∀ row ∈ internalDarts, row.map letter ∈ allowed

/-- The finite-map adapter keeps the marked corner and each internal word. -/
def Picture.numbered {dual : A → A} {allowed : Set (List A)} {word : List A}
    (P : Picture dual allowed word) : NumberedPicture dual allowed word := by
  classical
  letI := P.finiteVertex
  let e := Fintype.equivFin P.Vertex
  let vertices := (List.finRange (Fintype.card P.Vertex)).map e.symm
  let internal := vertices.erase P.hub
  have hnodup : vertices.Nodup := (List.nodup_finRange _).map e.symm.injective
  have hmem (v : P.Vertex) : v ∈ vertices :=
    List.mem_map.mpr ⟨e v, List.mem_finRange _, e.symm_apply_apply v⟩
  have hperm : vertices.Perm (P.hub :: internal) := List.perm_cons_erase (hmem P.hub)
  let drawing := P.drawing
  refine ⟨drawing.toMapCode, drawing.toMapCode_isPlanar, drawing.numberedDarts P.hub,
    internal.map drawing.numberedDarts, ?_, drawing.numberedLetter, drawing.numberedLetter_pair,
    (drawing.numberedDarts_word P.hub).trans P.hub_word, ?_⟩
  · exact drawing.numberedDarts_vertexRows (P.hub :: internal) (hperm.nodup_iff.mp hnodup)
      (fun v => hperm.mem_iff.mp (hmem v))
  · intro row hr
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hr
    rw [drawing.numberedDarts_word]
    exact P.internal v ((hnodup.mem_erase_iff.mp hv).1)

theorem numbered_picture_of_trivial (dual : A → A) (hdual : Function.Involutive dual)
    (relations : Set (List A)) (word : List A) (hword : wordValue dual relations word = 1) :
    Nonempty (NumberedPicture dual (orientedRelators dual relations) word) :=
  (picture_of_trivial dual hdual relations word hword).map Picture.numbered

/-- Close a nonempty ordered product of conjugates by the original relators.
The initial occurrences are all positive copies of the marked word. Their
free-group conjugating corridors are joined to the relator cap in their
sequence order; the auxiliary duality vertices are then suppressed. -/
theorem numbered_picture_of_conjugateProduct (dual : A → A) (hdual : Function.Involutive dual)
    (relations : Set (List A)) (word : List A) {k : ℕ} (positive : 0 < k)
    (product : ConjugateProduct (List.replicate k (wordValue dual relations word)) 1) :
    Nonempty (NumberedPicture dual (insert word (orientedRelators dual relations)) word) := by
  classical
  obtain ⟨factors, classes, evaluation⟩ := product
  let pres := presentationRelators dual relations
  let mk := PresentedGroup.mk pres
  have factorLength : factors.length = k := by simpa using classes.length_eq
  have lift (x : {g // g ∈ factors}) :
      ∃ a : FreeGroup A, mk (a * freeWord word * a⁻¹) = x.val := by
    have mem : ConjClasses.mk x.val ∈ (factors.map ConjClasses.mk) := List.mem_map_of_mem x.property
    have same := classes.mem_iff.mp mem
    rw [List.map_replicate] at same
    have conj := ConjClasses.mk_eq_mk_iff_isConj.mp (List.eq_of_mem_replicate same).symm
    obtain ⟨g, hg⟩ := isConj_iff.mp conj
    obtain ⟨a, ha⟩ := PresentedGroup.mk_surjective pres g
    refine ⟨a, ?_⟩
    change PresentedGroup.mk (presentationRelators dual relations) (a * freeWord word * a⁻¹) = x.val
    rw [map_mul, map_mul, map_inv, show PresentedGroup.mk (presentationRelators dual relations) a = g from ha]
    exact hg
  let lifts := factors.attach.map (fun x => (lift x).choose)
  have lifts_eq : (lifts.map (fun a => mk (a * freeWord word * a⁻¹))) = factors := by
    rw [show lifts = factors.attach.map (fun x => (lift x).choose) from rfl, List.map_map]
    exact (List.map_congr_left (fun x _ => (lift x).choose_spec)).trans (List.attach_map_subtype_val factors)
  let J := {r // r ∈ relations ∪ dualityRelations dual}
  let rel : J → FreeGroup A := fun j => freeWord j.val
  let words : Option J → List A := fun j => j.elim word Subtype.val
  let rows : Option J → List (SignedLetter A) := positiveWord ∘ words
  let marked : Peiffer.Sequence (FreeGroup A) (Option J) := lifts.map (fun a => ((a, none), true))
  let vt := Peiffer.evaluation (fun j => FreeGroup.mk (rows j)) marked
  have kill : PresentedGroup.mk (Set.range rel) vt = 1 := by
    change mk vt = 1
    have mapped : ((marked.map (Peiffer.term (fun j => FreeGroup.mk (rows j)))).map mk) = factors := by
      unfold marked
      rw [List.map_map, List.map_map, ← lifts_eq]
      apply List.map_congr_left
      intro a _
      rfl
    change mk ((marked.map (Peiffer.term (fun j => FreeGroup.mk (rows j)))).prod) = 1
    rw [map_list_prod, mapped, evaluation]
  obtain ⟨correction, opposite⟩ := exists_inverse_sequence rel vt kill
  let all := marked ++ correction.map includeOccurrence
  have he : Peiffer.evaluation (fun j => FreeGroup.mk (rows j)) all = 1 := by
    have correctionValue : Peiffer.evaluation (fun j => FreeGroup.mk (rows j))
        (correction.map includeOccurrence) = Peiffer.evaluation rel correction := by
      unfold Peiffer.evaluation
      rw [List.map_map]
      rfl
    change Peiffer.evaluation _ (marked ++ correction.map includeOccurrence) = 1
    rw [show Peiffer.evaluation (fun j => FreeGroup.mk (rows j))
        (marked ++ correction.map includeOccurrence) = vt *
          Peiffer.evaluation (fun j => FreeGroup.mk (rows j)) (correction.map includeOccurrence) from
      by simp only [Peiffer.evaluation, List.map_append, List.prod_append, vt], correctionValue, opposite,
      mul_inv_cancel]
  have start : 0 < marked.length := by simpa [marked, lifts, factorLength] using positive
  let hub : Fin all.length := ⟨0, by simp [all]; omega⟩
  have markedWord (i : Fin all.length) (mem : all[i] ∈ marked) :
      sequenceWords dual rows all i = word := by
    obtain ⟨a, _, occurrence⟩ := (List.mem_map.mp mem : ∃ a ∈ lifts, ((a, none), true) = all[i])
    rw [sequenceWords, ← occurrence]
    change ((IdentityBoundary.orientedWord (positiveWord word) true).map (interpretLetter dual)) = word
    rw [interpret_orientedWord]
    rfl
  have hubWord : sequenceWords dual rows all hub = word := by
    apply markedWord hub
    change (marked ++ correction.map includeOccurrence)[0]'(by simp [start]) ∈ marked
    rw [List.getElem_append_left start]
    exact List.getElem_mem _
  let allowed := insert word (orientedRelators dual relations)
  have internal (i : Fin all.length) :
      sequenceWords dual rows all i ∈ allowed ∪ dualityRelations dual := by
    have located : all[i] ∈ marked ++ correction.map includeOccurrence := List.getElem_mem _
    rcases List.mem_append.mp located with mem | mem
    · rw [markedWord i mem]
      exact Or.inl (Set.mem_insert _ _)
    · obtain ⟨a, _, occurrence⟩ := List.mem_map.mp mem
      rw [sequenceWords, ← occurrence]
      have permitted := interpreted_relator dual hdual relations a.1.2.property a.2
      exact permitted.imp (fun h => Set.mem_insert_of_mem _ h) id
  let P : Picture dual (allowed ∪ dualityRelations dual) word :=
    ⟨Fin all.length, inferInstance, sequenceWords dual rows all, hub, hubWord,
      fun i _ => internal i, sequencePicture dual hdual rows all he⟩
  exact (eliminate_duality_vertices hdual P).map Picture.numbered

end

end Undec.Network.Caps
