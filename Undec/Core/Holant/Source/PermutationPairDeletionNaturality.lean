module

public import Undec.Core.Holant.Source.Substitution.PermutationSplice
public import Undec.Core.Holant.Source.Substitution.MapSplice

/-!
# Naturality of two-point permutation deletion

This module proves that deleting two points and flattening the survivor
subtype commutes with an arbitrary relabelling equivalence.  It then applies
the result to the pairing splice used by interface suppression.

The argument is deliberately factored through the existing one-point
naturality theorem twice.  No map, shape, component, Euler, genus, or
planarity declaration appears here.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.Permutation

variable {α β : Type*}

/-- An equivalence restricted to the complements of two displayed
points. -/
def pairSurvivorEquiv
    (equivalence : α ≃ β)
    (first second : α) :
    PairSurvivor first second ≃
      PairSurvivor
        (equivalence first)
        (equivalence second) :=
  equivalence.subtypeEquiv
    (fun point => by
      constructor
      · rintro ⟨hneFirst, hneSecond⟩
        constructor
        · intro hequal
          exact hneFirst
            (equivalence.injective hequal)
        · intro hequal
          exact hneSecond
            (equivalence.injective hequal)
      · rintro ⟨hneFirst, hneSecond⟩
        constructor
        · intro hequal
          exact hneFirst
            (congrArg equivalence hequal)
        · intro hequal
          exact hneSecond
            (congrArg equivalence hequal))

@[simp]
theorem pairSurvivorEquiv_val
    (equivalence : α ≃ β)
    (first second : α)
    (survivor :
      PairSurvivor first second) :
    (pairSurvivorEquiv
      equivalence first second survivor).val =
      equivalence survivor.val :=
  rfl

/-- Flat two-point deletion is natural under relabelling. -/
theorem pairSurvivorEquiv_intertwines_erasePair
    [DecidableEq α] [DecidableEq β]
    (equivalence : α ≃ β)
    (permutation : Equiv.Perm α)
    (first second : α)
    (hdistinct : first ≠ second)
    (survivor :
      PairSurvivor first second) :
    pairSurvivorEquiv equivalence first second
        (erasePair permutation
          first second hdistinct survivor) =
      erasePair
        (transport equivalence permutation)
        (equivalence first)
        (equivalence second)
        (fun hequal =>
          hdistinct
            (equivalence.injective hequal))
        (pairSurvivorEquiv
          equivalence first second survivor) := by
  let hmapped :
      equivalence first ≠
        equivalence second :=
    fun hequal =>
      hdistinct
        (equivalence.injective hequal)
  let firstEquiv :=
    complementEquiv equivalence first
  let sourceSecond :=
    secondAfterFirst hdistinct
  let targetSecond :=
    secondAfterFirst hmapped
  have hsecond :
      firstEquiv sourceSecond =
        targetSecond := by
    apply Subtype.ext
    rfl
  have hfirstPermutation :
      transport firstEquiv
          (erasePoint permutation first) =
        erasePoint
          (transport equivalence permutation)
          (equivalence first) := by
    apply Equiv.ext
    intro candidate
    rcases firstEquiv.surjective candidate with
      ⟨source, rfl⟩
    simp only [transport,
      Equiv.trans_apply,
      Equiv.symm_apply_apply]
    exact
      complementEquiv_intertwines_erasePoint
        equivalence permutation first source
  let nested :=
    (nestedPairSurvivorEquiv
      hdistinct).symm survivor
  let nestedEquiv :=
    complementEquiv firstEquiv sourceSecond
  have hnestedNatural :
      nestedEquiv
          (erasePairNested permutation
            first second hdistinct nested) =
        erasePairNested
          (transport equivalence permutation)
          (equivalence first)
          (equivalence second)
          hmapped
          (nestedEquiv nested) := by
    have hnatural :=
      complementEquiv_intertwines_erasePoint
        firstEquiv
        (erasePoint permutation first)
        sourceSecond nested
    rw [hfirstPermutation] at hnatural
    cases hsecond
    exact hnatural
  have hflatten :
      ∀ candidate,
        pairSurvivorEquiv
            equivalence first second
            (nestedPairSurvivorEquiv
              hdistinct candidate) =
          nestedPairSurvivorEquiv
            hmapped
            (nestedEquiv candidate) := by
    intro candidate
    apply Subtype.ext
    rfl
  have hnested :
      nestedPairSurvivorEquiv
          hdistinct nested =
        survivor :=
    (nestedPairSurvivorEquiv
      hdistinct).apply_symm_apply survivor
  calc
    pairSurvivorEquiv
        equivalence first second
        (erasePair permutation
          first second hdistinct survivor) =
      pairSurvivorEquiv
        equivalence first second
        (nestedPairSurvivorEquiv
          hdistinct
          (erasePairNested permutation
            first second hdistinct nested)) := by
              congr 1
    _ =
      nestedPairSurvivorEquiv
        hmapped
        (nestedEquiv
          (erasePairNested permutation
            first second hdistinct nested)) :=
      hflatten _
    _ =
      nestedPairSurvivorEquiv
        hmapped
        (erasePairNested
          (transport equivalence permutation)
          (equivalence first)
          (equivalence second)
          hmapped
          (nestedEquiv nested)) := by
            rw [hnestedNatural]
    _ =
      erasePair
        (transport equivalence permutation)
        (equivalence first)
        (equivalence second)
        hmapped
        (nestedPairSurvivorEquiv
          hmapped
          (nestedEquiv nested)) :=
      nestedPairSurvivorEquiv_intertwines
        (transport equivalence permutation)
        (equivalence first)
        (equivalence second)
        hmapped
        (nestedEquiv nested)
    _ =
      erasePair
        (transport equivalence permutation)
        (equivalence first)
        (equivalence second)
        hmapped
        (pairSurvivorEquiv
          equivalence first second survivor) := by
            rw [← hflatten nested, hnested]

/-- Relabelling transports the pairing splice to the splice at the mapped
endpoints. -/
theorem pairSurvivorEquiv_intertwines_splicePairing
    [DecidableEq α] [DecidableEq β]
    (equivalence : α ≃ β)
    (pairing : Equiv.Perm α)
    (first second : α)
    (hdistinct : first ≠ second)
    (survivor :
      PairSurvivor first second) :
    pairSurvivorEquiv equivalence first second
        (splicePairing pairing
          first second hdistinct survivor) =
      splicePairing
        (transport equivalence pairing)
        (equivalence first)
        (equivalence second)
        (fun hequal =>
          hdistinct
            (equivalence.injective hequal))
        (pairSurvivorEquiv
          equivalence first second survivor) := by
  let hmapped :
      equivalence first ≠
        equivalence second :=
    fun hequal =>
      hdistinct
        (equivalence.injective hequal)
  have htwist :
      transport equivalence
          (Equiv.swap first second *
            pairing) =
        Equiv.swap
            (equivalence first)
            (equivalence second) *
          transport equivalence pairing := by
    apply Equiv.ext
    intro target
    rcases equivalence.surjective target with
      ⟨source, rfl⟩
    simp only [transport,
      Equiv.trans_apply,
      Equiv.symm_apply_apply,
      Equiv.Perm.mul_apply]
    rw [equivalence.injective.map_swap]
  unfold splicePairing
  rw [
    pairSurvivorEquiv_intertwines_erasePair,
    htwist
  ]

/-- Restrict an equivalence to two survivor subtypes when the target
endpoints are named independently and then identified by explicit
equalities. -/
def pairSurvivorEquivOfImages
    (equivalence : α ≃ β)
    (first second : α)
    (targetFirst targetSecond : β)
    (hfirst :
      equivalence first = targetFirst)
    (hsecond :
      equivalence second = targetSecond) :
    PairSurvivor first second ≃
      PairSurvivor
        targetFirst targetSecond := by
  subst targetFirst
  subst targetSecond
  exact
    pairSurvivorEquiv
      equivalence first second

@[simp]
theorem pairSurvivorEquivOfImages_val
    (equivalence : α ≃ β)
    (first second : α)
    (targetFirst targetSecond : β)
    (hfirst :
      equivalence first = targetFirst)
    (hsecond :
      equivalence second = targetSecond)
    (survivor :
      PairSurvivor first second) :
    (pairSurvivorEquivOfImages
        equivalence first second
        targetFirst targetSecond
        hfirst hsecond survivor).val =
      equivalence survivor.val := by
  subst targetFirst
  subst targetSecond
  rfl

/-- Two-point deletion commutes with any relabelling which intertwines the
old permutations and maps the selected endpoints to the named target
endpoints. -/
theorem
    pairSurvivorEquivOfImages_intertwines_erasePair
    [DecidableEq α] [DecidableEq β]
    (equivalence : α ≃ β)
    (sourcePermutation : Equiv.Perm α)
    (targetPermutation : Equiv.Perm β)
    (first second : α)
    (targetFirst targetSecond : β)
    (hdistinct : first ≠ second)
    (hfirst :
      equivalence first = targetFirst)
    (hsecond :
      equivalence second = targetSecond)
    (hcommutes :
      ∀ point,
        equivalence (sourcePermutation point) =
          targetPermutation
            (equivalence point))
    (survivor :
      PairSurvivor first second) :
    pairSurvivorEquivOfImages
        equivalence first second
        targetFirst targetSecond
        hfirst hsecond
        (erasePair sourcePermutation
          first second hdistinct survivor) =
      erasePair targetPermutation
        targetFirst targetSecond
        (fun hequal =>
          hdistinct
            (equivalence.injective
              (hfirst.trans
                (hequal.trans hsecond.symm))))
        (pairSurvivorEquivOfImages
          equivalence first second
          targetFirst targetSecond
          hfirst hsecond survivor) := by
  subst targetFirst
  subst targetSecond
  have htransport :
      transport equivalence sourcePermutation =
        targetPermutation := by
    apply Equiv.ext
    intro target
    rcases equivalence.surjective target with
      ⟨source, rfl⟩
    simp only [transport,
      Equiv.trans_apply,
      Equiv.symm_apply_apply]
    exact hcommutes source
  simpa only [
    pairSurvivorEquivOfImages,
    htransport
  ] using
    pairSurvivorEquiv_intertwines_erasePair
      equivalence sourcePermutation
      first second hdistinct survivor

/-- Pairing splice commutes with any relabelling which intertwines the old
pairings and maps the two selected endpoints to the named target
endpoints. -/
theorem
    pairSurvivorEquivOfImages_intertwines_splicePairing
    [DecidableEq α] [DecidableEq β]
    (equivalence : α ≃ β)
    (sourcePairing : Equiv.Perm α)
    (targetPairing : Equiv.Perm β)
    (first second : α)
    (targetFirst targetSecond : β)
    (hdistinct : first ≠ second)
    (hfirst :
      equivalence first = targetFirst)
    (hsecond :
      equivalence second = targetSecond)
    (hcommutes :
      ∀ point,
        equivalence (sourcePairing point) =
          targetPairing
            (equivalence point))
    (survivor :
      PairSurvivor first second) :
    pairSurvivorEquivOfImages
        equivalence first second
        targetFirst targetSecond
        hfirst hsecond
        (splicePairing sourcePairing
          first second hdistinct survivor) =
      splicePairing targetPairing
        targetFirst targetSecond
        (fun hequal =>
          hdistinct
            (equivalence.injective
              (hfirst.trans
                (hequal.trans hsecond.symm))))
        (pairSurvivorEquivOfImages
          equivalence first second
          targetFirst targetSecond
          hfirst hsecond survivor) := by
  subst targetFirst
  subst targetSecond
  have htransport :
      transport equivalence sourcePairing =
        targetPairing := by
    apply Equiv.ext
    intro target
    rcases equivalence.surjective target with
      ⟨source, rfl⟩
    simp only [transport,
      Equiv.trans_apply,
      Equiv.symm_apply_apply]
    exact hcommutes source
  simpa only [
    pairSurvivorEquivOfImages,
    htransport
  ] using
    pairSurvivorEquiv_intertwines_splicePairing
      equivalence sourcePairing
      first second hdistinct survivor

end Undec.Core.Holant.Source.Permutation
