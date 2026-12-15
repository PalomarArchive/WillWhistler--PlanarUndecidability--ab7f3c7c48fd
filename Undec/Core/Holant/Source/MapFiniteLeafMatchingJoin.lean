module

public import Undec.Core.Holant.Source.MapVertexLeafJoin
public import Undec.Core.Holant.Source.MapVertexCornerJoinPlanarTrace
public import Undec.Core.Holant.Source.PermutationFreshSwapFold
public import Mathlib.Tactic

/-!
# Finite matching of rotation-fixed map leaves

When the selected darts are rotation fixed, each pair identifies two
singleton vertices without changing the dart set or edge pairing. The
closed rotation-table formula requires no repeated endpoint. Planarity
uses a face or cross-component resource at each current map.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.MapCode

/-- All endpoints of a list of leaf pairs, in join order. -/
def leafPairEndpoints {n : ℕ} :
    List (Fin n × Fin n) → List (Fin n)
  | [] => []
  | pair :: rest => pair.1 :: pair.2 :: leafPairEndpoints rest

/-- A finite matching has no repeated endpoint, including within a
single pair. -/
def LeafPairsDisjoint {n : ℕ}
    (pairs : List (Fin n × Fin n)) : Prop :=
  (leafPairEndpoints pairs).Nodup

/-- Successive target swaps of the rotation function. -/
def leafPairRotation {n : ℕ}
    (rotation : Fin n → Fin n)
    (pairs : List (Fin n × Fin n)) : Fin n → Fin n :=
  match pairs with
  | [] => rotation
  | pair :: rest =>
      leafPairRotation
        (Equiv.swap (rotation pair.1) (rotation pair.2) ∘ rotation)
        rest
termination_by pairs.length

private theorem leafPairRotation_eq_swapFold
    {n : ℕ} (rotation : Equiv.Perm (Fin n))
    (pairs : List (Fin n × Fin n))
    (hdisjoint : LeafPairsDisjoint pairs)
    (hfixed : ∀ dart ∈ leafPairEndpoints pairs,
      rotation dart = dart) :
    leafPairRotation rotation pairs =
      Undec.Core.Holant.Source.Permutation.swapFoldFrom rotation pairs := by
  induction pairs generalizing rotation with
  | nil => simp [leafPairRotation, Undec.Core.Holant.Source.Permutation.swapFoldFrom]
  | cons pair rest ih =>
      rcases pair with ⟨first, second⟩
      change (first :: second :: leafPairEndpoints rest).Nodup at hdisjoint
      obtain ⟨hfirstTail, htail⟩ := List.nodup_cons.mp hdisjoint
      obtain ⟨hsecondRest, hrestNodup⟩ := List.nodup_cons.mp htail
      have hfirst : rotation first = first :=
        hfixed first (by simp [leafPairEndpoints])
      have hsecond : rotation second = second :=
        hfixed second (by simp [leafPairEndpoints])
      let nextRotation : Equiv.Perm (Fin n) :=
        Equiv.swap first second * rotation
      have hfixedRest :
          ∀ dart ∈ leafPairEndpoints rest,
            nextRotation dart = dart := by
        intro dart hdart
        have hdFirst : dart ≠ first := by
          intro heq
          exact hfirstTail (List.mem_cons_of_mem second (heq ▸ hdart))
        have hdSecond : dart ≠ second := by
          intro heq
          exact hsecondRest (heq ▸ hdart)
        rw [Equiv.Perm.mul_apply, hfixed dart
          (by simp [leafPairEndpoints, hdart])]
        exact Equiv.swap_apply_of_ne_of_ne hdFirst hdSecond
      have hrec := ih nextRotation hrestNodup hfixedRest
      simpa [leafPairRotation, nextRotation,
        Undec.Core.Holant.Source.Permutation.swapFoldFrom,
        hfirst, hsecond] using hrec

/-- Join the leaf pairs in list order. The darts retain the original
numbering at every step. -/
def joinLeafPairs (code : MapCode)
    (pairs : List (Fin code.dartCount × Fin code.dartCount)) : MapCode where
  dartCount := code.dartCount
  rotation := leafPairRotation code.rotation pairs
  pairing := code.pairing

@[simp] theorem joinLeafPairs_nil (code : MapCode) :
    code.joinLeafPairs [] = code := by
  cases code
  simp [joinLeafPairs, leafPairRotation]

@[simp] theorem joinLeafPairs_cons
    (code : MapCode) (first second : Fin code.dartCount)
    (rest : List (Fin code.dartCount × Fin code.dartCount)) :
    code.joinLeafPairs ((first, second) :: rest) =
      (code.joinVertexCorners first second).joinLeafPairs rest := by
  simp only [joinLeafPairs, leafPairRotation, joinVertexCorners]
  congr 1

/-- A finite leaf join preserves the dart count. -/
@[simp] theorem joinLeafPairs_dartCount
    (code : MapCode)
    (pairs : List (Fin code.dartCount × Fin code.dartCount)) :
    (code.joinLeafPairs pairs).dartCount = code.dartCount := rfl

/-- Joining leaves changes no edge pairing entry. -/
theorem joinLeafPairs_pairing
    (code : MapCode)
    (pairs : List (Fin code.dartCount × Fin code.dartCount))
    (dart : Fin code.dartCount) :
    (code.joinLeafPairs pairs).pairing dart = code.pairing dart := rfl

private theorem leafPairRotation_bijective {n : ℕ}
    (rotation : Fin n → Fin n)
    (hbijective : Function.Bijective rotation)
    (pairs : List (Fin n × Fin n)) :
    Function.Bijective (leafPairRotation rotation pairs) := by
  induction pairs generalizing rotation with
  | nil => simpa [leafPairRotation] using hbijective
  | cons pair rest ih =>
      simpa [leafPairRotation] using
        ih (Equiv.swap (rotation pair.1)
          (rotation pair.2) ∘ rotation)
          ((Equiv.swap (rotation pair.1)
            (rotation pair.2)).bijective.comp hbijective)

/-- Every finite list of corner joins preserves well-formedness. -/
theorem joinLeafPairs_wellFormed
    (code : MapCode) (hwell : code.WellFormed)
    (pairs : List (Fin code.dartCount × Fin code.dartCount)) :
    (code.joinLeafPairs pairs).WellFormed :=
  ⟨leafPairRotation_bijective code.rotation hwell.1 pairs,
    hwell.2.1, hwell.2.2⟩

/-- A fresh fixed-leaf packet acts on the full face permutation by
output swaps at the listed leaves. -/
theorem joinLeafPairs_facePermutation_eq_swapFold
    (code : MapCode) (hwell : code.WellFormed)
    (pairs : List (Fin code.dartCount × Fin code.dartCount))
    (hdisjoint : LeafPairsDisjoint pairs)
    (hfixed : ∀ dart ∈ leafPairEndpoints pairs,
      code.rotation dart = dart) :
    (code.joinLeafPairs pairs).facePermutation
        (code.joinLeafPairs_wellFormed hwell pairs) =
      Undec.Core.Holant.Source.Permutation.swapFoldFrom
        (code.facePermutation hwell) pairs := by
  let rotation := code.rotationPermutation hwell
  let pairing := code.pairingPermutation hwell
  have hrotation :
      (code.joinLeafPairs pairs).rotation =
        Undec.Core.Holant.Source.Permutation.swapFoldFrom rotation pairs := by
    exact leafPairRotation_eq_swapFold rotation pairs hdisjoint
      (by intro dart hdart; exact hfixed dart hdart)
  have hface : code.facePermutation hwell = rotation * pairing := by
    ext dart
    rfl
  apply Equiv.ext
  intro dart
  rw [hface, Undec.Core.Holant.Source.Permutation.swapFoldFrom_mul_right]
  change (code.joinLeafPairs pairs).rotation (code.pairing dart) =
    (Undec.Core.Holant.Source.Permutation.swapFoldFrom rotation pairs)
      (code.pairing dart)
  exact congrFun hrotation (code.pairing dart)


/-- One join has a geometric planarity resource at its current map:
the selected corners are on one face and distinct vertices, or in
different graph components. -/
def LeafPairPlanarityResource
    (code : MapCode) (first second : Fin code.dartCount) : Prop :=
  ∃ hwell : code.WellFormed,
    (¬ (code.componentPermutationSystem hwell).Connected
      (code.rotation first) (code.rotation second)) ∨
    (¬ (code.rotationPermutation hwell).SameCycle first second ∧
      (code.facePermutation hwell).SameCycle
        (code.rotation first) (code.rotation second))

/-- A finite geometric certificate for the indicated pairs, evaluated
on the map produced by the preceding joins. -/
def LeafPairPlanarityTrace (code : MapCode) :
    List (Fin code.dartCount × Fin code.dartCount) → Prop
  | [] => True
  | pair :: rest =>
      LeafPairPlanarityResource code pair.1 pair.2 ∧
        LeafPairPlanarityTrace
          (code.joinVertexCorners pair.1 pair.2) rest
termination_by pairs => pairs.length

/-- A trace with a current face or component resource at every step
produces a planar final map. -/
theorem joinLeafPairs_isPlanar
    (code : MapCode) (hplane : code.IsPlanar)
    (pairs : List (Fin code.dartCount × Fin code.dartCount))
    (htrace : LeafPairPlanarityTrace code pairs) :
    (code.joinLeafPairs pairs).IsPlanar := by
  cases pairs with
  | nil => simpa using hplane
  | cons pair rest =>
      rcases pair with ⟨first, second⟩
      simp only [LeafPairPlanarityTrace] at htrace
      obtain ⟨⟨hwell, hresource⟩, hrest⟩ := htrace
      have hstep :
          (code.joinVertexCorners first second).IsPlanar :=
        isPlanar_of_certifiedPlanarCornerJoin hplane
          ⟨first, second, rfl, hwell, hresource⟩
      rw [joinLeafPairs_cons]
      exact joinLeafPairs_isPlanar
        (code.joinVertexCorners first second) hstep rest hrest
termination_by pairs.length

private theorem leafPairRotation_other {n : ℕ}
    (rotation : Fin n → Fin n)
    (hbijective : Function.Bijective rotation)
    (pairs : List (Fin n × Fin n))
    (dart : Fin n)
    (hother : dart ∉ leafPairEndpoints pairs) :
    leafPairRotation rotation pairs dart = rotation dart := by
  induction pairs generalizing rotation with
  | nil => simp [leafPairRotation]
  | cons pair rest ih =>
      rcases pair with ⟨first, second⟩
      have hfirst : dart ≠ first := by
        intro heq
        exact hother (by simp [leafPairEndpoints, heq])
      have hsecond : dart ≠ second := by
        intro heq
        exact hother (by simp [leafPairEndpoints, heq])
      have hrest : dart ∉ leafPairEndpoints rest := by
        intro hmem
        exact hother (by simp [leafPairEndpoints, hmem])
      have hnextBijective : Function.Bijective
          (Equiv.swap (rotation first) (rotation second) ∘ rotation) :=
        (Equiv.swap (rotation first)
          (rotation second)).bijective.comp hbijective
      have hnext := ih _ hnextBijective hrest
      have hfirstImage : rotation dart ≠ rotation first := by
        intro heq
        exact hfirst (hbijective.1 heq)
      have hsecondImage : rotation dart ≠ rotation second := by
        intro heq
        exact hsecond (hbijective.1 heq)
      simpa only [leafPairRotation] using
        hnext.trans
          (Equiv.swap_apply_of_ne_of_ne
            hfirstImage hsecondImage)

/-- Every dart absent from the selected endpoints keeps its original
rotation entry, whether or not the selected pairs are disjoint. -/
theorem joinLeafPairs_rotation_other
    (code : MapCode) (hwell : code.WellFormed)
    (pairs : List (Fin code.dartCount × Fin code.dartCount))
    (dart : Fin code.dartCount)
    (hother : dart ∉ leafPairEndpoints pairs) :
    (code.joinLeafPairs pairs).rotation dart =
      code.rotation dart :=
  leafPairRotation_other code.rotation hwell.1 pairs dart hother

/-- Each pair in a disjoint matching becomes exactly one rotation
two-cycle when all its endpoints were originally fixed. -/
private theorem leafPairRotation_pair {n : ℕ}
    (rotation : Fin n → Fin n)
    (hbijective : Function.Bijective rotation)
    (pairs : List (Fin n × Fin n))
    (hdisjoint : LeafPairsDisjoint pairs)
    (hfixed : ∀ dart ∈ leafPairEndpoints pairs,
      rotation dart = dart)
    (pair : Fin n × Fin n) (hmem : pair ∈ pairs) :
    leafPairRotation rotation pairs pair.1 = pair.2 ∧
      leafPairRotation rotation pairs pair.2 = pair.1 := by
  induction pairs generalizing rotation pair with
  | nil => cases hmem
  | cons head rest ih =>
      rcases head with ⟨first, second⟩
      have hnodup :
          (first :: second :: leafPairEndpoints rest).Nodup :=
        hdisjoint
      obtain ⟨hfirstTail, htail⟩ := List.nodup_cons.mp hnodup
      obtain ⟨hsecondRest, hrestNodup⟩ :=
        List.nodup_cons.mp htail
      have hfirstRest : first ∉ leafPairEndpoints rest := by
        intro h
        exact hfirstTail (by simp [h])
      have hfirstFixed : rotation first = first :=
        hfixed first (by simp [leafPairEndpoints])
      have hsecondFixed : rotation second = second :=
        hfixed second (by simp [leafPairEndpoints])
      let nextRotation : Fin n → Fin n :=
        Equiv.swap (rotation first) (rotation second) ∘ rotation
      have hnextBijective : Function.Bijective nextRotation :=
        (Equiv.swap (rotation first)
          (rotation second)).bijective.comp hbijective
      have hfixedRest :
          ∀ dart ∈ leafPairEndpoints rest,
            nextRotation dart = dart := by
        intro dart hdart
        have hneFirst : dart ≠ first := by
          intro heq
          exact hfirstRest (heq ▸ hdart)
        have hneSecond : dart ≠ second := by
          intro heq
          exact hsecondRest (heq ▸ hdart)
        have hneFirstImage :
            rotation dart ≠ rotation first := by
          intro heq
          exact hneFirst (hbijective.1 heq)
        have hneSecondImage :
            rotation dart ≠ rotation second := by
          intro heq
          exact hneSecond (hbijective.1 heq)
        change Equiv.swap (rotation first) (rotation second)
          (rotation dart) = dart
        rw [Equiv.swap_apply_of_ne_of_ne
          hneFirstImage hneSecondImage]
        exact hfixed dart (by simp [leafPairEndpoints, hdart])
      rcases List.mem_cons.mp hmem with hhead | hrest
      · subst pair
        have hfirstOther := leafPairRotation_other
          nextRotation hnextBijective rest first hfirstRest
        have hsecondOther := leafPairRotation_other
          nextRotation hnextBijective rest second hsecondRest
        constructor
        · calc
            leafPairRotation rotation ((first, second) :: rest)
                first = leafPairRotation nextRotation rest first := by
                  simp [leafPairRotation, nextRotation]
            _ = nextRotation first := hfirstOther
            _ = second := by
              simp [nextRotation, hfirstFixed, hsecondFixed]
        · calc
            leafPairRotation rotation ((first, second) :: rest)
                second = leafPairRotation nextRotation rest second := by
                  simp [leafPairRotation, nextRotation]
            _ = nextRotation second := hsecondOther
            _ = first := by
              simp [nextRotation, hfirstFixed, hsecondFixed]
      · have hrec := ih nextRotation hnextBijective
          hrestNodup hfixedRest pair hrest
        simpa only [leafPairRotation] using hrec

/-- Every marked pair in a disjoint fixed-leaf matching has the exact
two-cycle rotation table after all joins. -/
theorem joinLeafPairs_rotation_pair
    (code : MapCode) (hwell : code.WellFormed)
    (pairs : List (Fin code.dartCount × Fin code.dartCount))
    (hdisjoint : LeafPairsDisjoint pairs)
    (hfixed : ∀ dart ∈ leafPairEndpoints pairs,
      code.rotation dart = dart)
    (pair : Fin code.dartCount × Fin code.dartCount)
    (hmem : pair ∈ pairs) :
    (code.joinLeafPairs pairs).rotation pair.1 = pair.2 ∧
      (code.joinLeafPairs pairs).rotation pair.2 = pair.1 :=
  leafPairRotation_pair code.rotation hwell.1 pairs
    hdisjoint hfixed pair hmem

/-- Finite matching surgery preserves planarity and the entire edge
pairing, flips each marked leaf pair, and leaves every other rotation
entry unchanged. Each geometric resource refers to the current map
immediately before that join. -/
theorem joinLeafPairs_matching_tables_planar
    (code : MapCode) (hplane : code.IsPlanar)
    (pairs : List (Fin code.dartCount × Fin code.dartCount))
    (hdisjoint : LeafPairsDisjoint pairs)
    (hfixed : ∀ dart ∈ leafPairEndpoints pairs,
      code.rotation dart = dart)
    (htrace : LeafPairPlanarityTrace code pairs) :
    (code.joinLeafPairs pairs).IsPlanar ∧
      (∀ dart, dart ∉ leafPairEndpoints pairs →
        (code.joinLeafPairs pairs).rotation dart =
          code.rotation dart) ∧
      (∀ pair ∈ pairs,
        (code.joinLeafPairs pairs).rotation pair.1 = pair.2 ∧
          (code.joinLeafPairs pairs).rotation pair.2 = pair.1) ∧
      (∀ dart,
        (code.joinLeafPairs pairs).pairing dart =
          code.pairing dart) := by
  refine ⟨code.joinLeafPairs_isPlanar hplane pairs htrace,
    ?_, ?_, ?_⟩
  · intro dart hother
    exact code.joinLeafPairs_rotation_other hplane.1
      pairs dart hother
  · intro pair hmem
    exact code.joinLeafPairs_rotation_pair hplane.1
      pairs hdisjoint hfixed pair hmem
  · intro dart
    exact code.joinLeafPairs_pairing pairs dart

end Undec.Core.Holant.Source.MapCode
