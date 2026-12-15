module

public import Undec.Core.Holant.Source.MapFiniteLeafMatchingJoin
public import Undec.Core.Holant.Source.PermutationOrbitQuotient
public import Undec.Core.Holant.Source.MapForestComponentJoin
public import Undec.Core.Holant.Source.MapVertexCornerJoinSameFacePlanar
public import Mathlib.Tactic

/-!
# Vertex count after a finite leaf matching

Every pair of distinct rotation-fixed darts removes one vertex orbit.
Disjoint pairs leave later endpoints fixed, so the count adds over the
whole matching without a planarity or face assumption.
-/

@[expose] public section

namespace Undec.Core.Holant.Source.MapCode

private theorem joinLeafPairs_vertexCount_aux
    (n : ℕ) (pairing : Fin n → Fin n)
    (pairs : List (Fin n × Fin n)) :
    ∀ rotation : Fin n → Fin n,
      let code : MapCode := ⟨n, rotation, pairing⟩
      code.WellFormed →
      LeafPairsDisjoint pairs →
      (∀ dart ∈ leafPairEndpoints pairs,
        code.rotation dart = dart) →
      (code.joinLeafPairs pairs).vertexCount + pairs.length =
        code.vertexCount := by
  induction pairs with
  | nil =>
      intro rotation
      dsimp
      intro hwell hdisjoint hfixed
      exact congrArg MapCode.vertexCount
        (joinLeafPairs_nil (⟨n, rotation, pairing⟩ : MapCode))
  | cons pair rest ih =>
      intro rotation
      dsimp
      intro hwell hdisjoint hfixed
      let code : MapCode := ⟨n, rotation, pairing⟩
      rcases pair with ⟨first, second⟩
      change (first :: second :: leafPairEndpoints rest).Nodup at hdisjoint
      obtain ⟨hfirstTail, htail⟩ := List.nodup_cons.mp hdisjoint
      obtain ⟨hsecondRest, hrestNodup⟩ := List.nodup_cons.mp htail
      have hne : first ≠ second := by
        intro heq
        exact hfirstTail (by simp [heq])
      have hfirst : code.rotation first = first :=
        hfixed first (by simp [leafPairEndpoints])
      have hsecond : code.rotation second = second :=
        hfixed second (by simp [leafPairEndpoints])
      have hdistinct :
          ¬ (code.rotationPermutation hwell).SameCycle first second := by
        intro hsame
        have heq := Permutation.sameCycle_eq_of_fixed hsame
          (by simpa [rotationPermutation_apply] using hfirst)
        exact hne heq.symm
      have hstep := code.joinVertexCorners_vertexCount_add_one
        hwell first second hdistinct
      have hfixedRest :
          ∀ dart ∈ leafPairEndpoints rest,
            (code.joinVertexCorners first second).rotation dart = dart := by
        intro dart hdart
        have hdFirst : dart ≠ first := by
          intro heq
          have hmem : first ∈ leafPairEndpoints rest := heq ▸ hdart
          exact hfirstTail (List.mem_cons_of_mem second hmem)
        have hdSecond : dart ≠ second := by
          intro heq
          exact hsecondRest (heq ▸ hdart)
        rw [code.joinVertexCorners_leaf_other hwell first second dart
          hfirst hsecond hdFirst hdSecond]
        exact hfixed dart (by simp [leafPairEndpoints, hdart])
      have hrec := ih (code.joinVertexCorners first second).rotation
        (code.joinVertexCorners_wellFormed hwell first second)
        hrestNodup hfixedRest
      change (code.joinLeafPairs ((first, second) :: rest)).vertexCount +
        ((first, second) :: rest).length = code.vertexCount
      rw [joinLeafPairs_cons]
      simp only [List.length_cons]
      change ((code.joinVertexCorners first second).joinLeafPairs rest).vertexCount +
        rest.length = (code.joinVertexCorners first second).vertexCount at hrec
      omega

/-- A disjoint matching of originally fixed leaves removes exactly one
vertex orbit per pair. -/
theorem joinLeafPairs_vertexCount_add_length
    (code : MapCode) (hwell : code.WellFormed)
    (pairs : List (Fin code.dartCount × Fin code.dartCount))
    (hdisjoint : LeafPairsDisjoint pairs)
    (hfixed : ∀ dart ∈ leafPairEndpoints pairs,
      code.rotation dart = dart) :
    (code.joinLeafPairs pairs).vertexCount + pairs.length =
      code.vertexCount := by
  cases code with
  | mk n rotation pairing =>
      exact joinLeafPairs_vertexCount_aux n pairing pairs rotation
        hwell hdisjoint hfixed

private theorem joinLeafPairs_componentCount_aux
    (n : ℕ) (pairing : Fin n → Fin n)
    (pairs : List (Fin n × Fin n)) :
    ∀ rotation : Fin n → Fin n,
      let code : MapCode := ⟨n, rotation, pairing⟩
      LeafPairPlanarityTrace code pairs →
        ∃ merges : ℕ,
          (code.joinLeafPairs pairs).componentCount + merges =
            code.componentCount ∧
          merges ≤ pairs.length := by
  induction pairs with
  | nil =>
      intro rotation
      dsimp
      intro htrace
      exact ⟨0,
        congrArg MapCode.componentCount
          (joinLeafPairs_nil (⟨n, rotation, pairing⟩ : MapCode)),
        by simp⟩
  | cons pair rest ih =>
      intro rotation
      dsimp
      intro htrace
      let code : MapCode := ⟨n, rotation, pairing⟩
      rcases pair with ⟨first, second⟩
      rw [LeafPairPlanarityTrace.eq_2] at htrace
      obtain ⟨⟨hwell, hresource⟩, hrest⟩ := htrace
      obtain ⟨merges, hcount, hbound⟩ :=
        ih (code.joinVertexCorners first second).rotation hrest
      change ((code.joinVertexCorners first second).joinLeafPairs rest).componentCount +
        merges = (code.joinVertexCorners first second).componentCount at hcount
      rcases hresource with hcross | ⟨hvertex, hface⟩
      · have hstep :=
          code.joinVertexCorners_componentCount_add_one_of_not_connected
            hwell first second hcross
        refine ⟨merges + 1, ?_, ?_⟩
        · change (code.joinLeafPairs ((first, second) :: rest)).componentCount +
            (merges + 1) = code.componentCount
          rw [joinLeafPairs_cons]
          omega
        · omega
      · have hstep := code.joinVertexCorners_componentCount_eq_of_sameFace
          hwell first second hvertex hface
        refine ⟨merges, ?_, ?_⟩
        · change (code.joinLeafPairs ((first, second) :: rest)).componentCount +
            merges = code.componentCount
          rw [joinLeafPairs_cons]
          omega
        · omega

/-- A geometric leaf-join trace only merges or preserves connected
components. The exact number of merges is bounded by the list length. -/
theorem joinLeafPairs_componentCount_add_merges
    (code : MapCode)
    (pairs : List (Fin code.dartCount × Fin code.dartCount))
    (htrace : LeafPairPlanarityTrace code pairs) :
    ∃ merges : ℕ,
      (code.joinLeafPairs pairs).componentCount + merges =
        code.componentCount ∧
      merges ≤ pairs.length := by
  cases code with
  | mk n rotation pairing =>
      exact joinLeafPairs_componentCount_aux n pairing pairs rotation htrace

/-- In a planar leaf matching, each same-face join adds one face and
each cross-component join removes one face. The equation records the
combined effect without choosing which list entries are merges. -/
theorem joinLeafPairs_faceCount_add_twice_merges
    (code : MapCode) (hplane : code.IsPlanar)
    (pairs : List (Fin code.dartCount × Fin code.dartCount))
    (hdisjoint : LeafPairsDisjoint pairs)
    (hfixed : ∀ dart ∈ leafPairEndpoints pairs,
      code.rotation dart = dart)
    (htrace : LeafPairPlanarityTrace code pairs) :
    ∃ merges : ℕ,
      (code.joinLeafPairs pairs).faceCount + 2 * merges =
        code.faceCount + pairs.length ∧
      (code.joinLeafPairs pairs).componentCount + merges =
        code.componentCount ∧
      merges ≤ pairs.length := by
  obtain ⟨merges, hcomponents, hbound⟩ :=
    code.joinLeafPairs_componentCount_add_merges pairs htrace
  have hvertices := code.joinLeafPairs_vertexCount_add_length
    hplane.1 pairs hdisjoint hfixed
  have hedges : (code.joinLeafPairs pairs).edgeCount =
      code.edgeCount := rfl
  have hfinal := code.joinLeafPairs_isPlanar hplane pairs htrace
  have hEulerInitial : code.eulerCharacteristic =
      2 * (code.componentCount : ℤ) := by
    simpa [IsPlanar, HasTotalGenus] using hplane.2
  have hEulerFinal : (code.joinLeafPairs pairs).eulerCharacteristic =
      2 * ((code.joinLeafPairs pairs).componentCount : ℤ) := by
    simpa [IsPlanar, HasTotalGenus] using hfinal.2
  unfold eulerCharacteristic at hEulerInitial hEulerFinal
  refine ⟨merges, ?_, hcomponents, hbound⟩
  omega

end Undec.Core.Holant.Source.MapCode
