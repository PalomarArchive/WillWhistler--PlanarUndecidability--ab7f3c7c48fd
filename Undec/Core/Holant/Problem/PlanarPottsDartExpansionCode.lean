module

public import Undec.Core.Holant.Problem.PlanarPottsPolynomial
public import Undec.Core.Holant.Problem.PottsBipartiteEqualityChain
public import Undec.Core.Holant.Source.MapPermutations

/-!
# A fixed-palette bipartite code for a plane map

For each map dart there is one trivalent left equality vertex. The
right vertices are binary equality strands for the rotation steps and
binary Potts interactions for paired graph edges. Three incidence
labels per dart give linear raw-code size. The rotation-step strand
from `dart` joins its left vertex to that of `rotation dart`.

This file fixes the numbering and elementary row facts. Well-formedness,
planarity, and semantic value are proved in later files.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.Potts

open Undec.Core.Holant.Source
open Undec.Core.Holant.Statement

/-- The outgoing incidence of a rotation identity strand. -/
def tailEdge (n : ℕ) (dart : Fin n) : Fin (3 * n) :=
  ⟨dart.val, by omega⟩

/-- The incoming incidence of a rotation identity strand. -/
def headEdge (n : ℕ) (dart : Fin n) : Fin (3 * n) :=
  ⟨n + dart.val, by omega⟩

/-- The incidence of the interaction carried by a dart. -/
def interactionEdge (n : ℕ) (dart : Fin n) : Fin (3 * n) :=
  ⟨2 * n + dart.val, by omega⟩

/-- The smaller dart of each paired graph edge, in numeric order. -/
def edgeRepresentatives (code : MapCode) : List (Fin code.dartCount) :=
  (List.finRange code.dartCount).filter
    (fun dart => dart < code.pairing dart)

theorem mem_edgeRepresentatives_iff (code : MapCode)
    (dart : Fin code.dartCount) :
    dart ∈ edgeRepresentatives code ↔
      dart < code.pairing dart := by
  simp [edgeRepresentatives]

theorem edgeRepresentatives_nodup (code : MapCode) :
    (edgeRepresentatives code).Nodup := by
  exact List.Nodup.filter _ (List.nodup_finRange _)

/-- One trivalent left row per dart. The incoming identity port is
named by the preceding dart in the vertex rotation. -/
noncomputable def dartLeftRow (input : PlanarPottsInput)
    (dart : Fin input.val.dartCount) :
    Row (3 * input.val.dartCount) :=
  { label := 1
    ports := [tailEdge _ dart,
      interactionEdge _ dart,
      headEdge _
        ((input.val.rotationPermutation input.property.1).symm dart)] }

/-- One binary right equality row per rotation step. -/
def rotationIdentityRow (code : MapCode)
    (dart : Fin code.dartCount) :
    Row (3 * code.dartCount) :=
  { label := 1
    ports := [tailEdge _ dart,
      headEdge _ dart] }

/-- One binary right interaction row per paired graph edge. -/
def pairedInteractionRow (code : MapCode)
    (representative : Fin code.dartCount) :
    Row (3 * code.dartCount) :=
  { label := 0
    ports := [interactionEdge _ representative,
      interactionEdge _ (code.pairing representative)] }

/-- The fixed-palette incidence expansion of the named planar Potts
map. It has one left row per dart and right rows for rotation steps
followed by paired graph edges. -/
noncomputable def dartExpansionCode
    (input : PlanarPottsInput) : RawCode where
  edgeCount := 3 * input.val.dartCount
  left := List.ofFn (dartLeftRow input)
  right :=
    List.ofFn (rotationIdentityRow input.val) ++
      (edgeRepresentatives input.val).map
        (pairedInteractionRow input.val)

@[simp] theorem dartExpansionCode_left_length
    (input : PlanarPottsInput) :
    (dartExpansionCode input).left.length =
      input.val.dartCount := by
  simp [dartExpansionCode]

@[simp] theorem dartExpansionCode_right_length
    (input : PlanarPottsInput) :
    (dartExpansionCode input).right.length =
      input.val.dartCount +
        (edgeRepresentatives input.val).length := by
  simp [dartExpansionCode]

@[simp] theorem dartLeftRow_ports_length
    (input : PlanarPottsInput)
    (dart : Fin input.val.dartCount) :
    (dartLeftRow input dart).ports.length = 3 := rfl

@[simp] theorem rotationIdentityRow_ports_length
    (code : MapCode) (dart : Fin code.dartCount) :
    (rotationIdentityRow code dart).ports.length = 2 := rfl

@[simp] theorem pairedInteractionRow_ports_length
    (code : MapCode)
    (representative : Fin code.dartCount) :
    (pairedInteractionRow code representative).ports.length = 2 := rfl

end Undec.Core.Holant.Problem.Potts
