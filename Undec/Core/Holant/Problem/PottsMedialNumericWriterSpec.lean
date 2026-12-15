module

public import Undec.Core.Holant.Problem.PottsMedialNumericEdgeFormula
public import Undec.Core.Holant.Statement.DisjointUnionMachine
public import Mathlib.Tactic

/-!
# Total numeric specification for the medial query writer

The program to be built prints this code from two ordinary source tables.
The definition is total on arbitrary tables. On certified source maps, the
sorted lower-endpoint scan and the inverse-rotation scan identify it with
the exact typed `rawCode`.
-/

@[expose] public section

namespace Undec.Core.Holant.Problem.PottsMedial

open Undec.Core.Holant.Statement

/-- The physical strand position in a successor block is reversed. -/
def numericReversedStrand (u index : ℕ) : ℕ :=
  u - 1 - index

/-- The source pairing table is scanned once for smaller darts. -/
def numericSiteDarts (tables : List ℕ × List ℕ) : List ℕ :=
  (List.range tables.1.length).filter
    (fun dart => dart < Potts.numericPairedDart tables dart)

/-- The four physical blocks of one medial site. -/
def numericSitePorts
    (tables : List ℕ × List ℕ) (u dart : ℕ) : List ℕ :=
  (List.range u).map
      (numericCableEdge u dart 0) ++
    (List.range u).map
      (fun index => numericCableEdge u dart 1
        (numericReversedStrand u index)) ++
    (List.range u).map
      (numericCableEdge u (Potts.numericPairedDart tables dart) 0) ++
    (List.range u).map
      (fun index => numericCableEdge u
        (Potts.numericPairedDart tables dart) 1
        (numericReversedStrand u index))

/-- The right-shore equality turn joins an own port to the successor
port at its preceding dart in the source rotation. -/
def numericTurnPorts
    (tables : List ℕ × List ℕ) (u dart index : ℕ) : List ℕ :=
  [numericCableEdge u dart 0 index,
    numericCableEdge u (Potts.numericPreviousDart tables dart) 1 index]

def numericSiteRow
    (tables : List ℕ × List ℕ) (u siteLabel dart : ℕ) : NumericRow :=
  (siteLabel, numericSitePorts tables u dart)

def numericTurnRow
    (tables : List ℕ × List ℕ) (u turnLabel dart index : ℕ) :
    NumericRow :=
  (turnLabel, numericTurnPorts tables u dart index)

/-- A total numeric source-table transformation. `u` and the two
labels are fixed parameters of the reduction. -/
def numericMedialCode
    (tables : List ℕ × List ℕ)
    (u siteLabel turnLabel : ℕ) : NumericCode :=
  let n := tables.1.length
  (2 * n * u,
    ((numericSiteDarts tables).map
        (numericSiteRow tables u siteLabel),
      (List.range n).flatMap fun dart =>
        (List.range u).map
          (numericTurnRow tables u turnLabel dart)))

@[simp] theorem numericSitePorts_length
    (tables : List ℕ × List ℕ) (u dart : ℕ) :
    (numericSitePorts tables u dart).length = 4 * u := by
  simp [numericSitePorts]
  omega

@[simp] theorem numericTurnPorts_length
    (tables : List ℕ × List ℕ) (u dart index : ℕ) :
    (numericTurnPorts tables u dart index).length = 2 := rfl

@[simp] theorem numericMedialCode_right_length
    (tables : List ℕ × List ℕ) (u siteLabel turnLabel : ℕ) :
    (numericMedialCode tables u siteLabel turnLabel).2.2.length =
      tables.1.length * u := by
  simp [numericMedialCode]

end Undec.Core.Holant.Problem.PottsMedial
