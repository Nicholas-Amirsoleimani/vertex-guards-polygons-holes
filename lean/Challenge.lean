module

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact
public import Mathlib.Data.ZMod.Basic

/-!
# Vertex guards in polygons with holes: the statement

*Let `P` be a closed region of the plane bounded by `h + 1` pairwise disjoint simple polygons,
`n` corners altogether.  Then at most `(n + h) / 3` (rounded down) of these corners see all of
`P`.*

This file contains everything that is needed to read the theorem.  The definitions are those of
`Plane/Statement.lean`; the proof is in `Solution.lean`.

No inside or outside of a polygon has to be defined: the region is given as a set, and the polygons
are its boundary.  A polygon with `h` holes is the case in which `P` is connected; then one of the
`h + 1` polygons is the outer boundary and the other `h` are the holes.  The edges may have any
direction, and no general position is assumed.  Holes that touch each other or the outer boundary
are excluded by `IsRegion.disjoint`.
-/

@[expose] public section

namespace Corners

/-- The plane. -/
abbrev Pt := ℝ × ℝ

/-- A simple closed polygon.
The corners are numbered cyclically; edge `i` goes from corner `i` to corner `i + 1`.
Corners of exactly 180 degrees are allowed.  Polygons with one or two corners are excluded by
`ne_next` and `consecutive`. -/
structure Polygon where
  /-- the number of corners -/
  N : ℕ
  [pos : NeZero N]
  /-- the corners -/
  corner : ZMod N → Pt
  /-- every edge has two different ends -/
  ne_next : ∀ i, corner i ≠ corner (i + 1)
  /-- neighboring edges meet only in their common corner -/
  consecutive : ∀ i, segment ℝ (corner i) (corner (i + 1)) ∩
      segment ℝ (corner (i + 1)) (corner (i + 1 + 1)) = {corner (i + 1)}
  /-- edges that are not neighbors have no point in common -/
  simple : ∀ i j, i ≠ j → i + 1 ≠ j → j + 1 ≠ i →
    Disjoint (segment ℝ (corner i) (corner (i + 1))) (segment ℝ (corner j) (corner (j + 1)))

attribute [instance] Polygon.pos

namespace Polygon

/-- Edge `i` as a set of points. -/
def edge (C : Polygon) (i : ZMod C.N) : Set Pt := segment ℝ (C.corner i) (C.corner (i + 1))

/-- The polygon as a set of points (a closed curve). -/
def carrier (C : Polygon) : Set Pt := ⋃ i, C.edge i

end Polygon

/-- `P` is a closed region bounded by the pairwise disjoint polygons `C 0, .., C h`:
`P` is compact, it is the closure of its interior, and its boundary is the union of the polygons.
(`P` need not be connected; the theorem is true without it.) -/
structure IsRegion {h : ℕ} (C : Fin (h + 1) → Polygon) (P : Set Pt) : Prop where
  disjoint : ∀ i j, i ≠ j → Disjoint (C i).carrier (C j).carrier
  compact : IsCompact P
  regular : closure (interior P) = P
  boundary : frontier P = ⋃ i, (C i).carrier

end Corners

/-- **Vertex guards in polygons with holes** (Conjecture 5.1 in J. O'Rourke, *Art Gallery Theorems
and Algorithms*, 1987; usually attributed to T. Shermer).
Let `P` be bounded by the `h + 1` polygons `C 0, .., C h`, with `n = ∑ i, (C i).N` corners
altogether.  Then there is a set `G` of at most `(n + h) / 3` corners (division of natural numbers,
so rounded down) such that every point `x` of `P` is seen from some `g` in `G`: the closed segment
from `g` to `x` lies in `P`.  If `P` is connected, `h` is the number of holes. -/
theorem vertex_guards_polygon_with_holes
    (h : ℕ) (C : Fin (h + 1) → Corners.Polygon) (P : Set (ℝ × ℝ)) (hP : Corners.IsRegion C P) :
    ∃ G : Finset (ℝ × ℝ),
      (∀ g ∈ G, ∃ i j, g = (C i).corner j) ∧
      G.card ≤ ((∑ i, (C i).N) + h) / 3 ∧
      ∀ x ∈ P, ∃ g ∈ G, segment ℝ g x ⊆ P := by
  sorry
