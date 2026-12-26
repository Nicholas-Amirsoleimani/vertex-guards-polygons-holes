module

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Compact
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.List.FinRange
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Vertex guards in polygons with holes: the two statements

Let `P` be a closed region of the plane bounded by `h + 1` pairwise disjoint simple polygons,
`n` corners altogether.

1. *At most `(n + h) / 3` (rounded down) of these corners see all of `P`*
   (`vertex_guards_polygon_with_holes`).
2. *Such corners can be computed in polynomial time: one program finds them for every `P` in at most
   `c n ^ d` steps, where `c` and `d` do not depend on `P`* (`vertex_guards_in_polynomial_time`).

This file contains everything that is needed to read the two theorems.  The definitions of polygons and
regions are those of `Plane/Statement.lean`, the machine is that of `Algorithm/Machine.lean`; the proofs
are in `Solution.lean`.  For the first theorem only the first part is needed.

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

/-! ## The algorithm

The machine is the usual random access machine with short words:
* it has registers `r 0, r 1, …` (a program names only finitely many) and a memory `m 0, m 1, …`;
  they hold natural numbers, and no number larger than the bound `W` may ever appear;
* the coordinates of the corners are real numbers and are not stored: a program learns about them only
  by three yes/no questions.  Two of them ask if the abscissa (or the height) of one corner is smaller
  than that of another.  The third one, `turn`, compares two directions, each given by two corners: does
  the first direction have to be turned to the left, by less than 180 degrees, to get the second one?
  This is the sign of one determinant (`ToLeft`);
* a question about a number that is not the number of a corner stops the machine without a result.

A program is a finite text, the same for all inputs, and `Run` counts one step for every instruction
that is carried out, also for every question. -/

namespace Algorithm

/-- The programs.  `r a` is the register with the number `a`, `m k` the memory cell with the
number `k`. -/
inductive Prog
  /-- `r a := k` -/
  | const (a k : ℕ)
  /-- `r a := r b + r c` -/
  | add (a b c : ℕ)
  /-- `r a := r b - r c` (0 if this is negative) -/
  | sub (a b c : ℕ)
  /-- `r a := m (r b)` -/
  | load (a b : ℕ)
  /-- `m (r a) := r b` -/
  | store (a b : ℕ)
  /-- `r a := 1` if corner `r b` lies further to the left than corner `r c`, otherwise `r a := 0` -/
  | lessX (a b c : ℕ)
  /-- `r a := 1` if corner `r b` lies lower than corner `r c`, otherwise `r a := 0` -/
  | lessY (a b c : ℕ)
  /-- `r a := 1` if the direction from corner `r b` to corner `r c` has to be turned to the left, by more
  than 0 and less than 180 degrees, to get the direction from corner `r d` to corner `r e`; otherwise
  (also if `r b` and `r c`, or `r d` and `r e`, are the same corner) `r a := 0` -/
  | turn (a b c d e : ℕ)
  /-- first `p`, then `q` -/
  | seq (p q : Prog)
  /-- if `r a < r b` then `p`, otherwise `q` -/
  | ifLess (a b : ℕ) (p q : Prog)
  /-- as long as `r a < r b`: `p` -/
  | whileLess (a b : ℕ) (p : Prog)

/-- What the machine holds at one moment. -/
@[ext] structure State where
  /-- the registers -/
  r : ℕ → ℕ
  /-- the memory -/
  m : ℕ → ℕ

/-- `v` is written into register `a`. -/
def State.setR (s : State) (a v : ℕ) : State := { s with r := Function.update s.r a v }

/-- `v` is written into memory cell `k`. -/
def State.setM (s : State) (k v : ℕ) : State := { s with m := Function.update s.m k v }

/-- The direction from `u` to `v` lies to the left of the direction from `p` to `q`: the determinant of
the two differences is positive. -/
def ToLeft (p q u v : ℝ × ℝ) : Prop :=
  0 < (q.1 - p.1) * (v.2 - u.2) - (q.2 - p.2) * (v.1 - u.1)

/-- `Run K W p s s' t`: the program `p`, started in the state `s`, stops in the state `s'` after
exactly `t` steps, and no constant, sum or answer that it writes is larger than `W`.  (`load` does not
compare: the numbers in the memory at the start are at most `n`.)  `K` is the list of the corners: `K[k]? = some p`
says that `p` is the place of corner number `k` (and that there is a corner with this number).
Every instruction costs one step, and so does every test of `ifLess` and `whileLess`. -/
inductive Run (K : List (ℝ × ℝ)) (W : ℕ) : Prog → State → State → ℕ → Prop
  | const {s : State} {a k : ℕ} : k ≤ W → Run K W (.const a k) s (s.setR a k) 1
  | add {s : State} {a b c : ℕ} : s.r b + s.r c ≤ W →
      Run K W (.add a b c) s (s.setR a (s.r b + s.r c)) 1
  | sub {s : State} {a b c : ℕ} : Run K W (.sub a b c) s (s.setR a (s.r b - s.r c)) 1
  | load {s : State} {a b : ℕ} : Run K W (.load a b) s (s.setR a (s.m (s.r b))) 1
  | store {s : State} {a b : ℕ} : Run K W (.store a b) s (s.setM (s.r a) (s.r b)) 1
  | lessX_yes {s : State} {a b c : ℕ} {p q : ℝ × ℝ} : K[s.r b]? = some p → K[s.r c]? = some q →
      p.1 < q.1 → 1 ≤ W →
      Run K W (.lessX a b c) s (s.setR a 1) 1
  | lessX_no {s : State} {a b c : ℕ} {p q : ℝ × ℝ} : K[s.r b]? = some p → K[s.r c]? = some q →
      ¬ p.1 < q.1 →
      Run K W (.lessX a b c) s (s.setR a 0) 1
  | lessY_yes {s : State} {a b c : ℕ} {p q : ℝ × ℝ} : K[s.r b]? = some p → K[s.r c]? = some q →
      p.2 < q.2 → 1 ≤ W →
      Run K W (.lessY a b c) s (s.setR a 1) 1
  | lessY_no {s : State} {a b c : ℕ} {p q : ℝ × ℝ} : K[s.r b]? = some p → K[s.r c]? = some q →
      ¬ p.2 < q.2 →
      Run K W (.lessY a b c) s (s.setR a 0) 1
  | turn_yes {s : State} {a b c d e : ℕ} {p q u v : ℝ × ℝ} : K[s.r b]? = some p → K[s.r c]? = some q →
      K[s.r d]? = some u → K[s.r e]? = some v → ToLeft p q u v → 1 ≤ W →
      Run K W (.turn a b c d e) s (s.setR a 1) 1
  | turn_no {s : State} {a b c d e : ℕ} {p q u v : ℝ × ℝ} : K[s.r b]? = some p → K[s.r c]? = some q →
      K[s.r d]? = some u → K[s.r e]? = some v → ¬ ToLeft p q u v →
      Run K W (.turn a b c d e) s (s.setR a 0) 1
  | seq {s s' s'' : State} {p q : Prog} {t t' : ℕ} : Run K W p s s' t → Run K W q s' s'' t' →
      Run K W (.seq p q) s s'' (t + t')
  | if_yes {s s' : State} {a b : ℕ} {p q : Prog} {t : ℕ} : s.r a < s.r b → Run K W p s s' t →
      Run K W (.ifLess a b p q) s s' (t + 1)
  | if_no {s s' : State} {a b : ℕ} {p q : Prog} {t : ℕ} : ¬ s.r a < s.r b → Run K W q s s' t →
      Run K W (.ifLess a b p q) s s' (t + 1)
  | while_stop {s : State} {a b : ℕ} {p : Prog} : ¬ s.r a < s.r b →
      Run K W (.whileLess a b p) s s 1
  | while_go {s s' s'' : State} {a b : ℕ} {p : Prog} {t t' : ℕ} : s.r a < s.r b →
      Run K W p s s' t → Run K W (.whileLess a b p) s' s'' t' →
      Run K W (.whileLess a b p) s s'' (t + t' + 1)

/-! ## Input and output -/

section
open Corners
variable {h : ℕ} (C : Fin (h + 1) → Polygon)

/-- All corners in one list: first those of `C 0`, in their order along the polygon, then those of
`C 1`, and so on.  Corner number `k` is the `k`-th in this list, counted from 0. -/
def corners : List Pt :=
  (List.finRange (h + 1)).flatMap fun i => (List.range (C i).N).map fun j : ℕ => (C i).corner j

/-- The input: `m 0` is the number of polygons, `m 1, …, m (h + 1)` are their numbers of corners.
All other cells and all registers are 0. -/
def start : State where
  r := fun _ => 0
  m := fun k => ((h + 1) :: (List.finRange (h + 1)).map fun i => (C i).N).getD k 0

/-- The output is right: `m 0` is a number `g ≤ (n + h) / 3`, the cells `m 1, …, m g` hold numbers of
corners, and every point of `P` is seen from one of these corners. -/
def GoodOutput (P : Set Pt) (s : State) : Prop :=
  s.m 0 ≤ ((∑ i, (C i).N) + h) / 3 ∧
  (∀ k < s.m 0, s.m (k + 1) < ∑ i, (C i).N) ∧
  ∀ x ∈ P, ∃ k < s.m 0, ∃ g, (corners C)[s.m (k + 1)]? = some g ∧ segment ℝ g x ⊆ P

end

end Algorithm

/-- **The guards can be computed in polynomial time.**  There are a program `p` and numbers `c`, `d`
such that for every region `P` bounded by `h + 1` polygons with `n = ∑ i, (C i).N` corners altogether,
`p` gets the number of polygons and their numbers of corners, learns about the coordinates only by the
three questions, each of which is one step, stops after at most `c n ^ d` steps, never holds a number
above `c n ^ d`, and leaves in the memory at most `(n + h) / 3` numbers of corners that together see all
of `P`. -/
theorem vertex_guards_in_polynomial_time :
    ∃ (p : Algorithm.Prog) (c d : ℕ),
      ∀ (h : ℕ) (C : Fin (h + 1) → Corners.Polygon) (P : Set (ℝ × ℝ)), Corners.IsRegion C P →
        ∃ (s : Algorithm.State) (t : ℕ),
          Algorithm.Run (Algorithm.corners C) (c * (∑ i, (C i).N) ^ d) p (Algorithm.start C) s t ∧
          t ≤ c * (∑ i, (C i).N) ^ d ∧ Algorithm.GoodOutput C P s := by
  sorry
