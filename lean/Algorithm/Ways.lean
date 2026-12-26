module

public import Algorithm.Number

/-!
# On which side of a polygon is the region?

Not needed to read the final theorem.  The polygons are given in any directions.  `keep p` says whether the
region lies on the left of polygon `p` in the given direction.  For this take the first edge of the polygon
that is not vertical, and a point just above it, near its left end: the region contains the point if an odd
number of edges lies below it.  `sgL` is the table of the next corner with the region on the left.
-/

@[expose] public section

namespace Algorithm

open Corners

/-- The left end of the edge `e`. -/
def lo (I : Input) (nx : List ℕ) (e : ℕ) : ℕ := if lX I e (gt nx e) then e else gt nx e

/-- The right end of the edge `e`. -/
def hi (I : Input) (nx : List ℕ) (e : ℕ) : ℕ := if lX I e (gt nx e) then gt nx e else e

/-- The edge `e` is not vertical. -/
def slant (I : Input) (nx : List ℕ) (e : ℕ) : Bool := lX I e (gt nx e) || lX I (gt nx e) e

/-- The edge `g` lies below the points just above the edge `e` near its left end. -/
def under (I : Input) (nx : List ℕ) (e g : ℕ) : Bool :=
  let a := lo I nx e
  let b := hi I nx e
  let u := lo I nx g
  let v := hi I nx g
  lX I u v && !lX I a u && lX I a v &&
    (decide (g = e) || tn I u v u a || (!tn I u a u v && tn I u v a b))

/-- The region lies above the edge `e`. -/
def above (I : Input) (nx : List ℕ) (e : ℕ) : Bool :=
  decide (((List.range nx.length).filter fun g => under I nx e g).length % 2 = 1)

/-- The region lies on the left of the polygon `p` in the given direction. -/
def keep (I : Input) (nx pl : List ℕ) (p : ℕ) : Bool :=
  match (List.range nx.length).find? fun e => decide (gt pl e = p) && slant I nx e with
  | none => true
  | some e => above I nx e == lX I e (gt nx e)

/-- The next corner of the same polygon, with the region on the left. -/
def sgL (I : Input) : List ℕ :=
  let nx := nxtL I.1
  let pv := prvL I.1
  let pl := polL I.1
  let kp := (List.range I.1.length).map fun p => if keep I nx pl p then 1 else 0
  (List.range nx.length).map fun k => if gt kp (gt pl k) = 1 then gt nx k else gt pv k

@[simp] theorem length_sgL (I : Input) : (sgL I).length = I.1.sum := by simp [sgL]

/-! ## They are polynomial -/

@[fun_prop] theorem poly_lo : Poly fun p : Input × List ℕ × ℕ => lo p.1 p.2.1 p.2.2 := by poly [lo]
@[fun_prop] theorem poly_hi : Poly fun p : Input × List ℕ × ℕ => hi p.1 p.2.1 p.2.2 := by poly [hi]
@[fun_prop] theorem poly_slant : Poly fun p : Input × List ℕ × ℕ => slant p.1 p.2.1 p.2.2 := by
  poly [slant]
@[fun_prop] theorem poly_under : Poly fun p : Input × List ℕ × ℕ × ℕ =>
    under p.1 p.2.1 p.2.2.1 p.2.2.2 := by poly [under]
@[fun_prop] theorem poly_above : Poly fun p : Input × List ℕ × ℕ => above p.1 p.2.1 p.2.2 := by
  poly [above]
@[fun_prop] theorem poly_keep : Poly fun p : Input × List ℕ × List ℕ × ℕ =>
    keep p.1 p.2.1 p.2.2.1 p.2.2.2 := by poly [keep]
@[fun_prop] theorem poly_sgL : Poly sgL := by poly [sgL]

end Algorithm
