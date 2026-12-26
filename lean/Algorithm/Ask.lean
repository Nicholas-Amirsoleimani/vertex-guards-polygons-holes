module

public import Algorithm.Reduce
public import Algorithm.PolyLemmas
public import Plane.Tri

/-!
# The three questions, as functions of the input

Not needed to read the final theorem.  `lX`, `lY`, `tn` read the answers of `lessX`, `lessY`, `turn` in the
tables of the input; `lX_input`, `lY_input`, `tn_input` say what they mean.  `gt l i` is the entry `i` of a
list of numbers, 0 outside; `gi l i` is the entry, and `i` itself outside.
-/

@[expose] public section

namespace Algorithm

open Corners

/-- The entry `i` of `l`, 0 outside. -/
def gt (l : List ℕ) (i : ℕ) : ℕ := l.getD i 0

/-- The entry `i` of `l`, `i` itself outside. -/
def gi (l : List ℕ) (i : ℕ) : ℕ := l.getD i i

theorem gt_def (l : List ℕ) (i : ℕ) : gt l i = l.getD i 0 := rfl
theorem gi_def (l : List ℕ) (i : ℕ) : gi l i = l.getD i i := rfl

@[fun_prop] theorem poly_gt : Poly fun p : List ℕ × ℕ => gt p.1 p.2 := by poly [gt]
@[fun_prop] theorem poly_gi : Poly fun p : List ℕ × ℕ => gi p.1 p.2 := by poly [gi]

/-- Corner `a` lies further to the left than corner `b`. -/
def lX (I : Input) (a b : ℕ) : Bool := decide (gt (I.2.1.getD a []) b = 1)

/-- Corner `a` lies lower than corner `b`. -/
def lY (I : Input) (a b : ℕ) : Bool := decide (gt (I.2.2.1.getD a []) b = 1)

/-- The direction from corner `c` to corner `d` lies to the left of the direction from corner `a` to
corner `b`. -/
def tn (I : Input) (a b c d : ℕ) : Bool :=
  decide (gt (((I.2.2.2.getD a []).getD b []).getD c []) d = 1)

@[fun_prop] theorem poly_lX : Poly fun p : Input × ℕ × ℕ => lX p.1 p.2.1 p.2.2 := by poly [lX]
@[fun_prop] theorem poly_lY : Poly fun p : Input × ℕ × ℕ => lY p.1 p.2.1 p.2.2 := by poly [lY]
@[fun_prop] theorem poly_tn : Poly fun p : Input × ℕ × ℕ × ℕ × ℕ =>
    tn p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by poly [tn]

section
variable {z : List ℕ} {K : List Pt} {a b c d : ℕ}

theorem lX_input (ha : a < K.length) (hb : b < K.length) :
    lX (inputOf z K) a b = true ↔ (K.getD a (0, 0)).1 < (K.getD b (0, 0)).1 := by
  rw [lX, decide_eq_true_iff]
  change ((table K.length fun i => (K.getD i (0, 0)).1).getD a []).getD b 0 = 1 ↔ _
  rw [table_getD ha hb]
  split_ifs with h1
  · exact iff_of_true rfl h1
  · exact iff_of_false (by simp) h1

theorem lY_input (ha : a < K.length) (hb : b < K.length) :
    lY (inputOf z K) a b = true ↔ (K.getD a (0, 0)).2 < (K.getD b (0, 0)).2 := by
  rw [lY, decide_eq_true_iff]
  change ((table K.length fun i => (K.getD i (0, 0)).2).getD a []).getD b 0 = 1 ↔ _
  rw [table_getD ha hb]
  split_ifs with h1
  · exact iff_of_true rfl h1
  · exact iff_of_false (by simp) h1

theorem tn_input (ha : a < K.length) (hb : b < K.length) (hc : c < K.length) (hd : d < K.length) :
    tn (inputOf z K) a b c d = true ↔
      ToLeft (K.getD a (0, 0)) (K.getD b (0, 0)) (K.getD c (0, 0)) (K.getD d (0, 0)) := by
  rw [tn, decide_eq_true_iff]
  change ((((turnTable K).getD a []).getD b []).getD c []).getD d 0 = 1 ↔ _
  rw [turnTable_getD ha hb hc hd]
  split_ifs with h1
  · exact iff_of_true rfl h1
  · exact iff_of_false (by simp) h1

end

/-- Two directions that start at the same point: the turn of the triangle. -/
theorem toLeft_ccw {a b c : Pt} : ToLeft a b a c ↔ 0 < ccw a b c := Iff.rfl

end Algorithm
