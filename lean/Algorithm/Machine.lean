module

public import Plane.Statement

/-!
# The machine and the statement about polynomial time

*There are a program and numbers `c`, `d` such that the program, started with the numbers of corners of
the `h + 1` boundary polygons of a region `P` with `n` corners and allowed to ask three questions about the
places of corners, stops after at most `c n ^ d` steps and has then
written down at most `(n + h) / 3` corners that guard `P`* (`PolynomialStatement`).

Together with `Plane/Statement.lean` (polygons and regions) only this file is needed to read the final
theorem.  Nothing here is hidden in a function that costs nothing: a program is a finite text in the
small language `Prog`, the same text for all inputs, and `Run` counts one step for every instruction
that is carried out.

The machine is the usual random access machine with short words:
* it has registers `r 0, r 1, …` (a program names only finitely many) and a memory `m 0, m 1, …`;
  they hold natural numbers, and no number larger than the bound `W` may ever appear;
* the coordinates of the corners are real numbers and are not stored: a program learns about them only
  by three yes/no questions.  Two of them ask if the abscissa (or the height) of one corner is smaller
  than that of another.  The third one, `turn`, compares two directions, each given by two corners: does
  the first direction have to be turned to the left, by less than 180 degrees, to get the second one?
  This is the sign of one determinant (`ToLeft`).  It is not only the question on which side of a line a
  corner lies: that is the case in which the two directions have a corner in common;
* every question counts as one step, whatever the coordinates are;
* a question about a number that is not the number of a corner stops the machine without a result.
-/

@[expose] public section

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

/-- **The main statement.**  There are one program and numbers `c`, `d` such that for every region with
`n` corners the program stops after at most `c n ^ d` steps, with numbers up to `c n ^ d` (words of
`O(log n)` bits), and has then written down at most `(n + h) / 3` corners that guard the region.  The
coordinates are arbitrary real numbers; the program learns about them only by the three questions
`lessX`, `lessY` and `turn`, and every question is one step.  That the input is a region is assumed; the
program does not test it. -/
def PolynomialStatement : Prop :=
  ∃ (p : Prog) (c d : ℕ), ∀ (h : ℕ) (C : Fin (h + 1) → Polygon) (P : Set Pt), IsRegion C P →
    ∃ (s : State) (t : ℕ), Run (corners C) (c * (∑ i, (C i).N) ^ d) p (start C) s t ∧
      t ≤ c * (∑ i, (C i).N) ^ d ∧ GoodOutput C P s

end

/-! ## Checks of the words

They are not needed for the theorem (more of them are in `Algorithm/Checks.lean`).  They
show that `Run` is a function of the start (so "the" state at the end and "the" number of steps make
sense), that the corner list is as long as it should be, and that a program cannot write more cells than
it has steps. -/

theorem Run.unique {K : List (ℝ × ℝ)} {W : ℕ} {p : Prog} {s s₁ s₂ : State} {t₁ t₂ : ℕ}
    (h₁ : Run K W p s s₁ t₁) (h₂ : Run K W p s s₂ t₂) : s₁ = s₂ ∧ t₁ = t₂ := by
  induction h₁ generalizing s₂ t₂ with
  | seq _ _ ih ih' =>
    cases h₂ with
    | seq a b => obtain ⟨rfl, rfl⟩ := ih a; obtain ⟨rfl, rfl⟩ := ih' b; exact ⟨rfl, rfl⟩
  | if_yes hc _ ih =>
    cases h₂ with
    | if_yes _ a => obtain ⟨rfl, rfl⟩ := ih a; exact ⟨rfl, rfl⟩
    | if_no hn _ => exact absurd hc hn
  | if_no hc _ ih =>
    cases h₂ with
    | if_yes hn _ => exact absurd hn hc
    | if_no _ a => obtain ⟨rfl, rfl⟩ := ih a; exact ⟨rfl, rfl⟩
  | while_stop hc =>
    cases h₂ with
    | while_stop _ => exact ⟨rfl, rfl⟩
    | while_go hn _ _ => exact absurd hn hc
  | while_go hc _ _ ih ih' =>
    cases h₂ with
    | while_stop hn => exact absurd hc hn
    | while_go _ a b => obtain ⟨rfl, rfl⟩ := ih a; obtain ⟨rfl, rfl⟩ := ih' b; exact ⟨rfl, rfl⟩
  | lessX_yes hp hq hc _ => cases h₂ with
    | lessX_yes _ _ _ _ => exact ⟨rfl, rfl⟩
    | lessX_no hp' hq' hn =>
      rw [hp] at hp'; rw [hq] at hq'; cases hp'; cases hq'; exact absurd hc hn
  | lessX_no hp hq hc => cases h₂ with
    | lessX_yes hp' hq' hn _ =>
      rw [hp] at hp'; rw [hq] at hq'; cases hp'; cases hq'; exact absurd hn hc
    | lessX_no _ _ _ => exact ⟨rfl, rfl⟩
  | lessY_yes hp hq hc _ => cases h₂ with
    | lessY_yes _ _ _ _ => exact ⟨rfl, rfl⟩
    | lessY_no hp' hq' hn =>
      rw [hp] at hp'; rw [hq] at hq'; cases hp'; cases hq'; exact absurd hc hn
  | lessY_no hp hq hc => cases h₂ with
    | lessY_yes hp' hq' hn _ =>
      rw [hp] at hp'; rw [hq] at hq'; cases hp'; cases hq'; exact absurd hn hc
    | lessY_no _ _ _ => exact ⟨rfl, rfl⟩
  | turn_yes hp hq hu hv hc _ => cases h₂ with
    | turn_yes _ _ _ _ _ _ => exact ⟨rfl, rfl⟩
    | turn_no hp' hq' hu' hv' hn =>
      rw [hp] at hp'; rw [hq] at hq'; rw [hu] at hu'; rw [hv] at hv'
      cases hp'; cases hq'; cases hu'; cases hv'; exact absurd hc hn
  | turn_no hp hq hu hv hc => cases h₂ with
    | turn_yes hp' hq' hu' hv' hn _ =>
      rw [hp] at hp'; rw [hq] at hq'; rw [hu] at hu'; rw [hv] at hv'
      cases hp'; cases hq'; cases hu'; cases hv'; exact absurd hn hc
    | turn_no _ _ _ _ _ => exact ⟨rfl, rfl⟩
  | _ => cases h₂; exact ⟨rfl, rfl⟩

theorem length_corners {h : ℕ} (C : Fin (h + 1) → Corners.Polygon) :
    (corners C).length = ∑ i, (C i).N := by
  simp [corners, List.length_flatMap, Fin.sum_univ_def]

/-- A program with `t` steps changes at most `t` memory cells. -/
theorem Run.changed {K : List (ℝ × ℝ)} {W : ℕ} {p : Prog} {s s' : State} {t : ℕ}
    (h : Run K W p s s' t) : ∃ A : Finset ℕ, A.card ≤ t ∧ ∀ k ∉ A, s'.m k = s.m k := by
  classical
  induction h with
  | @store s a b =>
    refine ⟨{s.r a}, by simp, fun k hk => ?_⟩
    simp only [Finset.mem_singleton] at hk
    simp [State.setM, Function.update_of_ne hk]
  | seq _ _ ih ih' =>
    obtain ⟨A, h1, h2⟩ := ih; obtain ⟨A', h1', h2'⟩ := ih'
    refine ⟨A ∪ A', (Finset.card_union_le _ _).trans (by omega), fun k hk => ?_⟩
    simp only [Finset.mem_union, not_or] at hk
    rw [h2' k hk.2, h2 k hk.1]
  | if_yes _ _ ih => obtain ⟨A, h1, h2⟩ := ih; exact ⟨A, by omega, h2⟩
  | if_no _ _ ih => obtain ⟨A, h1, h2⟩ := ih; exact ⟨A, by omega, h2⟩
  | while_go _ _ _ ih ih' =>
    obtain ⟨A, h1, h2⟩ := ih; obtain ⟨A', h1', h2'⟩ := ih'
    refine ⟨A ∪ A', (Finset.card_union_le _ _).trans (by omega), fun k hk => ?_⟩
    simp only [Finset.mem_union, not_or] at hk
    rw [h2' k hk.2, h2 k hk.1]
  | _ => exact ⟨∅, by simp, fun k _ => rfl⟩

end Algorithm
