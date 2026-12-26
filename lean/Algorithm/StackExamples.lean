module

public import Algorithm.Stack

/-!
# How to use the recursion of `Algorithm/Stack.lean`

Not needed to read the final theorem.

1. Write `step`, and show that it is `Poly` (tactic `poly`); it may have a context as first argument.
2. Define the function as `solve step n b i s₀`; then `poly` shows that it is `Poly`.
3. Choose `Ok`, `Spec`, `c` for the fixed input and apply `solve_right`.  For every question that is
   `Ok` one goes through `step`: `Ends.ask` for each question that it asks (with any right answer for
   what follows), `Ends.done` at the end, `Ends.asks` for a whole list of questions.  The bound `b` for
   the sizes must follow from `Ok` and `Spec`; if it doesn't, add it to them.

If a function `f` exists in Lean already, take `Spec i s := s = f i`.
-/

@[expose] public section

namespace Algorithm.StackExamples

/-! ### Quicksort: all questions are known at once -/

/-- The parts of a list: the later elements that are at most the first one, and the larger ones. -/
def small : List ℕ → List (List ℕ)
  | [] => []
  | x :: l => [l.filter fun y => y ≤ x, l.filter fun y => ¬y ≤ x]

/-- The sorted list, from the two sorted parts.  (Written without `match`: `poly` can't go through a
`match` with a case `_` that stands for several constructors.) -/
def glue (l : List ℕ) (as : List (List ℕ)) : List ℕ := as.getD 0 [] ++ (l.take 1 ++ as.getD 1 [])

/-- Sorts a list by calls to itself. -/
def qsort (l : List ℕ) : List ℕ := solve (parts small glue) (2 * l.length + 1) (size l) l []

@[fun_prop] theorem poly_small : Poly small := by poly [small]

@[fun_prop] theorem poly_glue : Poly fun p : List ℕ × List (List ℕ) => glue p.1 p.2 := by poly [glue]

theorem poly_qsort : Poly qsort := by poly [qsort]

theorem qsort_right (l : List ℕ) : (qsort l).Perm l ∧ (qsort l).Pairwise (· ≤ ·) := by
  refine solve_parts (fun m => size m ≤ size l) (fun m (s : List ℕ) => s.Perm m ∧ s.Pairwise (· ≤ ·))
    (fun m => 2 * m.length + 1) (fun m h => h) (fun m s h hs => hs.1.size_eq.trans_le h)
    ?_ ?_ ?_ le_rfl le_rfl _
  · intro m hm j hj
    cases m with
    | nil => simp [small] at hj
    | cons x m =>
      have h1 := size_filter_le (fun y => decide (y ≤ x)) m
      have h2 := size_filter_le (fun y => decide (¬y ≤ x)) m
      rw [size_cons] at hm
      simp only [small, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl <;> omega
  · intro m _
    cases m with
    | nil => simp [small]
    | cons x m =>
      have := (List.filter_append_perm (fun y => decide (y ≤ x)) m).length_eq
      simp only [List.length_append, ← decide_not] at this
      simp only [small, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons]
      omega
  · intro m _ as h
    cases m with
    | nil => cases h; simp [glue]
    | cons x m =>
      obtain ⟨s, _, h1, h', rfl⟩ := List.forall₂_cons_left_iff.1 h
      obtain ⟨t, _, h2, h'', rfl⟩ := List.forall₂_cons_left_iff.1 h'
      obtain rfl := List.forall₂_nil_left_iff.1 h''
      have h3 : (s ++ t).Perm m := (h1.1.append h2.1).trans (by
        simpa only [decide_not] using List.filter_append_perm (fun y => decide (y ≤ x)) m)
      have h4 : ∀ y ∈ s, y ≤ x := fun y hy => by simpa using (List.mem_filter.1 (h1.1.subset hy)).2
      have h5 : ∀ y ∈ t, x < y := fun y hy => by simpa using (List.mem_filter.1 (h2.1.subset hy)).2
      refine ⟨List.perm_middle.trans (h3.cons x), ?_⟩
      refine List.pairwise_append.2 ⟨h1.2, List.pairwise_cons.2 ⟨fun y hy => (h5 y hy).le, h2.2⟩, ?_⟩
      intro y hy z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact h4 y hy
      · exact (h4 y hy).trans (h5 z hz).le

/-! ### A second question that depends on the first answer, and a context -/

/-- The first multiple of `q` in `l`: look into the first half; only if there is none, look into the
second half. -/
def step (q : ℕ) (l : List ℕ) (as : List (Option ℕ)) : Option (List ℕ) × Option ℕ :=
  if l.length ≤ 1 then (none, l.find? fun x => x % q = 0) else
    match as with
    | [] => (some (l.take (l.length / 2)), none)
    | [none] => (some (l.drop (l.length / 2)), none)
    | [some x] => (none, some x)
    | _ :: s :: _ => (none, s)

/-- The first multiple of `q` in `l`, by calls to itself. -/
def first (q : ℕ) (l : List ℕ) : Option ℕ := solve (step q) (2 * l.length + 1) (size l + 2) l none

@[fun_prop]
theorem poly_step : Poly fun p : ℕ × List ℕ × List (Option ℕ) => step p.1 p.2.1 p.2.2 := by
  poly [step]

theorem poly_first : Poly fun p : ℕ × List ℕ => first p.1 p.2 := by poly [first]

theorem first_right (q : ℕ) (l : List ℕ) : first q l = l.find? fun x => x % q = 0 := by
  refine solve_right (step := step q) (fun m => size m ≤ size l)
    (fun m s => s = m.find? fun x => x % q = 0) (fun m => max 1 (2 * m.length - 1))
    (fun m _ => le_max_left _ _) (fun m h => h.trans (by omega)) (fun m s h hs => ?_) (fun m h => ?_)
    le_rfl (by omega) none
  · cases s with
    | none => simp
    | some x =>
      have := size_le_of_mem (List.mem_of_find?_eq_some hs.symm)
      rw [size_some]; omega
  · by_cases hm : m.length ≤ 1
    · exact .done (ite_eq_left hm) rfl
    have e := List.take_append_drop (m.length / 2) m
    refine .ask (m.take (m.length / 2)) (max 1 (2 * (m.drop (m.length / 2)).length - 1))
      (by simp [step, hm]) ((size_take_le _ _).trans h) ?_ fun s hs => ?_
    · simp only [List.length_take, List.length_drop]; omega
    cases s with
    | some x =>
      refine .done (s := some x) (by simp [step, hm]) ?_
      rw [← e, List.find?_append, ← hs]; rfl
    | none =>
      refine .ask (m.drop (m.length / 2)) 0 (by simp [step, hm]) ((size_drop_le _ _).trans h) le_rfl
        fun s' hs' => .done (s := s') (by simp [step, hm]) ?_
      rw [← e, List.find?_append, ← hs]; exact hs'

end Algorithm.StackExamples
