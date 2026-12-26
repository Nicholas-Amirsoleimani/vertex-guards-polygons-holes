module

public import Algorithm.PolyLemmas

/-!
# How to use the tools for `Poly`

Not needed to read the final theorem.

* Write the algorithm as ordinary functions on `ℕ`, `Bool`, `Fin n`, pairs, options and lists, and show
  `Poly` for one function after the other with the tactic `poly`; tag each result with `@[fun_prop]`,
  then `poly` uses it for the next function.  A function of several arguments is stated for the tuple
  of its arguments: `Poly fun p : A × B × C => f p.1 p.2.1 p.2.2`.  `poly [f]` unfolds `f` first.
* Function arguments (of `map`, `filter`, `any`, …) may use everything in their context.
* `if p then … else …` needs `Poly fun a => decide (p a)`.  There are lemmas for `<`, `≤`, `=`, `≠`
  (all encoded types), `∣`, `∈`, `⊆`, `∧`, `∨`, `¬`, `→`, `↔`, `∀ i < n`, `∃ i < n`, `∀ x ∈ l`, `∃ x ∈ l`,
  `Nodup`, `Pairwise`.  Own conditions are best defined as functions to `Bool`; for one with values in
  `Prop` the lemma has to be stated as for `Good` below, with a function for every argument.
  `if h : p then … else …` works too, with the proof `h` used in `l[i]`, `l.head h`, `o.get h`.
* Loops (`f^[n] x`, `foldl`, `foldr`, `Nat.rec`) are the only place where something has to be shown by
  hand, because the state could grow too much.  Loops whose state is made of `Bool`, `Fin n`, pairs and
  options need nothing, nor do sums and lists that are only collected (`s + f b`, `s ++ f b`, `f b :: s`).
  Put every other loop into a function of its own.  For the others choose one of
    - `Poly.iterate_grow'`, `Poly.foldl_grow'`, `Poly.foldr_grow'`: a step adds at most `C` to the size
      of the state;
    - `Poly.iterate_inv'`, `Poly.foldl_inv'`, `Poly.foldr_inv'`: an invariant `I` that bounds the size
      by `B`;
    - `Poly.iterate'`, `Poly.foldl'`, `Poly.foldr'`, `Poly.nat_rec'`: a bound `B` for the size of all
      states on the way.
  Only the statements about `size` are left to show: `size n = n + 1`, `size (a, b) = size a + size b + 1`,
  `size (b :: l) = size b + size l + 1` (all `simp` lemmas), and the list of bounds at the end of
  `Algorithm/PolyLemmas4.lean`.  `B` and `C` may contain `size` too; `poly` shows that they are bounded.
  The names without `'` take the other hypotheses explicitly.
* The size of a number is the number: `2 ^ n` is not `Poly`, `n ^ 3` is.
-/

@[expose] public section

namespace Algorithm.PolyExamples

/-! ### Without loops -/

example : Poly fun l : List (ℕ × ℕ) => l.filter fun p => p.1 < p.2 := by poly

example : Poly fun l : List (ℕ × ℕ) => l.map fun (x, y) => (y, x * y + 3) := by poly

example : Poly fun p : List (List ℕ) × ℕ =>
    ((p.1.getD p.2 []).map fun x => (p.1.getD x []).length).sum := by poly

example : Poly fun a : ℕ × List (List ℕ) =>
    (List.range a.1).flatMap fun i => ((List.range a.1).filter fun j =>
      j ∈ a.2.getD i [] ∧ ¬i = j).map fun j => (i, j) := by poly

example : Poly fun a : ℕ × List (List ℕ) => if ∀ i < a.1, ∃ j ∈ a.2.getD i [], j ≠ i ∧ j < a.1
    then some ((a.2.map List.length).argmin fun n => n % 7) else none := by poly

example : Poly fun a : List (ℕ × ℕ) × ℕ => (a.1.mergeSort fun p q => p.1 * a.2 ≤ q.1 * a.2).zip
    (List.range (a.1.length / 2)) := by poly

example : Poly fun a : List (Option ℕ) × List ℕ => a.1.map fun o =>
    match o, a.2 with
    | none, _ => 0
    | some n, [] => n
    | some n, m :: l => n + m + l.length := by poly

example : Poly fun a : ℕ × ℕ => match a.1 with
    | 0 => [a.2]
    | n + 1 => [n, a.2] := by poly

example : Poly fun a : List ℕ × ℕ => if h : a.2 + 1 < a.1.length then a.1[a.2] + a.1[a.2 + 1] else 0 := by
  poly

example : Poly fun a : List ℕ × ℕ => a.1.map fun x => a.1.foldl (fun s y => s + x * y) a.2 := by poly

example : PBdd fun a : List (List ℕ) × ℕ => size a.1 * 5 + a.2 ^ 2 := by poly

/-! ### A function, and a function that uses it -/

/-- `i` and `j` are neighbors. -/
def adj (g : List (List ℕ)) (i j : ℕ) : Bool := (g.getD i []).contains j || (g.getD j []).contains i

@[fun_prop]
theorem poly_adj : Poly fun p : List (List ℕ) × ℕ × ℕ => adj p.1 p.2.1 p.2.2 := by poly [adj]

/-- All edges. -/
def edges (g : List (List ℕ)) : List (ℕ × ℕ) :=
  let n := g.length
  (List.range n).flatMap fun i => ((List.range i).filter fun j => adj g i j).map fun j => (i, j)

@[fun_prop]
theorem poly_edges : Poly edges := by poly [edges]

example : Poly fun g : List (List ℕ) × ℕ => (edges g.1).length + if adj g.1 0 g.2 then 1 else 0 := by
  poly

/-- A condition with values in `Prop`. -/
def Good (l : List ℕ) (i : ℕ) : Prop := ∀ x ∈ l, x < i

instance (l : List ℕ) (i : ℕ) : Decidable (Good l i) := inferInstanceAs (Decidable (∀ x ∈ l, x < i))

@[fun_prop]
theorem poly_good {α : Type} [Enc α] {l : α → List ℕ} {i : α → ℕ} (hl : Poly l) (hi : Poly i) :
    Poly fun a => decide (Good (l a) (i a)) := by poly [Good]

example : Poly fun a : List (List ℕ) × ℕ => a.1.filter fun l => Good l (a.2 + 1) ∧ ¬Good l 3 := by
  poly

/-! ### A run that writes into a table: the size grows by a bounded amount -/

/-- How often every number below `n` occurs in `l`. -/
def counts (n : ℕ) (l : List ℕ) : List ℕ :=
  l.foldl (fun t i => t.modify i (· + 1)) (List.replicate n 0)

@[fun_prop]
theorem poly_counts : Poly fun p : ℕ × List ℕ => counts p.1 p.2 := by
  unfold counts
  exact .foldl_grow' (fun _ _ => 1) fun a t i _ => size_modify_le _ _ _ fun n _ => by simp

/-- Writes `x` at every place `i` of the list of pairs `(i, x)`. -/
def writeAll (t : List ℕ) (l : List (ℕ × ℕ)) : List ℕ := l.foldl (fun t p => t.set p.1 p.2) t

@[fun_prop]
theorem poly_writeAll : Poly fun p : List ℕ × List (ℕ × ℕ) => writeAll p.1 p.2 := by
  unfold writeAll
  exact .foldl_grow' (fun _ p => size p.2) fun a t p _ => size_set_le _ _ _

/-! ### Breadth-first search: an invariant bounds the size -/

/-- One round: a place is reached if it was, or if a neighbor was. -/
def round (g : List (List ℕ)) (t : List Bool) : List Bool :=
  (List.range g.length).map fun i =>
    t.getD i false || (List.range g.length).any fun j => adj g i j && t.getD j false

@[fun_prop]
theorem poly_round : Poly fun p : List (List ℕ) × List Bool => round p.1 p.2 := by poly [round]

/-- The places that can be reached from `s`, as a table. -/
def reach (g : List (List ℕ)) (s : ℕ) : List Bool :=
  (round g)^[g.length] ((List.range g.length).map fun i => i == s)

@[fun_prop]
theorem poly_reach : Poly fun p : List (List ℕ) × ℕ => reach p.1 p.2 := by
  unfold reach
  exact .iterate_inv' (fun a _ t => t.length ≤ a.1.length) (fun a => a.1.length * 3 + 1)
    (fun a => by simp) (fun a i t _ _ => by simp [round])
    fun a i t _ ht => size_list_le' (fun b _ => size_bool_le b) ht

/-- The same with the list of all reached places. -/
def reach' (g : List (List ℕ)) (s : ℕ) : List ℕ :=
  (fun l => (l ++ l.flatMap fun i => g.getD i []).dedup)^[g.length] [s]

theorem poly_reach' : Poly fun p : List (List ℕ) × ℕ => reach' p.1 p.2 := by
  unfold reach'
  refine .iterate_inv' (fun a _ l => l.Nodup ∧ l ⊆ a.2 :: a.1.flatten)
    (fun a => size (a.2 :: a.1.flatten)) (fun a => by simp) (fun a i l _ hl => ?_)
    fun a i l _ hl => size_le_of_nodup_of_subset hl.1 hl.2
  refine ⟨List.nodup_dedup _, fun x hx => ?_⟩
  rw [List.mem_dedup, List.mem_append, List.mem_flatMap] at hx
  rcases hx with hx | ⟨i, _, hx⟩
  · exact hl.2 hx
  · refine List.mem_cons_of_mem _ (List.mem_flatten.2 ⟨a.1.getD i [], ?_, hx⟩)
    rw [List.getD_eq_getElem?_getD] at hx ⊢
    cases h : a.1[i]? with
    | none => simp [h] at hx
    | some m => simpa [h] using List.mem_of_getElem? h

/-! ### Recursion on a number is a loop -/

/-- Some recursive function with a counter. -/
def halve : ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, s => s
  | n + 1, s => halve n (s.1 / 2, s.2 + s.1 % 2)

theorem poly_halve : Poly fun p : ℕ × ℕ × ℕ => halve p.1 p.2 := by
  have e : ∀ n s, halve n s = (fun s : ℕ × ℕ => (s.1 / 2, s.2 + s.1 % 2))^[n] s := by
    intro n
    induction n with
    | zero => intro s; rfl
    | succ n ih => intro s; rw [halve, ih]; rfl
  simp only [e]
  refine .iterate_grow' (fun _ => 1) fun a s => ?_
  simp only [size_pair, size_prod s, size_nat]
  omega

/-! ### A structure -/

/-- A rectangle. -/
structure Rect where
  (x y w h : ℕ)

/-- The fields as a tuple. -/
def Rect.toTuple (r : Rect) : ℕ × ℕ × ℕ × ℕ := (r.x, r.y, r.w, r.h)

theorem Rect.toTuple_injective : Function.Injective Rect.toTuple := by
  rintro ⟨⟩ ⟨⟩ h; simpa [Rect.toTuple] using h

instance : Enc Rect := Enc.of Rect.toTuple Rect.toTuple_injective

@[fun_prop] theorem Rect.poly_toTuple : Poly Rect.toTuple := .enc_of _ Rect.toTuple_injective
@[fun_prop] theorem Rect.poly_x : Poly Rect.x := (by poly : Poly fun r : Rect => r.toTuple.1)
@[fun_prop] theorem Rect.poly_y : Poly Rect.y := (by poly : Poly fun r : Rect => r.toTuple.2.1)
@[fun_prop] theorem Rect.poly_w : Poly Rect.w := (by poly : Poly fun r : Rect => r.toTuple.2.2.1)
@[fun_prop] theorem Rect.poly_h : Poly Rect.h := (by poly : Poly fun r : Rect => r.toTuple.2.2.2)

@[fun_prop]
theorem Rect.poly_mk : Poly fun p : ℕ × ℕ × ℕ × ℕ => Rect.mk p.1 p.2.1 p.2.2.1 p.2.2.2 :=
  .of_enc_of _ Rect.toTuple_injective (by simp only [Rect.toTuple]; poly)

example : Poly fun l : List Rect => (l.filter fun r => r.w = r.h).map fun r =>
    Rect.mk r.x r.y (2 * r.w) r.h := by poly

end Algorithm.PolyExamples
