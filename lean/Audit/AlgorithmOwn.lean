module

public import Audit.OwnTheoremB
public import Algorithm.Final

/-! # The second theorem with other definitions

*There are a program `p` and numbers `c`, `d` such that for every polygon with `h` holes and `n` corners
altogether, `p` stops after at most `c n ^ d` steps and has then written down at most `⌊(n + h) / 3⌋` corners
that see all of it.*

Two things are defined here in another way than in `Algorithm/Machine.lean`:

* **What a program does.** `exec` is a function that carries out a program and counts the steps, while
  `Algorithm.Run` is a relation given by rules. `exec_iff` proves that both say the same.
* **The input.** The region is a polygon with holes in the sense of `OwnB.Room` (`Audit/OwnTheoremB.lean`): an
  outer polygon without the insides of the holes. The outer polygon comes first in the list of the corners, then
  the holes. `Algorithm.PolynomialStatement` promises more: it does not ask that the outer polygon comes first,
  and the region may have several pieces.

The programs themselves (`Algorithm.Prog`) and the states (`Algorithm.State`: registers and memory cells with
natural numbers) are those of `Algorithm/Machine.lean`. `statement_of_main` derives this version from
`Algorithm.PolynomialStatement`; only `statement_true` uses the final theorem `Algorithm.polynomial`. -/

@[expose] public section

namespace OwnM
open Own OwnB Algorithm

/-! ## The machine as a function -/

/-- `v` is written into the register `a`. -/
def reg (s : State) (a v : ℕ) : State := ⟨fun i => if i = a then v else s.r i, s.m⟩

/-- `v` is written into the memory cell `k`. -/
def cell (s : State) (k v : ℕ) : State := ⟨s.r, fun i => if i = k then v else s.m i⟩

open Classical in
/-- the answer to a yes/no question is written into the register `a`, 1 for yes and 0 for no; the number 1 has to
be allowed -/
noncomputable def answer (W : ℕ) (s : State) (a : ℕ) (q : Prop) : Option (State × ℕ) :=
  if q then (if 1 ≤ W then some (reg s a 1, 1) else none) else some (reg s a 0, 1)

/-- `exec K W f p s` carries out the program `p`, started in the state `s`. The result is the state at the end and
the number of steps, or `none` if something forbidden happens: a number above `W`, or a question about a corner
that does not exist. `K` is the list of the corners. The number `f` only bounds the depth of the calculation; with
too small an `f` the result is `none`, too. -/
noncomputable def exec (K : List (ℝ × ℝ)) (W : ℕ) : ℕ → Prog → State → Option (State × ℕ)
  | 0, _, _ => none
  | _ + 1, .const a k, s => if k ≤ W then some (reg s a k, 1) else none
  | _ + 1, .add a b c, s => if s.r b + s.r c ≤ W then some (reg s a (s.r b + s.r c), 1) else none
  | _ + 1, .sub a b c, s => some (reg s a (s.r b - s.r c), 1)
  | _ + 1, .load a b, s => some (reg s a (s.m (s.r b)), 1)
  | _ + 1, .store a b, s => some (cell s (s.r a) (s.r b), 1)
  | _ + 1, .lessX a b c, s =>
    K[s.r b]?.bind fun p => K[s.r c]?.bind fun q => answer W s a (p.1 < q.1)
  | _ + 1, .lessY a b c, s =>
    K[s.r b]?.bind fun p => K[s.r c]?.bind fun q => answer W s a (p.2 < q.2)
  | _ + 1, .turn a b c d e, s =>
    K[s.r b]?.bind fun p => K[s.r c]?.bind fun q => K[s.r d]?.bind fun u => K[s.r e]?.bind fun v =>
      answer W s a ((q.2 - p.2) * (v.1 - u.1) < (q.1 - p.1) * (v.2 - u.2))
  | f + 1, .seq p q, s =>
    (exec K W f p s).bind fun x => (exec K W f q x.1).bind fun y => some (y.1, x.2 + y.2)
  | f + 1, .ifLess a b p q, s =>
    (exec K W f (if s.r a < s.r b then p else q) s).bind fun x => some (x.1, x.2 + 1)
  | f + 1, .whileLess a b p, s =>
    if s.r a < s.r b then
      (exec K W f p s).bind fun x => (exec K W f (.whileLess a b p) x.1).bind fun y => some (y.1, x.2 + y.2 + 1)
    else some (s, 1)

theorem reg_eq (s : State) (a v : ℕ) : reg s a v = s.setR a v := by
  ext i <;> simp [reg, State.setR, Function.update_apply]

theorem cell_eq (s : State) (k v : ℕ) : cell s k v = s.setM k v := by
  ext i <;> simp [cell, State.setM, Function.update_apply]

theorem toLeft_iff' {p q u v : ℝ × ℝ} :
    ToLeft p q u v ↔ (q.2 - p.2) * (v.1 - u.1) < (q.1 - p.1) * (v.2 - u.2) := sub_pos

variable {K : List (ℝ × ℝ)} {W : ℕ}

theorem answer_iff {s s' : State} {a t : ℕ} {q : Prop} : answer W s a q = some (s', t) ↔
    (q ∧ 1 ≤ W ∧ s' = s.setR a 1 ∨ ¬ q ∧ s' = s.setR a 0) ∧ t = 1 := by
  unfold answer
  split_ifs with h1 h2 <;> simp [h1, reg_eq, eq_comm] <;> omega

/-- more depth does no harm -/
theorem exec_mono {f : ℕ} : ∀ {p : Prog} {s : State} {x : State × ℕ}, exec K W f p s = some x →
    exec K W (f + 1) p s = some x := by
  induction f with
  | zero => intro p s x h; simp [exec] at h
  | succ f ih =>
    intro p s x h
    cases p with
    | seq p q =>
      rw [exec] at h ⊢
      obtain ⟨y, h1, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨z, h2, h⟩ := Option.bind_eq_some_iff.1 h
      exact Option.bind_eq_some_iff.2 ⟨y, ih h1, Option.bind_eq_some_iff.2 ⟨z, ih h2, h⟩⟩
    | ifLess a b p q =>
      rw [exec] at h ⊢
      obtain ⟨y, h1, h⟩ := Option.bind_eq_some_iff.1 h
      exact Option.bind_eq_some_iff.2 ⟨y, ih h1, h⟩
    | whileLess a b p =>
      rw [exec] at h ⊢
      split_ifs at h ⊢ with hc
      · obtain ⟨y, h1, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨z, h2, h⟩ := Option.bind_eq_some_iff.1 h
        exact Option.bind_eq_some_iff.2 ⟨y, ih h1, Option.bind_eq_some_iff.2 ⟨z, ih h2, h⟩⟩
      · exact h
    | _ => exact h

theorem exec_le {f f' : ℕ} (hf : f ≤ f') {p : Prog} {s : State} {x : State × ℕ}
    (h : exec K W f p s = some x) : exec K W f' p s = some x := by
  induction hf with
  | refl => exact h
  | step _ ih => exact exec_mono ih

theorem run_of_exec {f : ℕ} : ∀ {p : Prog} {s s' : State} {t : ℕ}, exec K W f p s = some (s', t) →
    Run K W p s s' t := by
  induction f with
  | zero => intro p s s' t h; simp [exec] at h
  | succ f ih =>
    intro p s s' t h
    cases p with
    | const a k =>
      simp only [exec, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨h1, rfl, rfl⟩ := h; rw [reg_eq]; exact .const h1
    | add a b c =>
      simp only [exec, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨h1, rfl, rfl⟩ := h; rw [reg_eq]; exact .add h1
    | sub a b c =>
      simp only [exec, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; rw [reg_eq]; exact .sub
    | load a b =>
      simp only [exec, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; rw [reg_eq]; exact .load
    | store a b =>
      simp only [exec, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; rw [cell_eq]; exact .store
    | lessX a b c =>
      rw [exec] at h
      obtain ⟨p, h1, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨q, h2, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨⟨h3, h4, rfl⟩ | ⟨h3, rfl⟩, rfl⟩ := answer_iff.1 h
      · exact .lessX_yes h1 h2 h3 h4
      · exact .lessX_no h1 h2 h3
    | lessY a b c =>
      rw [exec] at h
      obtain ⟨p, h1, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨q, h2, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨⟨h3, h4, rfl⟩ | ⟨h3, rfl⟩, rfl⟩ := answer_iff.1 h
      · exact .lessY_yes h1 h2 h3 h4
      · exact .lessY_no h1 h2 h3
    | turn a b c d e =>
      rw [exec] at h
      obtain ⟨p, h1, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨q, h2, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨u, h3, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨v, h4, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨⟨h5, h6, rfl⟩ | ⟨h5, rfl⟩, rfl⟩ := answer_iff.1 h
      · exact .turn_yes h1 h2 h3 h4 (toLeft_iff'.2 h5) h6
      · exact .turn_no h1 h2 h3 h4 fun h => h5 (toLeft_iff'.1 h)
    | seq p q =>
      rw [exec] at h
      obtain ⟨⟨s1, t1⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨⟨s2, t2⟩, h2, h⟩ := Option.bind_eq_some_iff.1 h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .seq (ih h1) (ih h2)
    | ifLess a b p q =>
      rw [exec] at h
      obtain ⟨⟨s1, t1⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      split_ifs at h1 with hc
      · exact .if_yes hc (ih h1)
      · exact .if_no hc (ih h1)
    | whileLess a b p =>
      rw [exec] at h
      split_ifs at h with hc
      · obtain ⟨⟨s1, t1⟩, h1, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨⟨s2, t2⟩, h2, h⟩ := Option.bind_eq_some_iff.1 h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact .while_go hc (ih h1) (ih h2)
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact .while_stop hc

theorem exec_of_run {p : Prog} {s s' : State} {t : ℕ} (h : Run K W p s s' t) :
    ∃ f, exec K W f p s = some (s', t) := by
  induction h with
  | const h => exact ⟨1, by simp [exec, h, reg_eq]⟩
  | add h => exact ⟨1, by simp [exec, h, reg_eq]⟩
  | sub => exact ⟨1, by simp [exec, reg_eq]⟩
  | load => exact ⟨1, by simp [exec, reg_eq]⟩
  | store => exact ⟨1, by simp [exec, cell_eq]⟩
  | lessX_yes h1 h2 h3 h4 =>
    exact ⟨1, by rw [exec, h1, h2]; exact answer_iff.2 ⟨.inl ⟨h3, h4, rfl⟩, rfl⟩⟩
  | lessX_no h1 h2 h3 => exact ⟨1, by rw [exec, h1, h2]; exact answer_iff.2 ⟨.inr ⟨h3, rfl⟩, rfl⟩⟩
  | lessY_yes h1 h2 h3 h4 =>
    exact ⟨1, by rw [exec, h1, h2]; exact answer_iff.2 ⟨.inl ⟨h3, h4, rfl⟩, rfl⟩⟩
  | lessY_no h1 h2 h3 => exact ⟨1, by rw [exec, h1, h2]; exact answer_iff.2 ⟨.inr ⟨h3, rfl⟩, rfl⟩⟩
  | turn_yes h1 h2 h3 h4 h5 h6 =>
    exact ⟨1, by rw [exec, h1, h2, h3, h4]; exact answer_iff.2 ⟨.inl ⟨toLeft_iff'.1 h5, h6, rfl⟩, rfl⟩⟩
  | turn_no h1 h2 h3 h4 h5 =>
    exact ⟨1, by
      rw [exec, h1, h2, h3, h4]; exact answer_iff.2 ⟨.inr ⟨fun h => h5 (toLeft_iff'.2 h), rfl⟩, rfl⟩⟩
  | seq _ _ ih ih' =>
    obtain ⟨f, hf⟩ := ih; obtain ⟨f', hf'⟩ := ih'
    refine ⟨max f f' + 1, ?_⟩
    rw [exec, exec_le (le_max_left f f') hf, Option.bind_some, exec_le (le_max_right f f') hf', Option.bind_some]
  | if_yes hc _ ih => obtain ⟨f, hf⟩ := ih; exact ⟨f + 1, by rw [exec, ite_eq_left hc, hf, Option.bind_some]⟩
  | if_no hc _ ih => obtain ⟨f, hf⟩ := ih; exact ⟨f + 1, by rw [exec, ite_eq_right hc, hf, Option.bind_some]⟩
  | while_stop hc => exact ⟨1, by rw [exec, ite_eq_right hc]⟩
  | while_go hc _ _ ih ih' =>
    obtain ⟨f, hf⟩ := ih; obtain ⟨f', hf'⟩ := ih'
    refine ⟨max f f' + 1, ?_⟩
    rw [exec, ite_eq_left hc, exec_le (le_max_left f f') hf, Option.bind_some, exec_le (le_max_right f f') hf',
      Option.bind_some]

/-- **`exec` and `Algorithm.Run` say the same.** -/
theorem exec_iff {p : Prog} {s s' : State} {t : ℕ} :
    (∃ f, exec K W f p s = some (s', t)) ↔ Run K W p s s' t :=
  ⟨fun ⟨_, h⟩ => run_of_exec h, exec_of_run⟩

/-! ## The input and the statement -/

/-- all corners in one list: those of the outer polygon, then those of the holes, one hole after the other -/
def list {n₀ h : ℕ} {n : Fin h → ℕ} (A : Room n₀ h n) : List (ℝ × ℝ) :=
  List.ofFn A.outer.v ++ (List.finRange h).flatMap fun k => List.ofFn (A.hole k).v

/-- what the memory holds at the start: the number `h + 1` of polygons, the number `n₀` of corners of the outer
polygon, and the numbers of corners of the holes; all other cells and all registers are 0 -/
def input (n₀ : ℕ) {h : ℕ} (n : Fin h → ℕ) : State where
  r := fun _ => 0
  m
    | 0 => h + 1
    | 1 => n₀
    | i + 2 => if hi : i < h then n ⟨i, hi⟩ else 0

/-- The program stops within the bound for the steps, with numbers within the same bound. Then the cell 0 holds
the number of guards, and the next cells hold the numbers of the corners at which they stand. -/
def Statement : Prop :=
  ∃ (p : Prog) (c d : ℕ), ∀ (n₀ h : ℕ) (n : Fin h → ℕ) (A : Room n₀ h n),
    ∃ (f : ℕ) (s : State) (t : ℕ),
      exec (list A) (c * (n₀ + ∑ k, n k) ^ d) f p (input n₀ n) = some (s, t) ∧
      t ≤ c * (n₀ + ∑ k, n k) ^ d ∧
      s.m 0 ≤ (n₀ + ∑ k, n k + h) / 3 ∧
      ∀ x ∈ A.floor, ∃ k < s.m 0, ∃ g, (list A)[s.m (k + 1)]? = some g ∧ between g x ⊆ A.floor

/-! ## It follows from `Algorithm.PolynomialStatement` -/
open Set

/-- every `Poly` is a `Corners.Polygon` with the same corners in the same order and with the same curve -/
theorem toPkg' {n : ℕ} (p : Poly n) : ∃ C : Corners.Polygon, C.N = n ∧
    ((List.range C.N).map fun j : ℕ => C.corner j) = List.ofFn p.v ∧ C.carrier = {x | p.On x} := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := p.three; omega⟩
  have h1 : ∀ i : Fin (m + 1), p.v i ≠ p.v (i + 1) := by
    intro i h
    have h2 := congrArg Fin.val (p.different _ _ h)
    have h3 := p.three
    rw [Fin.val_add_one] at h2
    split_ifs at h2 with h4
    · rw [h4] at h2; simp at h2; omega
    · omega
  have h2 : ∀ i : Fin (m + 1), segment ℝ (p.v i) (p.v (i + 1)) ∩ segment ℝ (p.v (i + 1)) (p.v (i + 1 + 1)) =
      {p.v (i + 1)} := by
    intro i
    ext x
    refine ⟨fun h => ?_, ?_⟩
    · have := p.consecutive i x
      simp only [nxt_eq, between_eq] at this
      exact this h.1 h.2
    · rintro rfl; exact ⟨right_mem_segment _ _ _, left_mem_segment _ _ _⟩
  have h3 : ∀ i j : Fin (m + 1), i ≠ j → i + 1 ≠ j → j + 1 ≠ i →
      Disjoint (segment ℝ (p.v i) (p.v (i + 1))) (segment ℝ (p.v j) (p.v (j + 1))) := by
    intro i j a b c
    rw [Set.disjoint_left]
    have := p.others i j a (by rwa [nxt_eq]) (by rwa [nxt_eq])
    simp only [nxt_eq, between_eq] at this
    exact fun x => this x
  refine ⟨{ N := m + 1, corner := p.v, ne_next := h1, consecutive := h2, simple := h3 }, rfl, ?_, ?_⟩
  · refine List.ext_getElem (by simp) fun i hi _ => ?_
    have hi : i < m + 1 := by simpa using hi
    rw [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    exact congrArg p.v (Fin.ext (Nat.mod_eq_of_lt hi))
  · ext x
    have : x ∈ {x | p.On x} ↔ ∃ i : Fin (m + 1), x ∈ segment ℝ (p.v i) (p.v (i + 1)) := by
      simp only [Poly.On, mem_ofPred_eq, nxt_eq, between_eq]
    exact mem_iUnion.trans this.symm

/-- **This version follows from `Algorithm.PolynomialStatement`.** -/
theorem statement_of_main (M : PolynomialStatement) : Statement := by
  obtain ⟨p, c, d, M⟩ := M
  refine ⟨p, c, d, fun n₀ h n A => ?_⟩
  obtain ⟨C₀, a1, a2, a3⟩ := toPkg' A.outer
  choose C b1 b2 b3 using fun k => toPkg' (A.hole k)
  obtain ⟨s, t, h1, h2, h3, _, h4⟩ := M h (Fin.cons C₀ C) A.floor
    (A.isRegion _ (by simpa using a3) (fun k => by simpa using b3 k))
  have e1 : ∑ i, ((Fin.cons C₀ C : Fin (h + 1) → Corners.Polygon) i).N = n₀ + ∑ k, n k := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, a1, b1]
  have e2 : corners (Fin.cons C₀ C : Fin (h + 1) → Corners.Polygon) = list A := by
    rw [corners, list, List.finRange_succ, List.flatMap_cons, List.flatMap_map]
    exact congrArg₂ (· ++ ·) a2 (congrArg (fun f => List.flatMap f (List.finRange h)) (funext b2))
  have e3 : start (Fin.cons C₀ C : Fin (h + 1) → Corners.Polygon) = input n₀ n := by
    ext k
    · rfl
    · rcases k with _ | _ | k
      · rfl
      · simp [start, input, List.finRange_succ, a1]
      · simp only [start, input, List.finRange_succ, List.map_cons, List.map_map, List.getD_cons_succ]
        split_ifs with hk
        · rw [List.getD_eq_getElem _ _ (by simpa using hk)]
          rw [List.getElem_map, List.getElem_finRange]
          exact b1 ⟨k, hk⟩
        · rw [List.getD_eq_default _ _ (by simpa using hk)]
  rw [e1, e2, e3] at h1
  rw [e1] at h2 h3
  obtain ⟨f, hf⟩ := exec_of_run h1
  refine ⟨f, s, t, hf, h2, h3, fun x hx => ?_⟩
  obtain ⟨k, hk, g, hg, hs⟩ := h4 x hx
  exact ⟨k, hk, g, by rw [← e2]; exact hg, by rw [between_eq]; exact hs⟩

/-- **The second theorem in this version**, from the final theorem -/
theorem statement_true : Statement := statement_of_main polynomial

end OwnM
