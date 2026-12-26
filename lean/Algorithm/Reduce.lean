module

public import Algorithm.Compile

/-!
# From the statement about the machine to a statement about a function

Not needed to read the final theorem.  `polynomial_of`: if a function `f` on lists of numbers has a
polynomial code and picks the right corners, then `PolynomialStatement` holds.  The function gets the
numbers of corners and three tables: all answers of `lessX`, of `lessY` and of `turn` (`input`).  The
program adds up the numbers of corners, asks all questions once and makes the tables, runs the compiled
code, and copies the resulting list into the cells `0, 1, …`.
-/

@[expose] public section

namespace Algorithm

/-- What the function gets: the numbers of corners of the polygons, the table of the answers of `lessX`,
that of `lessY`, and the table with four levels of the answers of `turn`. -/
abbrev Input := List ℕ × List (List ℕ) × List (List ℕ) × List (List (List (List ℕ)))

/-- The table of the comparisons of `q 0, …, q (n - 1)`: the entry `j` of row `i` is 1 if
`q i < q j`, otherwise 0. -/
noncomputable def table (n : ℕ) (q : ℕ → ℝ) : List (List ℕ) :=
  (List.range n).map fun i => (List.range n).map fun j => if q i < q j then 1 else 0

noncomputable instance (p q u v : ℝ × ℝ) : Decidable (ToLeft p q u v) :=
  inferInstanceAs (Decidable (_ < _))

/-- The table of the answers of `turn` for the corners `K`: the entry `[a][b][c][d]` is 1 if the direction
from corner `c` to corner `d` lies to the left of the direction from corner `a` to corner `b`,
otherwise 0. -/
noncomputable def turnTable (K : List (ℝ × ℝ)) : List (List (List (List ℕ))) :=
  (List.range K.length).map fun a => (List.range K.length).map fun b =>
    (List.range K.length).map fun c => (List.range K.length).map fun d =>
      if ToLeft (K.getD a (0, 0)) (K.getD b (0, 0)) (K.getD c (0, 0)) (K.getD d (0, 0)) then 1 else 0

/-- The input for polygons with the numbers of corners `z` and the corners `K`: first `z`, then the
table of the abscissas, the table of the heights, and the table of the turns. -/
noncomputable def inputOf (z : List ℕ) (K : List (ℝ × ℝ)) : Input :=
  (z, table K.length fun i => (K.getD i (0, 0)).1, table K.length fun i => (K.getD i (0, 0)).2,
    turnTable K)

/-- The input for the polygons `C 0, …, C h`. -/
noncomputable def input {h : ℕ} (C : Fin (h + 1) → Corners.Polygon) : Input :=
  inputOf ((List.finRange (h + 1)).map fun i => (C i).N) (corners C)

theorem table_getD {n : ℕ} {q : ℕ → ℝ} {i j : ℕ} (hi : i < n) (hj : j < n) :
    ((table n q).getD i []).getD j 0 = if q i < q j then 1 else 0 := by
  simp [table, List.getD_eq_getElem?_getD, hi, hj]

theorem length_table (n : ℕ) (q : ℕ → ℝ) : (table n q).length = n := by simp [table]

theorem length_row {n : ℕ} {q : ℕ → ℝ} {l : List ℕ} (h : l ∈ table n q) : l.length = n := by
  simp only [table, List.mem_map] at h
  obtain ⟨i, _, rfl⟩ := h
  simp

theorem turnTable_getD {K : List (ℝ × ℝ)} {a b c d : ℕ} (ha : a < K.length) (hb : b < K.length)
    (hc : c < K.length) (hd : d < K.length) :
    ((((turnTable K).getD a []).getD b []).getD c []).getD d 0 =
      if ToLeft (K.getD a (0, 0)) (K.getD b (0, 0)) (K.getD c (0, 0)) (K.getD d (0, 0))
        then 1 else 0 := by
  simp [turnTable, List.getD_eq_getElem?_getD, ha, hb, hc, hd]

theorem length_turnTable (K : List (ℝ × ℝ)) : (turnTable K).length = K.length := by simp [turnTable]

/-! ## Making a list from its last element to its first -/

variable {K : List (ℝ × ℝ)} {W B : ℕ}

/-- Register `c` holds a number `n`.  The program `p` puts a value for the number `i` in register
`k + 1` into register `k + 2`; the list of these values for `i = 0, …, n - 1` comes into register
`k`. -/
def mkList (k c : ℕ) (p : Prog) : Prog :=
  .seq (.const k 0) (.seq (.sub (k + 1) c 1)
    (.whileLess 1 (k + 1) (.seq (.sub (k + 1) (k + 1) 2) (.seq p (cell k (k + 2) k)))))

theorem run_mkList {k C T n : ℕ} {p : Prog} {s : State} {σ : Ty} {g : ℕ → σ.Val} (hk : 3 ≤ k)
    (hB : 0 < B) (hF : B ≤ s.r 0)
    (hp : ∀ i < n, ∀ D s₁, After k D s s₁ → s₁.r (k + 1) = i → s₁.r 0 + C ≤ W →
      Makes K W B (k + 2) p s₁ C T σ (g i)) :
    ∀ (j : ℕ), j ≤ n → ∀ (D : ℕ) (s₁ : State) (l : List σ.Val), After k D s s₁ → s₁.r (k + 1) = j →
      Rep B (s₁.r 0) s₁.m (.list σ) (s₁.r k) l → s₁.r 0 + j * (C + 2) ≤ W →
      ∃ s' t, Run K W (.whileLess 1 (k + 1) (.seq (.sub (k + 1) (k + 1) 2)
          (.seq p (cell k (k + 2) k)))) s₁ s' t ∧ After k (j * (C + 2)) s₁ s' ∧
        Rep B (s'.r 0) s'.m (.list σ) (s'.r k) ((List.range j).map g ++ l) ∧
        t ≤ j * (T + 7) + 1 := by
  intro j
  induction j with
  | zero =>
    intro _ D s₁ l hA hj hl hW
    exact ⟨s₁, 1, .while_stop (by have := hA.one; omega), (After.refl hA.one hA.two).mono le_rfl
      (by omega), hl, by omega⟩
  | succ j ih =>
    intro hjn D s₁ l hA hj hl hW
    have e1 : (j + 1) * (C + 2) = j * (C + 2) + (C + 2) := by ring
    have e2 : (j + 1) * (T + 7) = j * (T + 7) + (T + 7) := by ring
    have hone := hA.one
    have htwo := hA.two
    have a2 : After (k + 1) 0 s₁ (s₁.setR (k + 1) (s₁.r (k + 1) - s₁.r 2)) :=
      (After.refl hA.one hA.two).setR (by omega) le_rfl
    obtain ⟨s3, t3, r3, a3, x3, ht3⟩ := hp j (by omega) D
      (s₁.setR (k + 1) (s₁.r (k + 1) - s₁.r 2)) (hA.setR hk (by omega)) (by regs; omega)
      (by regs; omega)
    have b3 := a2.trans a3 (by omega) le_rfl
    have h3 := b3.high
    have hl3 : Rep B (s3.r 0) s3.m (.list σ) (s3.r k) l := by
      rw [b3.regs k (by omega) (by omega)]; exact hl.after b3
    obtain ⟨s4, r4, a4, k4, x4⟩ := run_pair (K := K) (W := W) (k := k) (a := k + 2) (b := k) hk
      (by omega) (by omega) a3.one a3.two (by omega) (hF.trans (hA.low.trans b3.low))
      (σ := σ) (τ := .list σ) (x := (g j, l)) x3 hl3
    have h4 := a4.high
    have b4 := (b3.mono (k' := k) (by omega) le_rfl).trans a4 le_rfl le_rfl
    have hk4 : s4.r (k + 1) = j := by
      rw [k4 (k + 1) (by omega) (by omega), a3.regs (k + 1) (by omega) (by omega)]; regs; omega
    obtain ⟨s', t', r', a', x', ht'⟩ := ih (by omega) _ s4 (g j :: l) (hA.trans b4 le_rfl le_rfl)
      hk4 x4 (by omega)
    refine ⟨s', _, .while_go (by omega) (.seq .sub (.seq r3 r4)) r',
      b4.trans a' le_rfl (by omega), ?_, by omega⟩
    rw [List.range_succ, List.map_append, List.append_assoc]
    exact x'

theorem mkList_makes {k c C T n : ℕ} {p : Prog} {s : State} {σ : Ty} (g : ℕ → σ.Val) (hk : 3 ≤ k)
    (hc : c < k) (hc0 : 0 < c) (h1 : s.r 1 = 0) (h2 : s.r 2 = 1) (hn : s.r c = n)
    (hB : 0 < B) (hF : B ≤ s.r 0) (hW : s.r 0 + n * (C + 2) ≤ W)
    (hp : ∀ i < n, ∀ D s₁, After k D s s₁ → s₁.r (k + 1) = i → s₁.r 0 + C ≤ W →
      Makes K W B (k + 2) p s₁ C T σ (g i)) :
    Makes K W B k (mkList k c p) s (n * (C + 2)) (n * (T + 7) + 3) (.list σ)
      ((List.range n).map g) := by
  have a1 : After k 0 s (s.setR k 0) := (After.refl h1 h2).setR hk le_rfl
  have a2 : After k 0 s ((s.setR k 0).setR (k + 1) ((s.setR k 0).r c - (s.setR k 0).r 1)) :=
    a1.setR hk (by omega)
  obtain ⟨s', t, r', a', x', ht⟩ := run_mkList hk hB hF hp n le_rfl 0 _ [] a2 (by regs; omega)
    (by regs; rfl) (by regs; exact hW)
  refine ⟨s', _, .seq (.const (Nat.zero_le _)) (.seq .sub r'), a2.trans a' le_rfl (by omega), ?_,
    by omega⟩
  rw [List.append_nil] at x'
  exact x'

/-! ## The tables -/

/-- Makes the table of all comparisons; register 3 holds the number of corners. -/
def tableProg (k : ℕ) (less : ℕ → ℕ → ℕ → Prog) : Prog :=
  mkList k 3 (mkList (k + 2) 3 (less (k + 4) (k + 1) (k + 3)))

theorem tableProg_makes {k n : ℕ} {less : ℕ → ℕ → ℕ → Prog} {q : ℕ → ℝ} {s : State}
    (hless : ∀ (s : State) (a b c : ℕ), s.r b < n → s.r c < n →
      Run K W (less a b c) s (s.setR a (if q (s.r b) < q (s.r c) then 1 else 0)) 1)
    (hk : 4 ≤ k) (h1 : s.r 1 = 0) (h2 : s.r 2 = 1) (hn : s.r 3 = n) (hB : 0 < B) (hF : B ≤ s.r 0)
    (hW : s.r 0 + n * (n * (0 + 2) + 2) ≤ W) :
    Makes K W B k (tableProg k less) s (n * (n * (0 + 2) + 2)) (n * (n * (1 + 7) + 3 + 7) + 3)
      (.list (.list .nat)) (table n q) := by
  refine mkList_makes (σ := .list .nat) _ (by omega) (by omega) (by omega) h1 h2 hn hB hF hW ?_
  intro i hi D s₁ hA hi₁ hW₁
  refine mkList_makes (σ := .nat) (fun j => if q i < q j then 1 else 0) (by omega) (by omega)
    (by omega) hA.one hA.two ((hA.regs 3 (by omega) (by omega)).trans hn) hB (hF.trans hA.low) hW₁ ?_
  intro j hj D₂ s₂ hA₂ hj₂ hW₂
  have hi₂ : s₂.r (k + 1) = i := (hA₂.regs (k + 1) (by omega) (by omega)).trans hi₁
  have hj₂' : s₂.r (k + 3) = j := hj₂
  refine Makes.setR (by omega) hA₂.one hA₂.two (hless s₂ _ _ _ (by omega) (by omega)) ?_ le_rfl
  rw [hi₂, hj₂']
  exact rfl

theorem run_lessX (hW : 1 ≤ W) (s : State) (a b c : ℕ) (hb : s.r b < K.length)
    (hc : s.r c < K.length) : Run K W (.lessX a b c) s (s.setR a
      (if (K.getD (s.r b) (0, 0)).1 < (K.getD (s.r c) (0, 0)).1 then 1 else 0)) 1 := by
  have e : ∀ {i : ℕ}, i < K.length → K[i]? = some (K.getD i (0, 0)) := fun {i} hi => by
    simp [List.getD_eq_getElem?_getD, hi]
  split_ifs with hh
  · exact .lessX_yes (e hb) (e hc) hh hW
  · exact .lessX_no (e hb) (e hc) hh

theorem run_lessY (hW : 1 ≤ W) (s : State) (a b c : ℕ) (hb : s.r b < K.length)
    (hc : s.r c < K.length) : Run K W (.lessY a b c) s (s.setR a
      (if (K.getD (s.r b) (0, 0)).2 < (K.getD (s.r c) (0, 0)).2 then 1 else 0)) 1 := by
  have e : ∀ {i : ℕ}, i < K.length → K[i]? = some (K.getD i (0, 0)) := fun {i} hi => by
    simp [List.getD_eq_getElem?_getD, hi]
  split_ifs with hh
  · exact .lessY_yes (e hb) (e hc) hh hW
  · exact .lessY_no (e hb) (e hc) hh

theorem run_turn (hW : 1 ≤ W) (s : State) (a b c d e : ℕ) (hb : s.r b < K.length)
    (hc : s.r c < K.length) (hd : s.r d < K.length) (he : s.r e < K.length) :
    Run K W (.turn a b c d e) s (s.setR a
      (if ToLeft (K.getD (s.r b) (0, 0)) (K.getD (s.r c) (0, 0)) (K.getD (s.r d) (0, 0))
        (K.getD (s.r e) (0, 0)) then 1 else 0)) 1 := by
  have e' : ∀ {i : ℕ}, i < K.length → K[i]? = some (K.getD i (0, 0)) := fun {i} hi => by
    simp [List.getD_eq_getElem?_getD, hi]
  split_ifs with hh
  · exact .turn_yes (e' hb) (e' hc) (e' hd) (e' he) hh hW
  · exact .turn_no (e' hb) (e' hc) (e' hd) (e' he) hh

/-- Makes the table of all answers of `turn`; register 3 holds the number of corners. -/
def turnProg (k : ℕ) : Prog :=
  mkList k 3 (mkList (k + 2) 3 (mkList (k + 4) 3 (mkList (k + 6) 3
    (.turn (k + 8) (k + 1) (k + 3) (k + 5) (k + 7)))))

/-- The number of cells that `turnProg` uses for `n` corners. -/
def turnCells (n : ℕ) : ℕ := n * (n * (n * (n * (0 + 2) + 2) + 2) + 2)

/-- The number of steps of `turnProg` for `n` corners. -/
def turnSteps (n : ℕ) : ℕ := n * (n * (n * (n * (1 + 7) + 3 + 7) + 3 + 7) + 3 + 7) + 3

theorem turnProg_makes {k n : ℕ} {s : State} (hW1 : 1 ≤ W) (hK : K.length = n) (hk : 4 ≤ k)
    (h1 : s.r 1 = 0) (h2 : s.r 2 = 1) (hn : s.r 3 = n) (hB : 0 < B) (hF : B ≤ s.r 0)
    (hW : s.r 0 + turnCells n ≤ W) :
    Makes K W B k (turnProg k) s (turnCells n) (turnSteps n) (.list (.list (.list (.list .nat))))
      (turnTable K) := by
  subst hK
  refine mkList_makes (σ := .list (.list (.list .nat))) _ (by omega) (by omega) (by omega) h1 h2 hn hB
    hF hW ?_
  intro i hi D s₁ hA hi₁ hW₁
  refine mkList_makes (σ := .list (.list .nat)) _ (by omega) (by omega) (by omega) hA.one hA.two
    ((hA.regs 3 (by omega) (by omega)).trans hn) hB (hF.trans hA.low) hW₁ ?_
  intro j hj D₂ s₂ hA₂ hj₂ hW₂
  have hB₂ := hA.trans hA₂ (by omega) le_rfl
  refine mkList_makes (σ := .list .nat) _ (by omega) (by omega) (by omega) hB₂.one hB₂.two
    ((hB₂.regs 3 (by omega) (by omega)).trans hn) hB (hF.trans hB₂.low) hW₂ ?_
  intro u hu D₃ s₃ hA₃ hu₃ hW₃
  have hB₃ := hB₂.trans hA₃ (by omega) le_rfl
  refine mkList_makes (σ := .nat) (fun v => if ToLeft (K.getD i (0, 0)) (K.getD j (0, 0))
    (K.getD u (0, 0)) (K.getD v (0, 0)) then 1 else 0) (by omega) (by omega) (by omega) hB₃.one hB₃.two
    ((hB₃.regs 3 (by omega) (by omega)).trans hn) hB (hF.trans hB₃.low) hW₃ ?_
  intro v hv D₄ s₄ hA₄ hv₄ hW₄
  have hv₄' : s₄.r (k + 7) = v := hv₄
  have hu₄ : s₄.r (k + 5) = u := (hA₄.regs (k + 5) (by omega) (by omega)).trans hu₃
  have hj₄ : s₄.r (k + 3) = j := ((hA₄.regs (k + 3) (by omega) (by omega)).trans
    (hA₃.regs (k + 3) (by omega) (by omega))).trans hj₂
  have hi₄ : s₄.r (k + 1) = i := (((hA₄.regs (k + 1) (by omega) (by omega)).trans
    (hA₃.regs (k + 1) (by omega) (by omega))).trans (hA₂.regs (k + 1) (by omega) (by omega))).trans hi₁
  refine Makes.setR (by omega) hA₄.one hA₄.two
    (run_turn hW1 s₄ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)) ?_ le_rfl
  rw [hi₄, hj₄, hu₄, hv₄']
  exact rfl

/-! ## The first part: the number of corners, and the first free cell -/

theorem run_sum : ∀ (j : ℕ) (s : State), s.r 1 = 0 → s.r 2 = 1 → s.r 5 = j →
    s.r 3 + ((List.range j).map fun i => s.m (i + 1)).sum ≤ W →
    ∃ s' t, Run K W (.whileLess 1 5 (.seq (.load 6 5) (.seq (.add 3 3 6) (.sub 5 5 2)))) s s' t ∧
      s'.r 1 = 0 ∧ s'.r 2 = 1 ∧ s'.r 3 = s.r 3 + ((List.range j).map fun i => s.m (i + 1)).sum ∧
      s'.r 4 = s.r 4 ∧ s'.m = s.m ∧ t ≤ 4 * j + 1 := by
  intro j
  induction j with
  | zero =>
    intro s h1 h2 h5 hW
    exact ⟨s, 1, .while_stop (by omega), h1, h2, by simp, rfl, rfl, by omega⟩
  | succ j ih =>
    intro s h1 h2 h5 hW
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton] at hW ⊢
    have step : ∃ s2, Run K W (.seq (.load 6 5) (.seq (.add 3 3 6) (.sub 5 5 2))) s s2 3 ∧
        s2.r 1 = 0 ∧ s2.r 2 = 1 ∧ s2.r 3 = s.r 3 + s.m (j + 1) ∧ s2.r 4 = s.r 4 ∧ s2.r 5 = j ∧
        s2.m = s.m := by
      refine ⟨_, .seq .load (.seq (.add ?_) .sub), ?_, ?_, ?_, ?_, ?_, ?_⟩
      · regs [h5]; omega
      · regs [h1]
      · regs [h2]
      · regs [h5]
      · regs
      · regs [h5, h2]; omega
      · regs
    obtain ⟨s2, r2, a1, a2, a3, a4, a5, am⟩ := step
    obtain ⟨s', t, r', b1, b2, b3, b4, bm, ht⟩ := ih s2 a1 a2 a5 (by rw [am, a3]; omega)
    refine ⟨s', _, .while_go (by omega) r2 r', b1, b2, ?_, b4.trans a4, bm.trans am, by omega⟩
    rw [b3, a3, am]; omega

/-- Register 3: the number of corners; register 4: the number of polygons; register 0: the first
cell that is used for lists. -/
def prepare : Prog :=
  .seq (.seq (.const 2 1) (.seq (.load 4 1) (.sub 5 4 1)))
    (.seq (.whileLess 1 5 (.seq (.load 6 5) (.seq (.add 3 3 6) (.sub 5 5 2))))
      (.seq (.add 0 4 3) (.add 0 0 2)))

/-- The state at the start, for the numbers of corners `z`. -/
def startOf (z : List ℕ) : State := ⟨fun _ => 0, fun k => (z.length :: z).getD k 0⟩

theorem startOf_succ (z : List ℕ) :
    ((List.range z.length).map fun i => (startOf z).m (i + 1)) = z := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [startOf, List.getD_eq_getElem?_getD, h2]

theorem run_prepare {z : List ℕ} (hW : z.length + z.sum + 1 ≤ W) :
    ∃ s t, Run K W prepare (startOf z) s t ∧ s.r 0 = z.length + z.sum + 1 ∧ s.r 1 = 0 ∧ s.r 2 = 1 ∧
      s.r 3 = z.sum ∧ s.r 4 = z.length ∧ s.m = (startOf z).m ∧ t ≤ 4 * z.length + 6 := by
  have hr : ∀ i, (startOf z).r i = 0 := fun _ => rfl
  have hm : (startOf z).m 0 = z.length := rfl
  have step : ∃ s, Run K W (.seq (.const 2 1) (.seq (.load 4 1) (.sub 5 4 1))) (startOf z) s 3 ∧
      s.r 1 = 0 ∧ s.r 2 = 1 ∧ s.r 3 = 0 ∧ s.r 4 = z.length ∧ s.r 5 = z.length ∧
      s.m = (startOf z).m := by
    refine ⟨_, .seq (.const (by omega)) (.seq .load .sub), ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      regs [hr, hm, Nat.sub_zero]
  obtain ⟨s, r, a1, a2, a3, a4, a5, am⟩ := step
  have hs : ((List.range z.length).map fun i => s.m (i + 1)).sum = z.sum := by
    rw [am, startOf_succ]
  obtain ⟨s', t, r', b1, b2, b3, b4, bm, ht⟩ := run_sum (K := K) (W := W) z.length s a1 a2 a5
    (by rw [hs, a3]; omega)
  rw [hs, a3, Nat.zero_add] at b3
  rw [a4] at b4
  refine ⟨_, _, .seq r (.seq r' (.seq (.add ?_) (.add ?_))), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · omega
  · regs [b4, b3, b2]; exact hW
  · regs [b4, b3, b2]
  · regs [b1]
  · regs [b2]
  · regs [b3]
  · regs [b4]
  · regs [bm, am]
  · omega

/-! ## The second part: the input in the memory -/

/-- The input comes into register 5. -/
def build : Prog :=
  .seq (mkList 5 4 (.seq (.add 7 6 2) (.load 7 7))) (.seq (tableProg 6 .lessX)
    (.seq (tableProg 7 .lessY) (.seq (turnProg 8)
      (.seq (cell 7 7 8) (.seq (cell 6 6 7) (cell 5 5 6))))))

/-- The type of the input, as it is written in the language. -/
abbrev InTy : Ty := .prod (.list .nat) (.prod (.list (.list .nat)) (.prod (.list (.list .nat))
  (.list (.list (.list (.list .nat))))))

/-- The number of cells that `build` uses for `h` polygons with `n` corners. -/
def buildCells (h n : ℕ) : ℕ := h * 2 + 2 * (n * (n * (0 + 2) + 2)) + turnCells n + 6

/-- The number of steps of `build` for `h` polygons with `n` corners. -/
def buildSteps (h n : ℕ) : ℕ :=
  h * 9 + 3 + 2 * (n * (n * (1 + 7) + 3 + 7) + 3) + turnSteps n + 15

theorem build_makes {z : List ℕ} {s : State} (hz : z.sum = K.length)
    (h0 : s.r 0 = z.length + z.sum + 1) (h1 : s.r 1 = 0) (h2 : s.r 2 = 1) (h3 : s.r 3 = z.sum)
    (h4 : s.r 4 = z.length) (hm : s.m = (startOf z).m)
    (hW : s.r 0 + buildCells z.length K.length ≤ W) :
    Makes K W (s.r 0) 5 build s (buildCells z.length K.length) (buildSteps z.length K.length)
      InTy (inputOf z K) := by
  unfold buildCells at hW ⊢
  unfold buildSteps
  have hB : 0 < s.r 0 := by omega
  obtain ⟨s1, t1, r1, a1, x1, ht1⟩ := mkList_makes (K := K) (W := W) (B := s.r 0) (k := 5) (c := 4)
    (C := 0) (T := 2) (p := .seq (.add 7 6 2) (.load 7 7)) (σ := .nat)
    (fun i => (startOf z).m (i + 1)) (by omega) (by omega) (by omega) h1 h2 h4 hB le_rfl (by omega)
    (by
      intro i hi D s₁ hA hi₁ _
      have hi₁' : s₁.r 6 = i := hi₁
      have hlow := hA.low
      refine Makes.after (C₁ := 0) (C₂ := 0) (.add (by rw [hA.two]; omega))
        ((After.refl hA.one hA.two).setR (k := 7) (by omega) le_rfl)
        (Makes.setR (by omega) (by regs [hA.one]) (by regs [hA.two]) .load ?_ le_rfl) le_rfl le_rfl
        le_rfl
      regs [hA.two, hi₁']
      show s₁.m (i + 1) = _
      rw [hA.mem (i + 1) (by omega), hm])
  rw [startOf_succ] at x1
  have h01 := a1.high
  obtain ⟨s2, t2, r2, a2, x2, ht2⟩ := tableProg_makes (K := K) (W := W) (B := s.r 0) (k := 6) (s := s1)
    (less := .lessX) (q := fun i => (K.getD i (0, 0)).1)
    (run_lessX (K := K) (W := W) (by omega)) (by omega) a1.one a1.two
    ((a1.regs 3 (by omega) (by omega)).trans (h3.trans hz)) hB a1.low (by omega)
  have h02 := a2.high
  have b2 := a1.trans a2 (by omega) le_rfl
  obtain ⟨s3, t3, r3, a3, x3, ht3⟩ := tableProg_makes (K := K) (W := W) (B := s.r 0) (k := 7) (s := s2)
    (less := .lessY) (q := fun i => (K.getD i (0, 0)).2)
    (run_lessY (K := K) (W := W) (by omega)) (by omega) b2.one b2.two
    ((b2.regs 3 (by omega) (by omega)).trans (h3.trans hz)) hB b2.low (by omega)
  have h03 := a3.high
  have b3 := b2.trans a3 (by omega) le_rfl
  obtain ⟨s4, t4, r4, a4, x4, ht4⟩ := turnProg_makes (K := K) (W := W) (B := s.r 0) (k := 8) (s := s3)
    (by omega) rfl (by omega) b3.one b3.two
    ((b3.regs 3 (by omega) (by omega)).trans (h3.trans hz)) hB b3.low (by omega)
  have h04 := a4.high
  have b4 := b3.trans a4 (by omega) le_rfl
  have x3' : Rep (s.r 0) (s4.r 0) s4.m (.list (.list .nat)) (s4.r 7) (inputOf z K).2.2.1 := by
    rw [a4.regs 7 (by omega) (by omega)]; exact x3.after a4
  obtain ⟨s5, r5, a5, k5, x5⟩ := run_pair (K := K) (W := W) (B := s.r 0) (k := 7) (a := 7) (b := 8)
    (by omega) (by omega) (by omega) b4.one b4.two (by omega) b4.low
    (σ := .list (.list .nat)) (τ := .list (.list (.list (.list .nat)))) (x := (inputOf z K).2.2) x3' x4
  have h05 := a5.high
  have b5 := b4.trans a5 (by omega) le_rfl
  have x2' : Rep (s.r 0) (s5.r 0) s5.m (.list (.list .nat)) (s5.r 6) (inputOf z K).2.1 := by
    rw [a5.regs 6 (by omega) (by omega), a4.regs 6 (by omega) (by omega),
      a3.regs 6 (by omega) (by omega)]
    exact ((x2.after a3).after a4).after a5
  obtain ⟨s6, r6, a6, k6, x6⟩ := run_pair (K := K) (W := W) (B := s.r 0) (k := 6) (a := 6) (b := 7)
    (by omega) (by omega) (by omega) b5.one b5.two (by omega) b5.low (σ := .list (.list .nat))
    (τ := .prod (.list (.list .nat)) (.list (.list (.list (.list .nat))))) (x := (inputOf z K).2) x2' x5
  have h06 := a6.high
  have b6 := b5.trans a6 (by omega) le_rfl
  have x1' : Rep (s.r 0) (s6.r 0) s6.m (.list .nat) (s6.r 5) (inputOf z K).1 := by
    rw [a6.regs 5 (by omega) (by omega), a5.regs 5 (by omega) (by omega),
      a4.regs 5 (by omega) (by omega), a3.regs 5 (by omega) (by omega),
      a2.regs 5 (by omega) (by omega)]
    exact ((((x1.after a2).after a3).after a4).after a5).after a6
  obtain ⟨s7, r7, a7, k7, x7⟩ := run_pair (K := K) (W := W) (B := s.r 0) (k := 5) (a := 5) (b := 6)
    (by omega) (by omega) (by omega) b6.one b6.two (by omega) b6.low (σ := .list .nat)
    (τ := .prod (.list (.list .nat)) (.prod (.list (.list .nat)) (.list (.list (.list (.list .nat))))))
    (x := inputOf z K) x1' x6
  exact ⟨s7, _, .seq r1 (.seq r2 (.seq r3 (.seq r4 (.seq r5 (.seq r6 r7))))),
    b6.trans a7 le_rfl (by omega), x7, by omega⟩

/-! ## The last part: the output -/

/-- Copies the list in register 5 into the cells `1, 2, …` and its length into the cell `0`. -/
def output : Prog :=
  .seq (.sub 6 1 1) (.seq (.whileLess 1 5 (.seq (split 7 5) (.seq (.add 6 6 2) (.store 6 7))))
    (.store 1 6))

theorem run_output_loop (hB : 0 < B) : ∀ (l : List ℕ) (j : ℕ) (s : State), s.r 1 = 0 → s.r 2 = 1 →
    s.r 6 = j → Rep B (s.r 0) s.m (.list .nat) (s.r 5) l → j + l.length < B → B ≤ s.r 0 →
    s.r 0 ≤ W →
    ∃ s' t, Run K W (.whileLess 1 5 (.seq (split 7 5) (.seq (.add 6 6 2) (.store 6 7)))) s s' t ∧
      s'.r 1 = 0 ∧ s'.r 6 = j + l.length ∧ (∀ i ≤ j, s'.m i = s.m i) ∧
      (∀ i < l.length, s'.m (j + 1 + i) = l.getD i 0) ∧ t ≤ 6 * l.length + 1 := by
  intro l
  induction l with
  | nil =>
    intro j s h1 h2 h6 hl hj hF hW
    have hl' : s.r 5 = 0 := hl
    exact ⟨s, 1, .while_stop (by omega), h1, by simpa using h6, fun _ _ => rfl,
      fun i hi => by simp at hi, by omega⟩
  | cons a l ih =>
    intro j s h1 h2 h6 hl hj hF hW
    have hl0 : B ≤ s.r 5 := hl.1
    rw [List.length_cons] at hj ⊢
    have hl' : Rep B (s.r 0) s.m (.prod .nat (.list .nat)) (s.r 5) (a, l) := hl
    obtain ⟨s1, r1, a1, k1, m1, x1, y1⟩ := run_split (K := K) (W := W) (k := 5) (a := 7) (v := 5)
      (by omega) (by omega) (by omega) (by omega) h1 h2 hW hl'
    have x1' : s1.r 7 = a := x1
    have h61 : s1.r 6 = j := (k1 6 (by omega) (by omega)).trans h6
    have h01 : s1.r 0 = s.r 0 := k1 0 (by omega) (by omega)
    have step : ∃ s2, Run K W (.seq (.add 6 6 2) (.store 6 7)) s1 s2 2 ∧ s2.r 1 = 0 ∧ s2.r 2 = 1 ∧
        s2.r 6 = j + 1 ∧ s2.r 0 = s.r 0 ∧ s2.r 5 = s1.r 5 ∧ s2.m (j + 1) = a ∧
        ∀ i, i ≠ j + 1 → s2.m i = s.m i := by
      have := a1.two
      refine ⟨_, .seq (.add (by omega)) .store, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · regs [a1.one]
      · regs [a1.two]
      · regs [a1.two, h61]
      · regs [h01]
      · regs
      · regs [a1.two, h61, x1']
      · intro i hi; regs [a1.two, h61, m1]
    obtain ⟨s2, r2, c1, c2, c6, c0, c5, cm, cm'⟩ := step
    obtain ⟨s', t, r', d1, d6, dm, dm', ht⟩ := ih (j + 1) s2 c1 c2 c6
      (by
        rw [c5, c0, ← h01]
        exact y1.mono le_rfl fun i hi _ => by rw [cm' i (by omega), m1])
      (by omega) (by omega) (by omega)
    refine ⟨s', _, .while_go (by omega) (.seq r1 r2) r', d1, by omega, fun i hi => ?_,
      fun i hi => ?_, by omega⟩
    · rw [dm i (by omega), cm' i (by omega)]
    · cases i with
      | zero => rw [Nat.add_zero, dm (j + 1) le_rfl, cm]; rfl
      | succ i =>
        have := dm' i (by omega)
        rw [show j + 1 + (i + 1) = j + 1 + 1 + i by omega, this]; rfl

theorem run_output {l : List ℕ} {s : State} (h1 : s.r 1 = 0) (h2 : s.r 2 = 1)
    (hl : Rep B (s.r 0) s.m (.list .nat) (s.r 5) l) (hj : l.length < B) (hF : B ≤ s.r 0)
    (hW : s.r 0 ≤ W) :
    ∃ s' t, Run K W output s s' t ∧ s'.m 0 = l.length ∧
      (∀ i < l.length, s'.m (i + 1) = l.getD i 0) ∧ t ≤ 6 * l.length + 3 := by
  obtain ⟨s', t, r', d1, d6, dm, dm', ht⟩ := run_output_loop (K := K) (W := W) (B := B) (by omega) l 0
    (s.setR 6 (s.r 1 - s.r 1)) (by regs [h1]) (by regs [h2]) (by regs; omega) (by regs; exact hl)
    (by omega) (by regs; exact hF) (by regs; exact hW)
  refine ⟨_, _, .seq .sub (.seq r' .store), ?_, fun i hi => ?_, by omega⟩
  · rw [d1, setM_same, d6, Nat.zero_add]
  · rw [d1, setM_ne _ _ _ _ (by omega), show i + 1 = 0 + 1 + i by omega, dm' i hi]

/-! ## The whole program -/

/-- The program for a code. -/
def whole (c : Code InTy (.list .nat)) : Prog :=
  .seq prepare (.seq build (.seq (compile c 5) output))

theorem run_whole (c : Code InTy (.list .nat)) {z y : List ℕ} (hz : z.sum = K.length)
    (hy : c.eval (inputOf z K) = y) (hlen : y.length ≤ z.length + z.sum)
    (hW : z.length + z.sum + 1 + buildCells z.length K.length + 2 * c.cost (inputOf z K) ≤ W)
    (hp : c.peak (inputOf z K) ≤ W) :
    ∃ s t, Run K W (whole c) (startOf z) s t ∧ s.m 0 = y.length ∧
      (∀ i < y.length, s.m (i + 1) = y.getD i 0) ∧
      t ≤ 4 * z.length + 6 + buildSteps z.length K.length + 9 * c.cost (inputOf z K) +
        (6 * y.length + 3) := by
  obtain ⟨s1, t1, r1, h0, h1, h2, h3, h4, hm, ht1⟩ := run_prepare (K := K) (W := W) (z := z)
    (by omega)
  obtain ⟨s2, t2, r2, a2, x2, ht2⟩ := build_makes (K := K) (W := W) hz h0 h1 h2 h3 h4 hm (by omega)
  have h02 := a2.high
  have hB : 0 < s1.r 0 := by omega
  obtain ⟨s3, t3, r3, a3, x3, ht3⟩ := compile_makes (K := K) (W := W) hB c 5 s2 _ (by omega) a2.one
    a2.two a2.low x2 (by omega) hp
  have h03 := a3.high
  rw [hy] at x3
  obtain ⟨s4, t4, r4, m0, m1, ht4⟩ := run_output (K := K) (W := W) a3.one a3.two x3 (by omega)
    (a2.low.trans a3.low) (by omega)
  exact ⟨s4, _, .seq r1 (.seq r2 (.seq r3 r4)), m0, m1, by omega⟩

/-! ## The size of the input -/

theorem enc_nats (l : List ℕ) : (enc l : List ℕ) = l := List.map_id l

theorem enc_table (l : List (List ℕ)) : (enc l : List (List ℕ)) = l := by
  show l.map (fun a => (enc a : List ℕ)) = l
  simp only [enc_nats, List.map_id']

theorem enc_turns (l : List (List (List (List ℕ)))) : (enc l : List (List (List (List ℕ)))) = l := by
  have h : ∀ l : List (List (List ℕ)), (enc l : List (List (List ℕ))) = l := fun l => by
    show l.map (fun a => (enc a : List (List ℕ))) = l
    simp only [enc_table, List.map_id']
  show l.map (fun a => (enc a : List (List (List ℕ)))) = l
  simp only [h, List.map_id']

theorem enc_input (a : Input) :
    (enc a : List ℕ × List (List ℕ) × List (List ℕ) × List (List (List (List ℕ)))) = a :=
  Prod.ext (enc_nats _) (Prod.ext (enc_table _) (Prod.ext (enc_table _) (enc_turns _)))

theorem size_nats (l : List ℕ) : (Ty.list .nat).size l = l.sum + 2 * l.length + 1 := by
  show (l.map fun a => a + 1 + 1).sum + 1 = _
  congr 1
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.sum_cons, ih, List.sum_cons, List.length_cons]; omega

/-- The size of a list that is made of `n` values of size at most `S`. -/
theorem size_made {σ : Ty} {n S : ℕ} {g : ℕ → σ.Val} (h : ∀ i, σ.size (g i) ≤ S) :
    (Ty.list σ).size ((List.range n).map g) ≤ n * (S + 1) + 1 := by
  show (((List.range n).map g).map fun a => σ.size a + 1).sum + 1 ≤ _
  have h1 := List.sum_le_length_nsmul (((List.range n).map g).map fun a => σ.size a + 1) (S + 1) (by
    intro x hx
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hl
    exact Nat.succ_le_succ (h i))
  simp only [List.length_map, List.length_range, smul_eq_mul] at h1
  omega

theorem size_answer (P : Prop) [Decidable P] : Ty.nat.size (if P then 1 else 0 : ℕ) ≤ 2 := by
  show (if P then 1 else 0 : ℕ) + 1 ≤ 2
  split_ifs <;> omega

theorem size_table (n : ℕ) (q : ℕ → ℝ) :
    (Ty.list (.list .nat)).size (table n q) ≤ n * (n * (2 + 1) + 1 + 1) + 1 :=
  size_made (σ := .list .nat) fun _ => size_made (σ := .nat) fun _ => size_answer _

theorem size_turnTable (K : List (ℝ × ℝ)) :
    (Ty.list (.list (.list (.list .nat)))).size (turnTable K) ≤ K.length * (K.length * (K.length *
      (K.length * (2 + 1) + 1 + 1) + 1 + 1) + 1 + 1) + 1 :=
  size_made (σ := .list (.list (.list .nat))) fun _ => size_made (σ := .list (.list .nat)) fun _ =>
    size_made (σ := .list .nat) fun _ => size_made (σ := .nat) fun _ => size_answer _

/-- `1`, `n`, `n ^ 2` and `n ^ 3` are at most `n ^ 4`. -/
theorem le_pow_four {n : ℕ} (hn : 1 ≤ n) : 1 ≤ n ^ 4 ∧ n ≤ n ^ 4 ∧ n ^ 2 ≤ n ^ 4 ∧ n ^ 3 ≤ n ^ 4 :=
  ⟨Nat.one_le_pow _ _ hn, Nat.le_self_pow (by omega) n, Nat.pow_le_pow_right hn (by omega),
    Nat.pow_le_pow_right hn (by omega)⟩

theorem size_input {z : List ℕ} (hz : z.sum = K.length) (hz' : z.length ≤ K.length)
    (hK : 1 ≤ K.length) : size (inputOf z K) + 2 ≤ 31 * K.length ^ 4 := by
  have e : size (inputOf z K) = InTy.size (inputOf z K) := congrArg InTy.size (enc_input _)
  have e' : InTy.size (inputOf z K) = (Ty.list .nat).size z +
    ((Ty.list (.list .nat)).size (table K.length fun i => (K.getD i (0, 0)).1) +
      ((Ty.list (.list .nat)).size (table K.length fun i => (K.getD i (0, 0)).2) +
        (Ty.list (.list (.list (.list .nat)))).size (turnTable K) + 1) + 1) + 1 := rfl
  have h1 := size_table K.length fun i => (K.getD i (0, 0)).1
  have h2 := size_table K.length fun i => (K.getD i (0, 0)).2
  have h3 := size_turnTable K
  rw [e, e', size_nats, hz]
  obtain ⟨p0, p1, p2, p3⟩ := le_pow_four hK
  generalize K.length = n at *
  have e1 : n * (n * (2 + 1) + 1 + 1) + 1 = 3 * n ^ 2 + 2 * n + 1 := by ring
  have e2 : n * (n * (n * (n * (2 + 1) + 1 + 1) + 1 + 1) + 1 + 1) + 1 =
    3 * n ^ 4 + 2 * n ^ 3 + 2 * n ^ 2 + 2 * n + 1 := by ring
  omega

theorem buildCells_le {h n : ℕ} (hh : h ≤ n) (hn : 1 ≤ n) : buildCells h n ≤ 24 * n ^ 4 := by
  obtain ⟨p0, p1, p2, p3⟩ := le_pow_four hn
  have e1 : n * (n * (0 + 2) + 2) = 2 * n ^ 2 + 2 * n := by ring
  have e2 : n * (n * (n * (n * (0 + 2) + 2) + 2) + 2) = 2 * n ^ 4 + 2 * n ^ 3 + 2 * n ^ 2 + 2 * n := by
    ring
  unfold buildCells turnCells
  omega

theorem buildSteps_le {h n : ℕ} (hh : h ≤ n) (hn : 1 ≤ n) : buildSteps h n ≤ 110 * n ^ 4 := by
  obtain ⟨p0, p1, p2, p3⟩ := le_pow_four hn
  have e1 : n * (n * (1 + 7) + 3 + 7) + 3 = 8 * n ^ 2 + 10 * n + 3 := by ring
  have e2 : n * (n * (n * (n * (1 + 7) + 3 + 7) + 3 + 7) + 3 + 7) + 3 =
    8 * n ^ 4 + 10 * n ^ 3 + 10 * n ^ 2 + 10 * n + 3 := by ring
  unfold buildSteps turnSteps
  omega

/-! ## The reduction -/

theorem length_le_corners {h : ℕ} (C : Fin (h + 1) → Corners.Polygon) :
    h + 1 ≤ ∑ i, (C i).N := by
  have := Finset.sum_le_sum (s := Finset.univ) (f := fun _ : Fin (h + 1) => 1)
    (g := fun i => (C i).N) fun i _ => Nat.pos_of_ne_zero (C i).pos.out
  simpa using this

theorem startOf_eq {h : ℕ} (C : Fin (h + 1) → Corners.Polygon) :
    startOf ((List.finRange (h + 1)).map fun i => (C i).N) = start C := by
  simp [startOf, start]

/-- **The reduction.**  It is enough to have a function `f` with a polynomial code that picks, from the
numbers of corners and the three tables, a list of at most `(n + h) / 3` numbers of corners such that
every point of `P` is seen from one of these corners. -/
theorem polynomial_of (f : Input → List ℕ) (hf : Poly f)
    (H : ∀ (h : ℕ) (C : Fin (h + 1) → Corners.Polygon) (P : Set Corners.Pt), Corners.IsRegion C P →
      (f (input C)).length ≤ ((∑ i, (C i).N) + h) / 3 ∧
      (∀ i ∈ f (input C), i < ∑ i, (C i).N) ∧
      ∀ x ∈ P, ∃ i ∈ f (input C), ∃ g, (corners C)[i]? = some g ∧ segment ℝ g x ⊆ P) :
    PolynomialStatement := by
  obtain ⟨c, k, hc⟩ := hf
  refine ⟨whole c, 130 + 9 * 31 ^ k, 4 * k + 4, fun h C P hP => ?_⟩
  obtain ⟨H1, H2, H3⟩ := H h C P hP
  obtain ⟨c1, c2, c3, -⟩ := hc (input C)
  have hK : (corners C).length = ∑ i, (C i).N := length_corners C
  have hh := length_le_corners C
  have hz : ((List.finRange (h + 1)).map fun i => (C i).N).sum = (corners C).length := by
    rw [hK, Fin.sum_univ_def]
  have hzl : ((List.finRange (h + 1)).map fun i => (C i).N).length = h + 1 := by simp
  have hs := size_input hz (by omega) (by omega)
  rw [show (enc (input C) : InTy.Val) = input C from enc_input _] at c1 c2 c3
  rw [show (enc (f (input C)) : (Ty.list .nat).Val) = f (input C) from enc_nats _] at c1
  rw [← startOf_eq]
  generalize f (input C) = y at *
  have hpow : (size (input C) + 2) ^ k ≤ 31 ^ k * (∑ i, (C i).N) ^ (4 * k) := by
    rw [pow_mul, ← mul_pow, ← hK]
    exact Nat.pow_le_pow_left hs k
  rw [← hK] at *
  change c.eval (inputOf _ (corners C)) = y at c1
  change c.cost (inputOf _ (corners C)) ≤ _ at c2
  change c.peak (inputOf _ (corners C)) ≤ _ at c3
  generalize ((List.finRange (h + 1)).map fun i => (C i).N) = z at *
  generalize hn : (corners C).length = n at *
  -- the numbers of steps and of cells are at most `130 n⁴ + 9 (31 n⁴)^k`
  have hcost := c2.trans hpow
  have hpeak := c3.trans hpow
  have hn2 : 1 ≤ n := by omega
  have hbound : 130 * n ^ 4 + 9 * (31 ^ k * n ^ (4 * k)) ≤ (130 + 9 * 31 ^ k) * n ^ (4 * k + 4) := by
    have h1 : n ^ 4 ≤ n ^ (4 * k + 4) := Nat.pow_le_pow_right hn2 (by omega)
    have h2 : n ^ (4 * k) ≤ n ^ (4 * k + 4) := Nat.pow_le_pow_right hn2 (by omega)
    calc _ ≤ 130 * n ^ (4 * k + 4) + 9 * (31 ^ k * n ^ (4 * k + 4)) := by gcongr
      _ = _ := by ring
  have hylen : y.length ≤ n := H1.trans (by omega)
  obtain ⟨p0, p1, p2, p3⟩ := le_pow_four hn2
  have hcells := buildCells_le (h := z.length) (n := n) (by omega) hn2
  have hsteps := buildSteps_le (h := z.length) (n := n) (by omega) hn2
  obtain ⟨s, t, hr, m0, m1, ht⟩ := run_whole (K := corners C)
    (W := (130 + 9 * 31 ^ k) * n ^ (4 * k + 4)) c (hz.trans hn.symm) c1 (by omega)
    (by rw [hn]; omega) (by omega)
  refine ⟨s, t, hr, ?_, ?_, ?_, ?_⟩
  · rw [hn] at ht; omega
  · rw [m0, ← length_corners C, hn]; exact H1
  · intro i hi
    rw [m0] at hi
    rw [m1 i hi, ← length_corners C, hn]
    refine H2 _ ?_
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    exact List.getElem_mem hi
  · intro x hx
    obtain ⟨i, hi, g, hg, hsee⟩ := H3 x hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hi
    refine ⟨j, by rw [m0]; exact hj, g, ?_, hsee⟩
    rw [m1 j hj, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    exact hg

end Algorithm
