module

public import Algorithm.MachineLemmas

/-!
# From the small language to programs of the machine

Not needed to read the final theorem.  `compile c k` takes its argument in register `k` and leaves its
result there; it uses the registers after `k` for its own work.  It takes at most `9 * c.cost x` steps
and `2 * c.cost x` new cells (`compile_makes`).
-/

@[expose] public section

namespace Algorithm

/-- The program for a code. -/
def compile : {σ τ : Ty} → Code σ τ → ℕ → Prog
  | _, _, .id, k => .sub k k 1
  | _, _, .comp g f, k => .seq (compile f k) (compile g k)
  | _, _, .num n, k => .const k n
  | _, _, .fst, k => .load k k
  | _, _, .snd, k => .seq (.add k k 2) (.load k k)
  | _, _, .pair f g, k => .seq (.sub (k + 1) k 1) (.seq (compile f (k + 1))
      (.seq (.sub (k + 2) k 1) (.seq (compile g (k + 2)) (cell k (k + 1) (k + 2)))))
  | _, _, .add, k => .seq (split (k + 1) k) (.add k (k + 1) k)
  | _, _, .sub, k => .seq (split (k + 1) k) (.sub k (k + 1) k)
  | _, _, .ifLess c f g, k => .seq (.sub (k + 1) k 1) (.seq (compile c (k + 1))
      (.seq (split (k + 2) (k + 1)) (.ifLess (k + 2) (k + 1) (compile f k) (compile g k))))
  | _, _, .nil, k => .const k 0
  | _, _, .cons, k => .sub k k 1
  | _, _, .case f g, k => .seq (.load (k + 1) k)
      (.ifLess 1 (k + 1) (compile g k) (.seq (.seq (.add k k 2) (.load k k)) (compile f k)))
  | _, _, .iter f, k => .seq (.sub (k + 1) k 1) (.seq (split k (k + 1))
      (.seq (.whileLess 1 k (.seq (.sub k k 2) (compile f (k + 1)))) (.sub k (k + 1) 1)))
  | _, _, .fold f, k => .seq (.sub (k + 1) k 1) (.seq (split k (k + 1))
      (.seq (.whileLess 1 k (.seq (split (k + 2) k) (.seq (cell (k + 1) (k + 1) (k + 2))
        (compile f (k + 1))))) (.sub k (k + 1) 1)))

/-! ## The costs of the loops, step by step -/

section loops
variable {σ τ : Ty}

def iterCost (f : Code τ τ) : ℕ → τ.Val → ℕ
  | 0, _ => 0
  | n + 1, y => f.cost y + 1 + iterCost f n (f.eval y)

def iterPeak (f : Code τ τ) : ℕ → τ.Val → ℕ
  | 0, _ => 0
  | n + 1, y => max (f.peak y) (iterPeak f n (f.eval y))

def foldCost (f : Code (.prod τ σ) τ) : List σ.Val → τ.Val → ℕ
  | [], _ => 0
  | a :: l, y => f.cost (y, a) + 1 + foldCost f l (f.eval (y, a))

def foldPeak (f : Code (.prod τ σ) τ) : List σ.Val → τ.Val → ℕ
  | [], _ => 0
  | a :: l, y => max (f.peak (y, a)) (foldPeak f l (f.eval (y, a)))

theorem cost_iter (f : Code τ τ) (n : ℕ) (y : τ.Val) :
    (Code.iter f).cost (n, y) = iterCost f n y + 1 := by
  show ((List.range n).map fun i => f.cost (f.eval^[i] y) + 1).sum + 1 = _
  congr 1
  induction n generalizing y with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map, iterCost, ← ih]
    rfl

theorem peak_iter (f : Code τ τ) (n : ℕ) (y : τ.Val) :
    (Code.iter f).peak (n, y) = iterPeak f n y := by
  show ((List.range n).map fun i => f.peak (f.eval^[i] y)).foldr max 0 = _
  induction n generalizing y with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.foldr_cons, List.map_map, iterPeak, ← ih]
    rfl

theorem cost_fold (f : Code (.prod τ σ) τ) (l : List σ.Val) (y : τ.Val) :
    (Code.fold f).cost (l, y) = foldCost f l y + 1 := by
  have key : ∀ (l : List σ.Val) (y : τ.Val) (c : ℕ), (l.foldl (fun (s : _ × ℕ) a =>
      (f.eval (s.1, a), s.2 + f.cost (s.1, a) + 1)) (y, c)).2 = c + foldCost f l y := by
    intro l
    induction l with
    | nil => intro y c; rfl
    | cons a l ih => intro y c; rw [List.foldl_cons, ih, foldCost]; dsimp only; omega
  show (l.foldl _ (y, 0)).2 + 1 = _
  rw [key, Nat.zero_add]

theorem peak_fold (f : Code (.prod τ σ) τ) (l : List σ.Val) (y : τ.Val) :
    (Code.fold f).peak (l, y) = foldPeak f l y := by
  have key : ∀ (l : List σ.Val) (y : τ.Val) (c : ℕ), (l.foldl (fun (s : _ × ℕ) a =>
      (f.eval (s.1, a), max s.2 (f.peak (s.1, a)))) (y, c)).2 = max c (foldPeak f l y) := by
    intro l
    induction l with
    | nil => intro y c; exact (Nat.max_zero c).symm
    | cons a l ih => intro y c; rw [List.foldl_cons, ih, foldPeak]; exact Nat.max_assoc _ _ _
  show (l.foldl _ (y, 0)).2 = _
  rw [key, Nat.zero_max]

/-! ## The loops of the machine -/

/-- The program for `c` does what it should. -/
def Correct (K : List (ℝ × ℝ)) (W B : ℕ) (c : Code σ τ) : Prop :=
  ∀ (k : ℕ) (s : State) (x : σ.Val), 3 ≤ k → s.r 1 = 0 → s.r 2 = 1 → B ≤ s.r 0 →
    Rep B (s.r 0) s.m σ (s.r k) x → s.r 0 + 2 * c.cost x ≤ W → c.peak x ≤ W →
    Makes K W B k (compile c k) s (2 * c.cost x) (9 * c.cost x) τ (c.eval x)

variable {K : List (ℝ × ℝ)} {W B : ℕ}

theorem run_iter {f : Code τ τ} (hf : Correct K W B f) {k : ℕ} (hk : 3 ≤ k) :
    ∀ (n : ℕ) (y : τ.Val) (s : State), s.r 1 = 0 → s.r 2 = 1 → B ≤ s.r 0 → s.r k = n →
      Rep B (s.r 0) s.m τ (s.r (k + 1)) y → s.r 0 + 2 * iterCost f n y ≤ W → iterPeak f n y ≤ W →
      ∃ s' t, Run K W (.whileLess 1 k (.seq (.sub k k 2) (compile f (k + 1)))) s s' t ∧
        After k (2 * iterCost f n y) s s' ∧ Rep B (s'.r 0) s'.m τ (s'.r (k + 1)) (f.eval^[n] y) ∧
        t ≤ 9 * iterCost f n y + 1 := by
  intro n
  induction n with
  | zero =>
    intro y s h1 h2 hF hn hy hW hp
    exact ⟨s, 1, .while_stop (by omega), (After.refl h1 h2).mono le_rfl (by omega), hy, by omega⟩
  | succ n ih =>
    intro y s h1 h2 hF hn hy hW hp
    simp only [iterCost, iterPeak] at hW hp ⊢
    have a1 : After k 0 s (s.setR k (s.r k - s.r 2)) := (After.refl h1 h2).setR hk le_rfl
    obtain ⟨s2, t2, r2, a2, y2, ht2⟩ := hf (k + 1) (s.setR k (s.r k - s.r 2)) y (by omega) a1.one
      a1.two (hF.trans a1.low) (by regs; exact hy) (by regs; omega) (by omega)
    have a3 := a1.trans a2 (by omega) le_rfl
    have hk2 : s2.r k = n := by
      rw [a2.regs k (by omega) (by omega)]; regs; omega
    have hh := a3.high
    obtain ⟨s', t', r', a', y', ht'⟩ := ih (f.eval y) s2 a3.one a3.two (hF.trans a3.low) hk2 y2
      (by omega) (by omega)
    refine ⟨s', _, .while_go (by omega) (.seq .sub r2) r', a3.trans a' le_rfl (by omega), y', ?_⟩
    omega

theorem run_fold {f : Code (.prod τ σ) τ} (hf : Correct K W B f) {k : ℕ} (hk : 3 ≤ k) (hB : 0 < B) :
    ∀ (l : List σ.Val) (y : τ.Val) (s : State), s.r 1 = 0 → s.r 2 = 1 → B ≤ s.r 0 →
      Rep B (s.r 0) s.m (.list σ) (s.r k) l →
      Rep B (s.r 0) s.m τ (s.r (k + 1)) y → s.r 0 + 2 * foldCost f l y ≤ W → foldPeak f l y ≤ W →
      ∃ s' t, Run K W (.whileLess 1 k (.seq (split (k + 2) k) (.seq (cell (k + 1) (k + 1) (k + 2))
          (compile f (k + 1))))) s s' t ∧
        After k (2 * foldCost f l y) s s' ∧
        Rep B (s'.r 0) s'.m τ (s'.r (k + 1)) (l.foldl (fun s a => f.eval (s, a)) y) ∧
        t ≤ 9 * foldCost f l y + 1 := by
  intro l
  induction l with
  | nil =>
    intro y s h1 h2 hF hn hy hW hp
    have hn' : s.r k = 0 := hn
    exact ⟨s, 1, .while_stop (by omega), (After.refl h1 h2).mono le_rfl (by omega), hy, by omega⟩
  | cons a l ih =>
    intro y s h1 h2 hF hn hy hW hp
    simp only [foldCost, foldPeak] at hW hp ⊢
    have hn0 : B ≤ s.r k := hn.1
    -- a list that is not empty lies like a pair
    have hn' : Rep B (s.r 0) s.m (.prod σ (.list σ)) (s.r k) (a, l) := hn
    obtain ⟨s1, r1, a1, k1, m1, x1, l1⟩ := run_split (K := K) (W := W) (k := k) (a := k + 2) hk
      (by omega) le_rfl (by omega) h1 h2 (by omega) hn'
    have h01 := a1.high
    have hy1 : Rep B (s1.r 0) s1.m τ (s1.r (k + 1)) y := by
      rw [k1 (k + 1) (by omega) (by omega)]; exact hy.after a1
    obtain ⟨s2, r2, a2, k2, y2⟩ := run_pair (K := K) (W := W) (k := k + 1) (a := k + 1) (b := k + 2)
      (by omega) (by omega) (by omega) a1.one a1.two (by omega) (hF.trans a1.low) (σ := τ) (τ := σ)
      (x := (y, a)) hy1 x1
    have h02 := a2.high
    obtain ⟨s3, t3, r3, a3, y3, ht3⟩ := hf (k + 1) s2 (y, a) (by omega) a2.one a2.two
      (hF.trans (a1.low.trans a2.low)) y2 (by omega) (by omega)
    have h03 := a3.high
    have l3 : Rep B (s3.r 0) s3.m (.list σ) (s3.r k) l := by
      rw [a3.regs k (by omega) (by omega), k2 k (by omega) (by omega)]
      exact (l1.after a2).after a3
    obtain ⟨s', t', r', a', y', ht'⟩ := ih (f.eval (y, a)) s3 a3.one a3.two
      (hF.trans (a1.low.trans (a2.low.trans a3.low))) l3 y3 (by omega) (by omega)
    refine ⟨s', _, .while_go (by omega) (.seq r1 (.seq r2 r3)) r', ?_, y', by omega⟩
    exact ((a1.trans a2 (by omega) le_rfl).trans a3 (by omega) le_rfl).trans a' le_rfl (by omega)

end loops

/-! ## The compiler is correct -/

/-- **The compiler is correct.** -/
theorem compile_makes {K : List (ℝ × ℝ)} {W B : ℕ} (hB : 0 < B) {σ τ : Ty} (c : Code σ τ) :
    Correct K W B c := by
  induction c with
  | id =>
    intro k s x hk h1 h2 hF hx hW hp
    exact Makes.setR hk h1 h2 .sub (by rw [h1]; exact hx) (by simp [Code.cost])
  | comp g f ihg ihf =>
    intro k s x hk h1 h2 hF hx hW hp
    simp only [Code.cost, Code.peak] at hW hp ⊢
    obtain ⟨s1, t1, r1, a1, x1, ht1⟩ := ihf k s x hk h1 h2 hF hx (by omega) (by omega)
    have h01 := a1.high
    exact Makes.after r1 a1 (ihg k s1 _ hk a1.one a1.two (hF.trans a1.low) x1 (by omega) (by omega))
      le_rfl (by omega) (by omega)
  | num n =>
    intro k s x hk h1 h2 hF hx hW hp
    exact Makes.setR hk h1 h2 (.const hp) rfl (by simp [Code.cost])
  | fst =>
    intro k s x hk h1 h2 hF hx hW hp
    exact Makes.setR hk h1 h2 .load hx.2.2.1 (by simp [Code.cost])
  | snd =>
    intro k s x hk h1 h2 hF hx hW hp
    simp only [Code.cost] at hW ⊢
    have h3 := hx.2.1
    exact Makes.after (C₁ := 0) (C₂ := 0) (.add (by omega)) ((After.refl h1 h2).setR hk le_rfl)
      (Makes.setR hk (by regs [h1]) (by regs [h2]) .load (by regs [h2]; exact hx.2.2.2) le_rfl)
      le_rfl (by omega) (by omega)
  | pair f g ihf ihg =>
    intro k s x hk h1 h2 hF hx hW hp
    simp only [Code.cost, Code.peak] at hW hp ⊢
    have a1 : After (k + 1) 0 s (s.setR (k + 1) (s.r k - s.r 1)) :=
      (After.refl h1 h2).setR (by omega) le_rfl
    obtain ⟨s2, t2, r2, a2, x2, ht2⟩ := ihf (k + 1) (s.setR (k + 1) (s.r k - s.r 1)) x (by omega)
      a1.one a1.two (hF.trans a1.low) (by regs [h1]; exact hx) (by regs; omega) (by omega)
    have b2 := a1.trans a2 le_rfl le_rfl
    have h02 := b2.high
    have a3 : After (k + 2) 0 s2 (s2.setR (k + 2) (s2.r k - s2.r 1)) :=
      (After.refl b2.one b2.two).setR (by omega) le_rfl
    obtain ⟨s4, t4, r4, a4, x4, ht4⟩ := ihg (k + 2) (s2.setR (k + 2) (s2.r k - s2.r 1)) x (by omega)
      a3.one a3.two (hF.trans (b2.low.trans a3.low))
      (by regs [b2.one, b2.regs k (by omega) (by omega)]; exact hx.after b2) (by regs; omega)
      (by omega)
    have b4 := a3.trans a4 le_rfl le_rfl
    have h04 := b4.high
    have x2' : Rep B (s4.r 0) s4.m _ (s4.r (k + 1)) (f.eval x) := by
      rw [b4.regs (k + 1) (by omega) (by omega)]; exact x2.after b4
    obtain ⟨s5, r5, a5, k5, x5⟩ := run_pair (K := K) (W := W) (k := k) (a := k + 1) (b := k + 2)
      hk (by omega) (by omega) b4.one b4.two (by omega) (hF.trans (b2.low.trans b4.low))
      (x := (f.eval x, g.eval x)) x2' x4
    refine ⟨s5, _, .seq .sub (.seq r2 (.seq .sub (.seq r4 r5))), ?_, x5, by omega⟩
    exact ((b2.mono (k' := k) (by omega) le_rfl).trans b4 (by omega) le_rfl).trans a5 le_rfl
      (by omega)
  | add =>
    intro k s x hk h1 h2 hF hx hW hp
    simp only [Code.cost, Code.peak] at hW hp ⊢
    obtain ⟨s1, r1, a1, k1, m1, x1, y1⟩ := run_split (K := K) (W := W) (k := k) (a := k + 1) hk
      (by omega) le_rfl (by omega) h1 h2 (by omega) hx
    have x1' : s1.r (k + 1) = x.1 := x1
    have y1' : s1.r k = x.2 := y1
    refine Makes.after (C₂ := 0) r1 a1 (Makes.setR hk a1.one a1.two (.add ?_) ?_ le_rfl) le_rfl
      (by omega) (by omega)
    · rw [x1', y1']; exact hp
    · rw [x1', y1']; rfl
  | sub =>
    intro k s x hk h1 h2 hF hx hW hp
    simp only [Code.cost] at hW ⊢
    obtain ⟨s1, r1, a1, k1, m1, x1, y1⟩ := run_split (K := K) (W := W) (k := k) (a := k + 1) hk
      (by omega) le_rfl (by omega) h1 h2 (by omega) hx
    have x1' : s1.r (k + 1) = x.1 := x1
    have y1' : s1.r k = x.2 := y1
    refine Makes.after (C₂ := 0) r1 a1 (Makes.setR hk a1.one a1.two .sub ?_ le_rfl) le_rfl
      (by omega) (by omega)
    rw [x1', y1']; rfl
  | ifLess c f g ihc ihf ihg =>
    intro k s x hk h1 h2 hF hx hW hp
    simp only [Code.cost, Code.peak, Code.eval] at hW hp ⊢
    have a1 : After (k + 1) 0 s (s.setR (k + 1) (s.r k - s.r 1)) :=
      (After.refl h1 h2).setR (by omega) le_rfl
    obtain ⟨s2, t2, r2, a2, x2, ht2⟩ := ihc (k + 1) (s.setR (k + 1) (s.r k - s.r 1)) x (by omega)
      a1.one a1.two (hF.trans a1.low) (by regs [h1]; exact hx) (by regs; omega) (by omega)
    have b2 := a1.trans a2 le_rfl le_rfl
    have h02 := b2.high
    obtain ⟨s3, r3, a3, k3, m3, x3, y3⟩ := run_split (K := K) (W := W) (k := k + 1) (a := k + 2)
      (v := k + 1) (by omega) (by omega) le_rfl (by omega) b2.one b2.two (by omega) x2
    have x3' : s3.r (k + 2) = (c.eval x).1 := x3
    have y3' : s3.r (k + 1) = (c.eval x).2 := y3
    have b3 := b2.trans a3 le_rfl le_rfl
    have h03 := b3.high
    have hx3 : Rep B (s3.r 0) s3.m _ (s3.r k) x := by
      rw [b3.regs k (by omega) (by omega)]; exact hx.after b3
    by_cases hc : (c.eval x).1 < (c.eval x).2
    · simp only [ite_eq_left hc] at hW hp ⊢
      obtain ⟨s4, t4, r4, a4, x4, ht4⟩ := ihf k s3 x hk b3.one b3.two (hF.trans b3.low) hx3
        (by omega) (by omega)
      refine ⟨s4, _, .seq .sub (.seq r2 (.seq r3 (.if_yes (by rw [x3', y3']; exact hc) r4))),
        (b3.mono (k' := k) (by omega) le_rfl).trans a4 le_rfl (by omega), x4, by omega⟩
    · simp only [ite_eq_right hc] at hW hp ⊢
      obtain ⟨s4, t4, r4, a4, x4, ht4⟩ := ihg k s3 x hk b3.one b3.two (hF.trans b3.low) hx3
        (by omega) (by omega)
      refine ⟨s4, _, .seq .sub (.seq r2 (.seq r3 (.if_no (by rw [x3', y3']; exact hc) r4))),
        (b3.mono (k' := k) (by omega) le_rfl).trans a4 le_rfl (by omega), x4, by omega⟩
  | nil =>
    intro k s x hk h1 h2 hF hx hW hp
    exact Makes.setR hk h1 h2 (.const (Nat.zero_le _)) rfl (by simp [Code.cost])
  | cons =>
    intro k s x hk h1 h2 hF hx hW hp
    exact Makes.setR hk h1 h2 .sub (by rw [h1]; exact hx) (by simp [Code.cost])
  | case f g ihf ihg =>
    intro k s x hk h1 h2 hF hx hW hp
    obtain ⟨l, x⟩ := x
    have hx1 := hx.1
    have hx2 := hx.2.1
    have hx3 := hx.2.2.1
    have hx4 := hx.2.2.2
    have a1 : After (k + 1) 0 s (s.setR (k + 1) (s.m (s.r k))) :=
      (After.refl h1 h2).setR (by omega) le_rfl
    cases l with
    | nil =>
      simp only [Code.cost, Code.peak, Code.eval] at hW hp ⊢
      have hx3' : s.m (s.r k) = 0 := hx3
      obtain ⟨s4, t4, r4, a4, x4, ht4⟩ := ihf k
        (((s.setR (k + 1) (s.m (s.r k))).setR k (s.r k + 1)).setR k (s.m (s.r k + 1))) x hk
        (by regs [h1]) (by regs [h2]) (by regs; exact hF) (by regs; exact hx4) (by regs; omega) hp
      refine ⟨s4, _, .seq .load (.if_no (by regs [h1, hx3']; omega)
        (.seq (s' := ((s.setR (k + 1) (s.m (s.r k))).setR k (s.r k + 1)).setR k (s.m (s.r k + 1)))
          (t := 1 + 1) (.seq (s' := (s.setR (k + 1) (s.m (s.r k))).setR k (s.r k + 1)) ?_ ?_) r4)),
        ?_, x4, by omega⟩
      · have := Run.add (K := K) (W := W) (s := s.setR (k + 1) (s.m (s.r k))) (a := k) (b := k)
          (c := 2) (by regs [h2]; omega)
        rwa [setR_ne _ _ k _ (by omega), setR_ne _ _ 2 _ (by omega), h2] at this
      · have := Run.load (K := K) (W := W)
          (s := (s.setR (k + 1) (s.m (s.r k))).setR k (s.r k + 1)) (a := k) (b := k)
        rwa [setR_same, setR_m, setR_m] at this
      · have a3 := ((a1.mono (k' := k) (by omega) le_rfl).setR (v := s.r k + 1) hk le_rfl).setR
          (v := s.m (s.r k + 1)) hk le_rfl
        exact a3.trans a4 le_rfl (by omega)
    | cons a l =>
      simp only [Code.cost, Code.peak, Code.eval] at hW hp ⊢
      have hx3' : B ≤ s.m (s.r k) := hx3.1
      obtain ⟨s4, t4, r4, a4, x4, ht4⟩ := ihg k (s.setR (k + 1) (s.m (s.r k))) ((a, l), x) hk
        a1.one a1.two (hF.trans a1.low) (by regs; exact hx) (by regs; omega) hp
      exact ⟨s4, _, .seq .load (.if_yes (by regs [h1]; omega) r4),
        (a1.mono (k' := k) (by omega) le_rfl).trans a4 le_rfl (by omega), x4, by omega⟩
  | iter f ih =>
    intro k s x hk h1 h2 hF hx hW hp
    obtain ⟨n, y⟩ := x
    rw [cost_iter] at hW ⊢
    rw [peak_iter] at hp
    have a1 : After (k + 1) 0 s (s.setR (k + 1) (s.r k - s.r 1)) :=
      (After.refl h1 h2).setR (by omega) le_rfl
    obtain ⟨s2, r2, a2, k2, m2, x2, y2⟩ := run_split (K := K) (W := W) (k := k) (a := k)
      (v := k + 1) (s := s.setR (k + 1) (s.r k - s.r 1)) hk le_rfl (by omega) (by omega)
      a1.one a1.two (by regs; omega) (by regs [h1]; exact hx)
    have b2 := (a1.mono (k' := k) (by omega) le_rfl).trans a2 le_rfl le_rfl
    have h02 := b2.high
    obtain ⟨s3, t3, r3, a3, y3, ht3⟩ := run_iter ih hk n y s2 b2.one b2.two (hF.trans b2.low) x2 y2
      (by omega) hp
    have b3 := b2.trans a3 le_rfl le_rfl
    refine ⟨_, _, .seq .sub (.seq r2 (.seq r3 .sub)),
      (b3.setR hk le_rfl).mono le_rfl (by omega), ?_, by omega⟩
    regs [b3.one]; exact y3
  | fold f ih =>
    intro k s x hk h1 h2 hF hx hW hp
    obtain ⟨l, y⟩ := x
    rw [cost_fold] at hW ⊢
    rw [peak_fold] at hp
    have a1 : After (k + 1) 0 s (s.setR (k + 1) (s.r k - s.r 1)) :=
      (After.refl h1 h2).setR (by omega) le_rfl
    obtain ⟨s2, r2, a2, k2, m2, x2, y2⟩ := run_split (K := K) (W := W) (k := k) (a := k)
      (v := k + 1) (s := s.setR (k + 1) (s.r k - s.r 1)) hk le_rfl (by omega) (by omega)
      a1.one a1.two (by regs; omega) (by regs [h1]; exact hx)
    have b2 := (a1.mono (k' := k) (by omega) le_rfl).trans a2 le_rfl le_rfl
    have h02 := b2.high
    obtain ⟨s3, t3, r3, a3, y3, ht3⟩ := run_fold ih hk hB l y s2 b2.one b2.two (hF.trans b2.low)
      x2 y2 (by omega) hp
    have b3 := b2.trans a3 le_rfl le_rfl
    refine ⟨_, _, .seq .sub (.seq r2 (.seq r3 .sub)),
      (b3.setR hk le_rfl).mono le_rfl (by omega), ?_, by omega⟩
    regs [b3.one]; exact y3

end Algorithm
