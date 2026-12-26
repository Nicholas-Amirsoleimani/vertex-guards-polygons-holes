module

public import Algorithm.Machine
public import Algorithm.Code

/-!
# Values in the memory of the machine

Not needed to read the final theorem.  Register 0 holds the first free address, register 1 the number
0 and register 2 the number 1.  New cells are only taken at the free address, and a cell is never
overwritten, so that everything that lies in the memory stays valid.
-/

@[expose] public section

namespace Algorithm

/-! ## Registers and cells after a change -/

section
variable (s : State) (a b v : ℕ)

theorem setR_same : (s.setR a v).r a = v := by simp [State.setR]
theorem setR_ne (h : b ≠ a) : (s.setR a v).r b = s.r b := by simp [State.setR, h]
theorem setR_m : (s.setR a v).m = s.m := rfl
theorem setM_same : (s.setM a v).m a = v := by simp [State.setM]
theorem setM_ne (h : b ≠ a) : (s.setM a v).m b = s.m b := by simp [State.setM, h]
theorem setM_r : (s.setM a v).r = s.r := rfl
end

/-- Works out what a register or a cell holds after some instructions. -/
syntax "regs" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| regs) => `(tactic| simp (disch := omega) only
      [setR_same, setR_ne, setR_m, setM_same, setM_ne, setM_r])
  | `(tactic| regs [$as,*]) => `(tactic| simp (disch := omega) only
      [setR_same, setR_ne, setR_m, setM_same, setM_ne, setM_r, $as,*])

/-! ## How a value lies in the memory -/

/-- A list lies at `v`: 0 for the empty list, otherwise `v` is the address of two cells, for the first
element and for the rest. -/
def RepList (B F : ℕ) (m : ℕ → ℕ) {α : Type} (R : ℕ → α → Prop) : List α → ℕ → Prop
  | [], v => v = 0
  | a :: l, v => B ≤ v ∧ v + 1 < F ∧ R (m v) a ∧ RepList B F m R l (m (v + 1))

/-- The number `v` stands for the value `x`: a number stands for itself, a pair is given by the
address of two cells.  All these cells lie at addresses from `B` up to `F - 1`. -/
def Rep (B F : ℕ) (m : ℕ → ℕ) : (σ : Ty) → ℕ → σ.Val → Prop
  | .nat, v, n => v = n
  | .prod σ τ, v, x => B ≤ v ∧ v + 1 < F ∧ Rep B F m σ (m v) x.1 ∧ Rep B F m τ (m (v + 1)) x.2
  | .list σ, v, l => RepList B F m (fun w a => Rep B F m σ w a) l v

/-- A value stays valid when only cells outside of `B, …, F - 1` change. -/
theorem Rep.mono {B F F' : ℕ} {m m' : ℕ → ℕ} (hF : F ≤ F') (hm : ∀ i, B ≤ i → i < F → m' i = m i) :
    ∀ {σ : Ty} {v : ℕ} {x : σ.Val}, Rep B F m σ v x → Rep B F' m' σ v x := by
  intro σ
  induction σ with
  | nat => intro v x h; exact h
  | prod σ τ ih ih' =>
    rintro v x ⟨h1, h2, h3, h4⟩
    refine ⟨h1, by omega, ?_, ?_⟩
    · rw [hm v h1 (by omega)]; exact ih h3
    · rw [hm (v + 1) (by omega) h2]; exact ih' h4
  | list σ ih =>
    intro v x
    induction x generalizing v with
    | nil => intro h; exact h
    | cons a l ihl =>
      rintro ⟨h1, h2, h3, h4⟩
      refine ⟨h1, by omega, ?_, ?_⟩
      · rw [hm v h1 (by omega)]; exact ih h3
      · rw [hm (v + 1) (by omega) h2]; exact ihl h4

/-! ## What a piece of program leaves alone -/

/-- From `s` to `s'` only the registers `0` and `k, k + 1, …` have changed, no used cell has changed,
and at most `C` new cells are in use. -/
structure After (k C : ℕ) (s s' : State) : Prop where
  one : s'.r 1 = 0
  two : s'.r 2 = 1
  low : s.r 0 ≤ s'.r 0
  high : s'.r 0 ≤ s.r 0 + C
  regs : ∀ j, 0 < j → j < k → s'.r j = s.r j
  mem : ∀ i < s.r 0, s'.m i = s.m i

theorem After.refl {k : ℕ} {s : State} (h1 : s.r 1 = 0) (h2 : s.r 2 = 1) : After k 0 s s :=
  ⟨h1, h2, le_rfl, by omega, fun _ _ _ => rfl, fun _ _ => rfl⟩

theorem After.trans {k k' C C' C'' : ℕ} {s s' s'' : State} (h : After k C s s')
    (h' : After k' C' s' s'') (hk : k ≤ k') (hC : C + C' ≤ C'') : After k C'' s s'' :=
  ⟨h'.one, h'.two, h.low.trans h'.low, by have := h.high; have := h'.high; omega,
    fun j h0 hj => (h'.regs j h0 (by omega)).trans (h.regs j h0 hj),
    fun i hi => (h'.mem i (by have := h.low; omega)).trans (h.mem i hi)⟩

theorem After.mono {k k' C C' : ℕ} {s s' : State} (h : After k C s s') (hk : k' ≤ k) (hC : C ≤ C') :
    After k' C' s s' :=
  ⟨h.one, h.two, h.low, h.high.trans (by omega), fun j h0 hj => h.regs j h0 (by omega), h.mem⟩

/-- One register is changed. -/
theorem After.setR {k C a v : ℕ} {s s' : State} (h : After k C s s') (hk : 3 ≤ k) (ha : k ≤ a) :
    After k C s (s'.setR a v) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨?_, ?_, ?_, ?_, fun j h0 hj => ?_, fun i hi => ?_⟩
  · regs [h1]
  · regs [h2]
  · regs; exact h3
  · regs; exact h4
  · rw [setR_ne _ _ _ _ (by omega)]; exact h5 j h0 hj
  · rw [setR_m]; exact h6 i hi

theorem Rep.after {B k C : ℕ} {s s' : State} (h : After k C s s') {σ : Ty} {v : ℕ} {x : σ.Val}
    (hr : Rep B (s.r 0) s.m σ v x) : Rep B (s'.r 0) s'.m σ v x :=
  hr.mono h.low fun i _ hi => h.mem i hi

/-! ## Two new cells -/

/-- Writes the registers `a` and `b` into two new cells; their address comes into register `k`. -/
def cell (k a b : ℕ) : Prog :=
  .seq (.store 0 a) (.seq (.add 0 0 2) (.seq (.store 0 b) (.seq (.sub k 0 2) (.add 0 0 2))))

theorem run_cell {K : List (ℝ × ℝ)} {W k a b : ℕ} {s : State} (hk : 3 ≤ k) (ha : 0 < a) (hb : 0 < b)
    (h1 : s.r 1 = 0) (h2 : s.r 2 = 1) (hW : s.r 0 + 2 ≤ W) :
    ∃ s', Run K W (cell k a b) s s' 5 ∧ After k 2 s s' ∧ s'.r k = s.r 0 ∧ s'.r 0 = s.r 0 + 2 ∧
      (∀ j, 0 < j → j ≠ k → s'.r j = s.r j) ∧ s'.m (s.r 0) = s.r a ∧ s'.m (s.r 0 + 1) = s.r b := by
  refine ⟨_, .seq .store (.seq (.add ?_) (.seq .store (.seq .sub (.add ?_)))), ?_⟩
  · regs; omega
  · regs; omega
  · refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
    · regs [h1]
    · regs [h2]
    · regs; omega
    · regs; omega
    · intro j h0 hj; regs
    · intro i hi; regs
    · regs; omega
    · regs [h2]
    · intro j h0 hj; regs
    · regs
    · regs [h2]

/-- Two values become a pair. -/
theorem run_pair {K : List (ℝ × ℝ)} {W B k a b : ℕ} {s : State} (hk : 3 ≤ k) (ha : 0 < a) (hb : 0 < b)
    (h1 : s.r 1 = 0) (h2 : s.r 2 = 1) (hW : s.r 0 + 2 ≤ W) (hF : B ≤ s.r 0) {σ τ : Ty}
    {x : (Ty.prod σ τ).Val}
    (hx : Rep B (s.r 0) s.m σ (s.r a) x.1) (hy : Rep B (s.r 0) s.m τ (s.r b) x.2) :
    ∃ s', Run K W (cell k a b) s s' 5 ∧ After k 2 s s' ∧ (∀ j, 0 < j → j ≠ k → s'.r j = s.r j) ∧
      Rep B (s'.r 0) s'.m (.prod σ τ) (s'.r k) x := by
  obtain ⟨s', hr, hA, hk', h0, hj, ha', hb'⟩ := run_cell (K := K) hk ha hb h1 h2 hW
  refine ⟨s', hr, hA, hj, ?_⟩
  rw [hk']
  refine ⟨hF, by omega, ?_, ?_⟩
  · rw [ha']; exact hx.after hA
  · rw [hb']; exact hy.after hA

/-- Register `v` holds a pair; its first part comes into register `a`, its second part into `v`. -/
def split (a v : ℕ) : Prog := .seq (.load a v) (.seq (.add v v 2) (.load v v))

theorem run_split {K : List (ℝ × ℝ)} {W B k a v : ℕ} {s : State} (hk : 3 ≤ k) (ha : k ≤ a) (hv : k ≤ v)
    (hav : a ≠ v) (h1 : s.r 1 = 0) (h2 : s.r 2 = 1) (hW : s.r 0 ≤ W) {σ τ : Ty}
    {x : (Ty.prod σ τ).Val} (hx : Rep B (s.r 0) s.m (.prod σ τ) (s.r v) x) :
    ∃ s', Run K W (split a v) s s' 3 ∧ After k 0 s s' ∧
      (∀ j, j ≠ a → j ≠ v → s'.r j = s.r j) ∧ s'.m = s.m ∧
      Rep B (s'.r 0) s'.m σ (s'.r a) x.1 ∧ Rep B (s'.r 0) s'.m τ (s'.r v) x.2 := by
  obtain ⟨x1, x2, x3, x4⟩ := hx
  refine ⟨_, .seq .load (.seq (.add ?_) .load),
    (((After.refl h1 h2).setR hk ha).setR hk hv).setR hk hv, ?_, ?_, ?_, ?_⟩
  · regs [h2]; omega
  · intro j h3 h4; regs
  · regs
  · regs; exact x3
  · regs [h2]; exact x4

/-! ## Programs that make a value -/

/-- Started in `s`, the program `p` stops after at most `T` steps, has used at most `C` new cells, and
has put the value `x` into register `k`. -/
def Makes (K : List (ℝ × ℝ)) (W B k : ℕ) (p : Prog) (s : State) (C T : ℕ) (σ : Ty) (x : σ.Val) :
    Prop :=
  ∃ s' t, Run K W p s s' t ∧ After k C s s' ∧ Rep B (s'.r 0) s'.m σ (s'.r k) x ∧ t ≤ T

theorem Makes.after {K : List (ℝ × ℝ)} {W B k k' C C₁ C₂ T t₁ T₂ : ℕ} {p p' : Prog} {s s₁ : State}
    {σ : Ty} {x : σ.Val} (h : Run K W p s s₁ t₁) (hA : After k' C₁ s s₁)
    (h' : Makes K W B k p' s₁ C₂ T₂ σ x) (hk : k ≤ k') (hC : C₁ + C₂ ≤ C) (hT : t₁ + T₂ ≤ T) :
    Makes K W B k (.seq p p') s C T σ x := by
  obtain ⟨s', t, hr, hA', hx, ht⟩ := h'
  exact ⟨s', t₁ + t, .seq h hr, ⟨hA'.one, hA'.two, hA.low.trans hA'.low,
    by have := hA.high; have := hA'.high; omega,
    fun j h0 hj => (hA'.regs j h0 hj).trans (hA.regs j h0 (by omega)),
    fun i hi => (hA'.mem i (by have := hA.low; omega)).trans (hA.mem i hi)⟩, hx, by omega⟩

/-- A program that ends with one changed register. -/
theorem Makes.setR {K : List (ℝ × ℝ)} {W B k v t C T : ℕ} {p : Prog} {s : State} {σ : Ty} {x : σ.Val}
    (hk : 3 ≤ k) (h1 : s.r 1 = 0) (h2 : s.r 2 = 1) (h : Run K W p s (s.setR k v) t)
    (hx : Rep B (s.r 0) s.m σ v x) (hT : t ≤ T) : Makes K W B k p s C T σ x := by
  have hA : After k 0 s (s.setR k v) := (After.refl h1 h2).setR hk le_rfl
  refine ⟨_, t, h, ⟨hA.one, hA.two, hA.low, hA.high.trans (by omega), hA.regs, hA.mem⟩, ?_, hT⟩
  rw [setR_same]; exact hx.after hA

end Algorithm
