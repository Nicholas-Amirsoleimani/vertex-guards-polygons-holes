module

public import Algorithm.Code

/-!
# Tools for `Poly`, part 1: sizes, bounds, and the two loops

Not needed to read the final theorem.  `PBdd g`: the number `g a` is at most a power of the size of
`a`.  From the codes of `Algorithm/Code.lean` this file proves the basic closure properties of `Poly`
(constants, composition, pairs, cases) and the loops `Poly.iterate`, `Poly.foldl`; the later files use
only these.
-/

@[expose] public section

namespace Algorithm

variable {α β γ σ : Type} [Enc α] [Enc β] [Enc γ] [Enc σ]

/-! ### Sizes -/

theorem Ty.one_le_size : ∀ (σ : Ty) (x : σ.Val), 1 ≤ σ.size x
  | .nat, n => by simp [Ty.size]
  | .prod _ _, x => by simp [Ty.size]
  | .list _, l => by simp [Ty.size]

theorem one_le_size (a : α) : 1 ≤ size a := Ty.one_le_size _ _

@[simp] theorem size_nat (n : ℕ) : size n = n + 1 := rfl

@[simp] theorem size_fin {n : ℕ} (i : Fin n) : size i = i.1 + 1 := rfl

@[simp] theorem size_pair (a : α) (b : β) : size (a, b) = size a + size b + 1 := rfl

theorem size_prod (p : α × β) : size p = size p.1 + size p.2 + 1 := rfl

@[simp] theorem size_true : size true = 2 := rfl

@[simp] theorem size_false : size false = 1 := rfl

theorem size_bool_le (b : Bool) : size b ≤ 2 := by cases b <;> simp

theorem size_list (l : List α) : size l = (l.map fun a => size a + 1).sum + 1 := by
  change ((l.map enc).map fun a => (Enc.ty α).size a + 1).sum + 1 = _
  rw [List.map_map]; rfl

@[simp] theorem size_nil : size ([] : List α) = 1 := rfl

@[simp] theorem size_cons (a : α) (l : List α) : size (a :: l) = size a + size l + 1 := by
  simp only [size_list, List.map_cons, List.sum_cons]; omega

@[simp] theorem size_none : size (none : Option α) = 1 := rfl

@[simp] theorem size_some (a : α) : size (some a) = size a + 2 := by
  change ([enc a].map fun a => (Enc.ty α).size a + 1).sum + 1 = _
  simp [size]

/-! ### Bounds by a power of the size -/

/-- `g a` is at most a power of the size of `a`. -/
def PBdd (g : α → ℕ) : Prop := ∃ k : ℕ, ∀ a, g a ≤ (size a + 2) ^ k

protected theorem PBdd.mono {f g : α → ℕ} (hg : PBdd g) (h : ∀ a, f a ≤ g a) : PBdd f :=
  hg.imp fun _ hk a => (h a).trans (hk a)

protected theorem PBdd.const (n : ℕ) : PBdd fun _ : α => n :=
  ⟨n, fun a => (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left (by omega) _)⟩

protected theorem PBdd.size : PBdd (Algorithm.size : α → ℕ) := ⟨1, fun a => by simp⟩

protected theorem PBdd.mul {f g : α → ℕ} (hf : PBdd f) (hg : PBdd g) : PBdd fun a => f a * g a := by
  obtain ⟨k, hk⟩ := hf
  obtain ⟨m, hm⟩ := hg
  exact ⟨k + m, fun a => by rw [pow_add]; exact Nat.mul_le_mul (hk a) (hm a)⟩

protected theorem PBdd.add {f g : α → ℕ} (hf : PBdd f) (hg : PBdd g) : PBdd fun a => f a + g a := by
  obtain ⟨k, hk⟩ := hf
  obtain ⟨m, hm⟩ := hg
  refine ⟨k + m + 1, fun a => ?_⟩
  have h1 : (Algorithm.size a + 2) ^ k ≤ (Algorithm.size a + 2) ^ (k + m) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : (Algorithm.size a + 2) ^ m ≤ (Algorithm.size a + 2) ^ (k + m) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : 2 * (Algorithm.size a + 2) ^ (k + m) ≤ (Algorithm.size a + 2) ^ (k + m + 1) := by
    rw [pow_succ, mul_comm]; exact Nat.mul_le_mul le_rfl (by omega)
  have := hk a
  have := hm a
  dsimp only
  omega

protected theorem PBdd.max {f g : α → ℕ} (hf : PBdd f) (hg : PBdd g) : PBdd fun a => max (f a) (g a) :=
  (hf.add hg).mono fun a => by omega

protected theorem PBdd.pow {f : α → ℕ} (hf : PBdd f) (n : ℕ) : PBdd fun a => f a ^ n := by
  obtain ⟨k, hk⟩ := hf
  exact ⟨k * n, fun a => by rw [pow_mul]; exact Nat.pow_le_pow_left (hk a) _⟩

protected theorem PBdd.comp {g : β → ℕ} {f : α → β} (hg : PBdd g) (hf : PBdd fun a => Algorithm.size (f a)) :
    PBdd fun a => g (f a) := by
  obtain ⟨k, hk⟩ := hg
  exact ((hf.add (.const 2)).pow k).mono fun a => hk (f a)

/-- A bound for `g a b` that depends on `a` only, for all `b` of bounded size. -/
theorem PBdd.exists_bound {g : α → β → ℕ} (hg : PBdd fun p : α × β => g p.1 p.2) {S : α → ℕ}
    (hS : PBdd S) : ∃ C : α → ℕ, PBdd C ∧ ∀ a b, Algorithm.size b ≤ S a → g a b ≤ C a := by
  obtain ⟨k, hk⟩ := hg
  refine ⟨fun a => (Algorithm.size a + S a + 1 + 2) ^ k,
    (((PBdd.size.add hS).add (.const 1)).add (.const 2)).pow k, fun a b h =>
      (hk (a, b)).trans (Nat.pow_le_pow_left ?_ _)⟩
  simp only [size_pair]; omega

/-! ### `Poly` through `PBdd` -/

theorem Poly.of_code {f : α → β} (c : Code (Enc.ty α) (Enc.ty β))
    (h1 : ∀ a, c.eval (enc a) = enc (f a)) (h2 : PBdd fun a : α => c.cost (enc a))
    (h3 : PBdd fun a : α => c.peak (enc a)) (h4 : PBdd fun a => size (f a)) : Poly f := by
  obtain ⟨k, hk⟩ := (h2.add h3).add h4
  refine ⟨c, k, fun a => ?_⟩
  have := hk a
  dsimp only at this
  exact ⟨h1 a, by omega, by omega, by omega⟩

theorem Poly.code {f : α → β} (h : Poly f) : ∃ c : Code (Enc.ty α) (Enc.ty β),
    (∀ a, c.eval (enc a) = enc (f a)) ∧ (PBdd fun a : α => c.cost (enc a)) ∧
      (PBdd fun a : α => c.peak (enc a)) := by
  obtain ⟨c, k, hk⟩ := h
  exact ⟨c, fun a => (hk a).1, ⟨k, fun a => (hk a).2.1⟩, ⟨k, fun a => (hk a).2.2.1⟩⟩

/-- The size of the result is bounded. -/
theorem Poly.pbdd_size {f : α → β} (h : Poly f) : PBdd fun a => size (f a) := by
  obtain ⟨c, k, hk⟩ := h
  exact ⟨k, fun a => (hk a).2.2.2⟩

/-- A number that can be computed is bounded. -/
theorem Poly.pbdd {f : α → ℕ} (h : Poly f) : PBdd f :=
  h.pbdd_size.mono fun a => by simp

theorem Poly.of_eq {f g : α → β} (hf : Poly f) (h : ∀ a, f a = g a) : Poly g :=
  (funext h : f = g) ▸ hf

protected theorem Poly.id : Poly fun a : α => a :=
  .of_code .id (fun _ => rfl) (.const 1) (.const 0) .size

protected theorem Poly.comp {g : β → γ} {f : α → β} (hg : Poly g) (hf : Poly f) :
    Poly fun a => g (f a) := by
  have hs := hf.pbdd_size
  have hgs := hg.pbdd_size
  obtain ⟨c, c1, c2, c3⟩ := hf.code
  obtain ⟨d, d1, d2, d3⟩ := hg.code
  refine .of_code (.comp d c) (fun a => ?_) ?_ ?_ (hgs.comp hs)
  · simp only [Code.eval, c1, d1]
  · simp only [Code.cost, c1]
    exact (c2.add (d2.comp hs)).add (.const 1)
  · simp only [Code.peak, c1]
    exact c3.max (d3.comp hs)

/-- Any constant value has a code. -/
theorem Code.exists_const (σ : Ty) : ∀ (τ : Ty) (v : τ.Val), ∃ (c : Code σ τ) (K : ℕ),
    ∀ x, c.eval x = v ∧ c.cost x ≤ K ∧ c.peak x ≤ K
  | .nat, n => ⟨.num n, n + 1, fun x => ⟨rfl, by simp [Code.cost], by simp [Code.peak]⟩⟩
  | .prod τ ρ, (v, w) => by
    obtain ⟨c, K, h⟩ := Code.exists_const σ τ v
    obtain ⟨d, L, h'⟩ := Code.exists_const σ ρ w
    refine ⟨.pair c d, K + L + 1, fun x => ?_⟩
    have := h x
    have := h' x
    simp only [Code.eval, Code.cost, Code.peak]
    refine ⟨by simp_all, by omega, by omega⟩
  | .list τ, l => by
    induction l with
    | nil => exact ⟨.nil, 1, fun x => ⟨rfl, by simp [Code.cost], by simp [Code.peak]⟩⟩
    | cons v l ih =>
      obtain ⟨c, K, h⟩ := Code.exists_const σ τ v
      obtain ⟨d, L, h'⟩ := ih
      refine ⟨.comp .cons (.pair c d), K + L + 3, fun x => ?_⟩
      have := h x
      have := h' x
      simp only [Code.eval, Code.cost, Code.peak]
      refine ⟨by simp_all, by omega, by omega⟩

protected theorem Poly.const (b : β) : Poly fun _ : α => b := by
  obtain ⟨c, K, h⟩ := Code.exists_const (Enc.ty α) (Enc.ty β) (enc b)
  exact .of_code c (fun a => (h _).1) ((PBdd.const K).mono fun a => (h _).2.1)
    ((PBdd.const K).mono fun a => (h _).2.2) (.const _)

theorem Poly.pair {f : α → β} {g : α → γ} (hf : Poly f) (hg : Poly g) :
    Poly fun a => (f a, g a) := by
  have hs := hf.pbdd_size
  have hgs := hg.pbdd_size
  obtain ⟨c, c1, c2, c3⟩ := hf.code
  obtain ⟨d, d1, d2, d3⟩ := hg.code
  refine .of_code (.pair c d) (fun a => ?_) ((c2.add d2).add (.const 1)) (c3.max d3)
    ((hs.add hgs).add (.const 1))
  change (c.eval (enc a), d.eval (enc a)) = _
  rw [c1, d1]; rfl

theorem Poly.fst {f : α → β × γ} (hf : Poly f) : Poly fun a => (f a).1 :=
  Poly.comp (g := Prod.fst) (.of_code .fst (fun _ => rfl) (.const 1) (.const 0)
    (PBdd.size.mono fun p => by rw [size_prod]; omega)) hf

theorem Poly.snd {f : α → β × γ} (hf : Poly f) : Poly fun a => (f a).2 :=
  Poly.comp (g := Prod.snd) (.of_code .snd (fun _ => rfl) (.const 1) (.const 0)
    (PBdd.size.mono fun p => by rw [size_prod]; omega)) hf

/-! ### Codes of the other operations -/

theorem Poly.nat_add {f g : α → ℕ} (hf : Poly f) (hg : Poly g) : Poly fun a => f a + g a :=
  Poly.comp (g := fun p : ℕ × ℕ => p.1 + p.2) (.of_code .add (fun _ => rfl) (.const 1)
    (PBdd.size.mono fun p => by change p.1 + p.2 ≤ _; rw [size_prod]; simp; omega)
    (PBdd.size.mono fun p => by rw [size_prod]; simp; omega)) (hf.pair hg)

theorem Poly.nat_sub {f g : α → ℕ} (hf : Poly f) (hg : Poly g) : Poly fun a => f a - g a :=
  Poly.comp (g := fun p : ℕ × ℕ => p.1 - p.2) (.of_code .sub (fun _ => rfl) (.const 1) (.const 0)
    (PBdd.size.mono fun p => by rw [size_prod]; simp; omega)) (hf.pair hg)

theorem Poly.list_cons {f : α → β} {l : α → List β} (hf : Poly f) (hl : Poly l) :
    Poly fun a => f a :: l a :=
  Poly.comp (g := fun p : β × List β => p.1 :: p.2) (.of_code .cons (fun _ => rfl) (.const 1)
    (.const 0) (PBdd.size.mono fun p => by rw [size_prod, size_cons])) (hf.pair hl)

/-- `m < n` as a value. -/
theorem Poly.decide_lt_aux {f g : α → ℕ} (hf : Poly f) (hg : Poly g) :
    Poly fun a => decide (f a < g a) :=
  Poly.comp (g := fun p : ℕ × ℕ => decide (p.1 < p.2)) (.of_code
    (.ifLess (.id : Code (.prod .nat .nat) _) (.num 1) (.num 0) : Code _ .nat)
    (fun p => by
      change (if p.1 < p.2 then 1 else 0 : ℕ) = (if decide (p.1 < p.2) = true then 1 else 0 : ℕ)
      simp)
    ((PBdd.const 3).mono fun p => by simp only [Code.cost]; split <;> simp)
    ((PBdd.const 1).mono fun p => by simp only [Code.peak]; split <;> simp)
    ((PBdd.const 2).mono fun p => size_bool_le _)) (hf.pair hg)

/-- Two cases, by a `Bool`. -/
protected theorem Poly.cond {b : α → Bool} {f g : α → β} (hb : Poly b) (hf : Poly f) (hg : Poly g) :
    Poly fun a => bif b a then f a else g a := by
  have hs := hf.pbdd_size
  have hgs := hg.pbdd_size
  obtain ⟨c, c1, c2, c3⟩ := hf.code
  obtain ⟨d, d1, d2, d3⟩ := hg.code
  obtain ⟨e, e1, e2, e3⟩ := hb.code
  have key : ∀ a, (Code.eval (.pair (.num 0) e) (enc a)).1 <
      (Code.eval (.pair (.num 0) e) (enc a)).2 ↔ b a = true := fun a => by
    change (0 : ℕ) < (e.eval (enc a) : ℕ) ↔ _
    rw [e1]
    change (0 : ℕ) < (if b a = true then 1 else 0 : ℕ) ↔ _
    split <;> simp_all
  refine .of_code (.ifLess (.pair (.num 0) e) c d) (fun a => ?_)
    ((((e2.add (.const 3)).add c2).add d2).mono fun a => ?_)
    (((e3.add c3).add d3).mono fun a => ?_) ((hs.add hgs).mono fun a => ?_)
  · rw [Code.eval]
    simp only [key]
    cases b a <;> simp [c1, d1]
  · rw [Code.cost]
    simp only [Code.cost]
    split <;> omega
  · rw [Code.peak]
    simp only [Code.peak]
    split <;> omega
  · cases b a <;> simp

/-- The two cases of a list. -/
theorem Poly.list_casesOn {l : α → List β} {f : α → γ} {g : α → β → List β → γ} (hl : Poly l)
    (hf : Poly f) (hg : Poly fun p : α × β × List β => g p.1 p.2.1 p.2.2) :
    Poly fun a => (List.casesOn (l a) (f a) (g a) : γ) := by
  suffices h : Poly fun p : List β × α => (List.casesOn p.1 (f p.2) (g p.2) : γ) from
    h.comp (hl.pair .id)
  have hs := hf.pbdd_size
  have hg' : Poly fun p : (β × List β) × α => g p.2 p.1.1 p.1.2 :=
    hg.comp ((Poly.id.snd).pair Poly.id.fst)
  have hgs := hg'.pbdd_size
  obtain ⟨c, c1, c2, c3⟩ := hf.code
  obtain ⟨d, d1, d2, d3⟩ := hg'.code
  -- a bound for a function of the two cases
  have key : ∀ (u : α → ℕ) (v : (β × List β) × α → ℕ), PBdd u → PBdd v →
      PBdd fun p : List β × α => (List.casesOn p.1 (u p.2) fun b t => v ((b, t), p.2) : ℕ) := by
    intro u v ⟨k, hk⟩ ⟨m, hm⟩
    refine ((PBdd.size.add (.const 2)).pow (k + m)).mono fun p => ?_
    obtain ⟨_ | ⟨b, t⟩, a⟩ := p
    · refine ((hk a).trans (Nat.pow_le_pow_left ?_ _)).trans
        (Nat.pow_le_pow_right (by omega) (by omega : k ≤ k + m))
      simp only [size_pair]; omega
    · refine ((hm ((b, t), a)).trans (Nat.pow_le_pow_left ?_ _)).trans
        (Nat.pow_le_pow_right (by omega) (by omega : m ≤ k + m))
      simp only [size_pair, size_cons]; omega
  refine .of_code (.case c d) (fun p => ?_) (((key _ _ c2 d2).add (.const 1)).mono fun p => ?_)
    ((key _ _ c3 d3).mono fun p => ?_) ((key _ _ hs hgs).mono fun p => ?_)
  · obtain ⟨_ | ⟨b, t⟩, a⟩ := p
    · exact c1 a
    · exact d1 ((b, t), a)
  · obtain ⟨_ | ⟨b, t⟩, a⟩ := p <;> exact le_rfl
  · obtain ⟨_ | ⟨b, t⟩, a⟩ := p <;> exact le_rfl
  · obtain ⟨_ | ⟨b, t⟩, a⟩ := p <;> exact le_rfl

/-- An option is written as a list. -/
theorem Poly.option_toList {o : α → Option β} (ho : Poly o) : Poly fun a => (o a).toList :=
  Poly.comp (g := fun o : Option β => o.toList) (.of_code .id (fun _ => rfl) (.const 1) (.const 0)
    PBdd.size) ho

theorem Poly.option_some {f : α → β} (hf : Poly f) : Poly fun a => some (f a) := by
  have h : Poly fun a => [f a] := hf.list_cons (.const [])
  have hs := h.pbdd_size
  obtain ⟨c, c1, c2, c3⟩ := h.code
  exact .of_code c c1 c2 c3 hs

/-! ### Members of a list -/

theorem size_add_two_le_of_mem {b : α} {l : List α} (h : b ∈ l) : size b + 2 ≤ size l := by
  induction l with
  | nil => simp at h
  | cons c l ih =>
    have := one_le_size l
    rw [size_cons]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h; omega

theorem size_le_of_mem {b : α} {l : List α} (h : b ∈ l) : size b ≤ size l := by
  have := size_add_two_le_of_mem h; omega

theorem two_mul_length_lt_size (l : List α) : 2 * l.length < size l := by
  induction l with
  | nil => simp
  | cons c l ih => have := one_le_size c; simp only [size_cons, List.length_cons]; omega

theorem length_lt_size (l : List α) : l.length < size l := by
  have := two_mul_length_lt_size l; omega

/-! ### Repeating a step -/

theorem foldr_max_le {l : List ℕ} {K : ℕ} (h : ∀ t ∈ l, t ≤ K) : l.foldr max 0 ≤ K := by
  induction l with
  | nil => simp
  | cons b l ih => exact max_le (h b (by simp)) (ih fun t ht => h t (by simp [ht]))

/-- A loop without parameters. -/
theorem Poly.iterate_aux {n : α → ℕ} {x : α → σ} {g : σ → σ} (hn : Poly n) (hx : Poly x)
    (hg : Poly g) {B : α → ℕ} (hB : PBdd B) (h : ∀ a i, i ≤ n a → size (g^[i] (x a)) ≤ B a) :
    Poly fun a => g^[n a] (x a) := by
  have hnb := hn.pbdd
  obtain ⟨c, c1, ⟨k, c2⟩, ⟨m, c3⟩⟩ := hg.code
  obtain ⟨d, d1, d2, d3⟩ := (hn.pair hx).code
  have ev : ∀ (s : σ) (i : ℕ), c.eval^[i] (enc s) = enc (g^[i] s) := fun s i => by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', ih, c1, Function.iterate_succ_apply']
  have hK := hB.add (.const 2)
  refine .of_code (.comp (.iter c) d) (fun a => ?_)
    (((d2.add (hnb.mul ((hK.pow k).add (.const 1)))).add (.const 2)).mono fun a => ?_)
    ((d3.max (hK.pow m)).mono fun a => ?_) (hB.mono fun a => h a _ le_rfl)
  · rw [Code.eval, d1]; exact ev _ _
  · rw [Code.cost, d1]
    change _ + (((List.range (n a)).map fun i => c.cost (c.eval^[i] (enc (x a))) + 1).sum + 1) + 1 ≤ _
    have : ((List.range (n a)).map fun i => c.cost (c.eval^[i] (enc (x a))) + 1).sum ≤
        n a * ((B a + 2) ^ k + 1) := by
      have := List.sum_le_length_nsmul
        ((List.range (n a)).map fun i => c.cost (c.eval^[i] (enc (x a))) + 1) ((B a + 2) ^ k + 1)
        (fun t ht => by
          obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ht
          rw [ev]
          exact Nat.succ_le_succ ((c2 _).trans (Nat.pow_le_pow_left
            (Nat.add_le_add_right (h a i (List.mem_range.1 hi).le) 2) _)))
      simpa using this
    omega
  · rw [Code.peak, d1]
    refine max_le_max le_rfl ?_
    change ((List.range (n a)).map fun i => c.peak (c.eval^[i] (enc (x a)))).foldr max 0 ≤ _
    refine foldr_max_le ?_
    intro t ht
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ht
    rw [ev]
    exact (c3 _).trans (Nat.pow_le_pow_left
      (Nat.add_le_add_right (h a i (List.mem_range.1 hi).le) 2) _)

/-- `n a` steps `g a`, from `x a`.  `B a` bounds the size of all states on the way. -/
theorem Poly.iterate {n : α → ℕ} {x : α → σ} {g : α → σ → σ} (hn : Poly n) (hx : Poly x)
    (hg : Poly fun p : α × σ => g p.1 p.2) {B : α → ℕ} (hB : PBdd B)
    (h : ∀ a i, i ≤ n a → size ((g a)^[i] (x a)) ≤ B a) : Poly fun a => (g a)^[n a] (x a) := by
  have key : ∀ a s i, (fun p : α × σ => (p.1, g p.1 p.2))^[i] (a, s) = (a, (g a)^[i] s) := by
    intro a s i
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
  have := Poly.iterate_aux (x := fun a => (a, x a)) hn (Poly.id.pair hx) (Poly.id.fst.pair hg)
    ((PBdd.size.add hB).add (.const 1)) (fun a i hi => by
      rw [key, size_pair]; have := h a i hi; omega)
  exact this.snd.of_eq fun a => by rw [key]

/-- The loop with an invariant `I a i s` of the state `s` after `i` steps. -/
theorem Poly.iterate_inv {n : α → ℕ} {x : α → σ} {g : α → σ → σ} (I : α → ℕ → σ → Prop) (hn : Poly n)
    (hx : Poly x) (hg : Poly fun p : α × σ => g p.1 p.2) {B : α → ℕ} (hB : PBdd B)
    (h0 : ∀ a, I a 0 (x a)) (h1 : ∀ a i s, i < n a → I a i s → I a (i + 1) (g a s))
    (h2 : ∀ a i s, i ≤ n a → I a i s → size s ≤ B a) : Poly fun a => (g a)^[n a] (x a) := by
  refine .iterate hn hx hg hB fun a i hi => h2 a i _ hi ?_
  induction i with
  | zero => exact h0 a
  | succ i ih => rw [Function.iterate_succ_apply']; exact h1 a i _ hi (ih (by omega))

/-- The loop, when one step adds at most `C a` to the size of the state. -/
theorem Poly.iterate_grow {n : α → ℕ} {x : α → σ} {g : α → σ → σ} (hn : Poly n) (hx : Poly x)
    (hg : Poly fun p : α × σ => g p.1 p.2) {C : α → ℕ} (hC : PBdd C)
    (h : ∀ a s, size (g a s) ≤ size s + C a) : Poly fun a => (g a)^[n a] (x a) := by
  refine .iterate_inv (fun a i s => size s ≤ size (x a) + i * C a) hn hx hg
    (hx.pbdd_size.add (hn.pbdd.mul hC)) (fun a => by simp) (fun a i s _ hs => ?_)
    fun a i s hi hs => hs.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _)
  have := h a s
  rw [Nat.succ_mul]; omega

/-! ### Running through a list -/

/-- A run through a list, without parameters. -/
theorem Poly.foldl_aux {l : α → List β} {x : α → σ} {g : σ → β → σ} (hl : Poly l) (hx : Poly x)
    (hg : Poly fun p : σ × β => g p.1 p.2) {B : α → ℕ} (hB : PBdd B)
    (h : ∀ a l', l' <+: l a → size (l'.foldl g (x a)) ≤ B a) :
    Poly fun a => (l a).foldl g (x a) := by
  have hlb := hl.pbdd_size
  obtain ⟨c, c1, ⟨k, c2⟩, ⟨m, c3⟩⟩ := hg.code
  obtain ⟨d, d1, d2, d3⟩ := (hl.pair hx).code
  have c1' : ∀ s b, c.eval (enc s, enc b) = enc (g s b) := fun s b => c1 (s, b)
  have hK := (hB.add hlb).add (.const 3)
  -- the two sums along the list
  have cost : ∀ (K : ℕ) (l : List β) (s : σ) (t : ℕ),
      (∀ l' b, l' ++ [b] <+: l → c.cost (enc (l'.foldl g s), enc b) ≤ K) →
      ((l.map enc).foldl (fun (s : _ × ℕ) b => (c.eval (s.1, b), s.2 + c.cost (s.1, b) + 1))
        (enc s, t)).2 ≤ t + l.length * (K + 1) := by
    intro K l
    induction l with
    | nil => intro s t _; simp
    | cons b l ih =>
      intro s t hs
      rw [List.map_cons, List.foldl_cons, c1']
      refine (ih _ _ fun l' b' h' => ?_).trans ?_
      · exact hs (b :: l') b' (by simpa using h')
      · have : c.cost (enc s, enc b) ≤ K := hs [] b (by simp)
        rw [List.length_cons, Nat.succ_mul]
        dsimp only
        omega
  have peak : ∀ (K : ℕ) (l : List β) (s : σ) (t : ℕ), t ≤ K →
      (∀ l' b, l' ++ [b] <+: l → c.peak (enc (l'.foldl g s), enc b) ≤ K) →
      ((l.map enc).foldl (fun (s : _ × ℕ) b => (c.eval (s.1, b), max s.2 (c.peak (s.1, b))))
        (enc s, t)).2 ≤ K := by
    intro K l
    induction l with
    | nil => intro s t ht _; simpa using ht
    | cons b l ih =>
      intro s t ht hs
      rw [List.map_cons, List.foldl_cons, c1']
      refine ih _ _ (max_le ht (hs [] b (by simp))) fun l' b' h' => ?_
      exact hs (b :: l') b' (by simpa using h')
  have small : ∀ a l' b, l' ++ [b] <+: l a →
      size (l'.foldl g (x a), b) + 2 ≤ B a + size (l a) + 3 := fun a l' b h' => by
    have h1 := h a l' ((List.prefix_append _ _).trans h')
    have h2 := size_le_of_mem (h'.subset (by simp : b ∈ l' ++ [b]))
    simp only [size_pair]; omega
  refine .of_code (.comp (.fold c) d) (fun a => ?_)
    (((d2.add (hlb.mul ((hK.pow k).add (.const 1)))).add (.const 2)).mono fun a => ?_)
    ((d3.max (hK.pow m)).mono fun a => ?_) (hB.mono fun a => h a _ (List.prefix_refl _))
  · rw [Code.eval, d1]
    change ((l a).map enc).foldl (fun s b => c.eval (s, b)) (enc (x a)) = _
    generalize x a = s
    induction l a generalizing s with
    | nil => rfl
    | cons b l ih => rw [List.map_cons, List.foldl_cons, List.foldl_cons, c1', ih]
  · rw [Code.cost, d1]
    have h1 := cost ((B a + size (l a) + 3) ^ k) (l a) (x a) 0 fun l' b h' =>
      (c2 (l'.foldl g (x a), b)).trans (Nat.pow_le_pow_left (small a l' b h') _)
    have h2 := Nat.mul_le_mul_right ((B a + size (l a) + 3) ^ k + 1) (length_lt_size (l a)).le
    change _ + ((((l a).map enc).foldl (fun (s : _ × ℕ) b =>
      (c.eval (s.1, b), s.2 + c.cost (s.1, b) + 1)) (enc (x a), 0)).2 + 1) + 1 ≤ _
    omega
  · rw [Code.peak, d1]
    exact max_le_max le_rfl (peak _ (l a) (x a) 0 (Nat.zero_le _) fun l' b h' =>
      (c3 (l'.foldl g (x a), b)).trans (Nat.pow_le_pow_left (small a l' b h') _))

/-- A run through the list `l a`, from `x a`.  `B a` bounds the size of all states on the way. -/
theorem Poly.foldl {l : α → List β} {x : α → σ} {g : α → σ → β → σ} (hl : Poly l) (hx : Poly x)
    (hg : Poly fun p : α × σ × β => g p.1 p.2.1 p.2.2) {B : α → ℕ} (hB : PBdd B)
    (h : ∀ a l', l' <+: l a → size (l'.foldl (g a) (x a)) ≤ B a) :
    Poly fun a => (l a).foldl (g a) (x a) := by
  have key : ∀ a s (l : List β),
      l.foldl (fun (p : α × σ) b => (p.1, g p.1 p.2 b)) (a, s) = (a, l.foldl (g a) s) := by
    intro a s l
    induction l generalizing s with
    | nil => rfl
    | cons b l ih => rw [List.foldl_cons, List.foldl_cons, ih]
  have hg' : Poly fun p : (α × σ) × β => (p.1.1, g p.1.1 p.1.2 p.2) :=
    Poly.id.fst.fst.pair (hg.comp (Poly.id.fst.fst.pair (Poly.id.fst.snd.pair Poly.id.snd)))
  have := Poly.foldl_aux (x := fun a => (a, x a)) (g := fun (p : α × σ) b => (p.1, g p.1 p.2 b))
    hl (Poly.id.pair hx) hg' ((PBdd.size.add hB).add (.const 1)) (fun a l' hl' => by
      rw [key, size_pair]; have := h a l' hl'; omega)
  exact this.snd.of_eq fun a => by rw [key]

/-- The run with an invariant `I a s` of the state `s`. -/
theorem Poly.foldl_inv {l : α → List β} {x : α → σ} {g : α → σ → β → σ} (I : α → σ → Prop)
    (hl : Poly l) (hx : Poly x) (hg : Poly fun p : α × σ × β => g p.1 p.2.1 p.2.2) {B : α → ℕ}
    (hB : PBdd B) (h0 : ∀ a, I a (x a)) (h1 : ∀ a s b, b ∈ l a → I a s → I a (g a s b))
    (h2 : ∀ a s, I a s → size s ≤ B a) : Poly fun a => (l a).foldl (g a) (x a) := by
  refine .foldl hl hx hg hB fun a l' hl' => h2 a _ ?_
  have : ∀ (l' : List β) (s : σ), (∀ b ∈ l', b ∈ l a) → I a s → I a (l'.foldl (g a) s) := by
    intro l'
    induction l' with
    | nil => intro s _ hs; exact hs
    | cons b l' ih =>
      intro s hb hs
      exact ih _ (fun c hc => hb c (by simp [hc])) (h1 a s b (hb b (by simp)) hs)
  exact this l' _ (fun b hb => hl'.subset hb) (h0 a)

/-- The run, when the step with `b` adds at most `C a b` to the size of the state. -/
theorem Poly.foldl_grow {l : α → List β} {x : α → σ} {g : α → σ → β → σ} (hl : Poly l) (hx : Poly x)
    (hg : Poly fun p : α × σ × β => g p.1 p.2.1 p.2.2) {C : α → β → ℕ}
    (hC : PBdd fun p : α × β => C p.1 p.2)
    (h : ∀ a s b, b ∈ l a → size (g a s b) ≤ size s + C a b) :
    Poly fun a => (l a).foldl (g a) (x a) := by
  obtain ⟨D, hD, hD'⟩ := hC.exists_bound hl.pbdd_size
  refine .foldl hl hx hg (hx.pbdd_size.add (hl.pbdd_size.mul hD)) fun a l' hl' => ?_
  have : ∀ (l' : List β) (s : σ), (∀ b ∈ l', b ∈ l a) →
      size (l'.foldl (g a) s) ≤ size s + l'.length * D a := by
    intro l'
    induction l' with
    | nil => intro s _; simp
    | cons b l' ih =>
      intro s hb
      have h1 := ih (g a s b) (fun c hc => hb c (by simp [hc]))
      have h2 := h a s b (hb b (by simp))
      have h3 := hD' a b (size_le_of_mem (hb b (by simp)))
      rw [List.foldl_cons, List.length_cons, Nat.succ_mul]
      omega
  refine (this l' _ fun b hb => hl'.subset hb).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ ?_) _)
  exact hl'.length_le.trans (length_lt_size _).le

end Algorithm
