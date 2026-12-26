module

public import Algorithm.PolyLemmas1

/-!
# Tools for `Poly`, part 2: numbers, `Bool`, options, and the first operations on lists

Not needed to read the final theorem.  All lemmas are about functions of a context `a : α` and are
tagged for the tactic `fun_prop`.
-/

@[expose] public section

namespace Algorithm

variable {α β γ δ σ : Type} [Enc α] [Enc β] [Enc γ] [Enc δ] [Enc σ]

attribute [fun_prop] Poly
attribute [fun_prop] Poly.id Poly.const Poly.comp Poly.pair Poly.fst Poly.snd Poly.nat_add
  Poly.nat_sub Poly.list_cons Poly.option_some Poly.option_toList Poly.cond

/-! ### `Bool` and decisions -/

@[fun_prop]
theorem Poly.ite {p : α → Prop} [∀ a, Decidable (p a)] {f g : α → β}
    (hp : Poly fun a => decide (p a)) (hf : Poly f) (hg : Poly g) :
    Poly fun a => if p a then f a else g a :=
  (hp.cond hf hg).of_eq fun a => by by_cases h : p a <;> simp [h]

/-- `if b a then … else …` for a `Bool`. -/
@[fun_prop]
theorem Poly.ite_bool {b : α → Bool} {f g : α → β} (hb : Poly b) (hf : Poly f) (hg : Poly g) :
    Poly fun a => if b a = true then f a else g a :=
  (hb.cond hf hg).of_eq fun a => by cases b a <;> simp

@[fun_prop]
theorem Poly.bool_casesOn {b : α → Bool} {f g : α → β} (hb : Poly b) (hf : Poly f) (hg : Poly g) :
    Poly fun a => (Bool.casesOn (b a) (f a) (g a) : β) :=
  (hb.cond hg hf).of_eq fun a => by cases b a <;> rfl

@[fun_prop]
theorem Poly.bool_and {f g : α → Bool} (hf : Poly f) (hg : Poly g) : Poly fun a => f a && g a :=
  (hf.cond hg (.const false)).of_eq fun a => by cases f a <;> rfl

@[fun_prop]
theorem Poly.bool_or {f g : α → Bool} (hf : Poly f) (hg : Poly g) : Poly fun a => f a || g a :=
  (hf.cond (.const true) hg).of_eq fun a => by cases f a <;> rfl

@[fun_prop]
theorem Poly.bool_not {f : α → Bool} (hf : Poly f) : Poly fun a => !f a :=
  (hf.cond (.const false) (.const true)).of_eq fun a => by cases f a <;> rfl

@[fun_prop]
theorem Poly.bool_xor {f g : α → Bool} (hf : Poly f) (hg : Poly g) : Poly fun a => f a ^^ g a :=
  (hf.cond hg.bool_not hg).of_eq fun a => by cases f a <;> cases g a <;> rfl

@[fun_prop]
theorem Poly.bool_toNat {f : α → Bool} (hf : Poly f) : Poly fun a => (f a).toNat :=
  (hf.cond (.const 1) (.const 0)).of_eq fun a => by cases f a <;> rfl

-- not tagged: `fun_prop` would apply it again and again; `Poly.decide_eq` of part 3 is used instead
theorem Poly.decide_eq_true {b : α → Bool} [∀ a, Decidable (b a = true)] (hb : Poly b) :
    Poly fun a => decide (b a = true) :=
  hb.of_eq fun a => by rw [Bool.eq_iff_iff]; simp

theorem Poly.decide_eq_false {b : α → Bool} [∀ a, Decidable (b a = false)] (hb : Poly b) :
    Poly fun a => decide (b a = false) :=
  hb.bool_not.of_eq fun a => by rw [Bool.eq_iff_iff]; simp

@[fun_prop]
theorem Poly.decide_not {p : α → Prop} [∀ a, Decidable (p a)] [∀ a, Decidable (¬p a)]
    (hp : Poly fun a => decide (p a)) : Poly fun a => decide (¬p a) :=
  hp.bool_not.of_eq fun a => by by_cases h : p a <;> simp [h]

@[fun_prop]
theorem Poly.decide_and {p q : α → Prop} [∀ a, Decidable (p a)] [∀ a, Decidable (q a)]
    [∀ a, Decidable (p a ∧ q a)] (hp : Poly fun a => decide (p a))
    (hq : Poly fun a => decide (q a)) : Poly fun a => decide (p a ∧ q a) :=
  (hp.bool_and hq).of_eq fun a => by by_cases h : p a <;> simp [h]

@[fun_prop]
theorem Poly.decide_or {p q : α → Prop} [∀ a, Decidable (p a)] [∀ a, Decidable (q a)]
    [∀ a, Decidable (p a ∨ q a)] (hp : Poly fun a => decide (p a))
    (hq : Poly fun a => decide (q a)) : Poly fun a => decide (p a ∨ q a) :=
  (hp.bool_or hq).of_eq fun a => by by_cases h : p a <;> simp [h]

@[fun_prop]
theorem Poly.decide_imp {p q : α → Prop} [∀ a, Decidable (p a)] [∀ a, Decidable (q a)]
    [∀ a, Decidable (p a → q a)] (hp : Poly fun a => decide (p a))
    (hq : Poly fun a => decide (q a)) : Poly fun a => decide (p a → q a) :=
  (hp.bool_not.bool_or hq).of_eq fun a => by by_cases h : p a <;> simp [h]

@[fun_prop]
theorem Poly.decide_iff {p q : α → Prop} [∀ a, Decidable (p a)] [∀ a, Decidable (q a)]
    [∀ a, Decidable (p a ↔ q a)] (hp : Poly fun a => decide (p a))
    (hq : Poly fun a => decide (q a)) : Poly fun a => decide (p a ↔ q a) :=
  (hp.cond hq hq.bool_not).of_eq fun a => by by_cases h : p a <;> simp [h]

/-! ### Numbers -/

section Nat

variable {f g : α → ℕ}

@[fun_prop]
theorem Poly.decide_lt [∀ a, Decidable (f a < g a)] (hf : Poly f) (hg : Poly g) :
    Poly fun a => decide (f a < g a) :=
  (hf.decide_lt_aux hg).of_eq fun a => by simp

@[fun_prop]
theorem Poly.decide_le [∀ a, Decidable (f a ≤ g a)] (hf : Poly f) (hg : Poly g) :
    Poly fun a => decide (f a ≤ g a) :=
  (hg.decide_lt_aux hf).bool_not.of_eq fun a => by rw [Bool.eq_iff_iff]; simp

@[fun_prop]
theorem Poly.decide_gt [∀ a, Decidable (f a > g a)] (hf : Poly f) (hg : Poly g) :
    Poly fun a => decide (f a > g a) :=
  (hg.decide_lt_aux hf).of_eq fun a => by simp

@[fun_prop]
theorem Poly.decide_ge [∀ a, Decidable (f a ≥ g a)] (hf : Poly f) (hg : Poly g) :
    Poly fun a => decide (f a ≥ g a) :=
  (hf.decide_lt_aux hg).bool_not.of_eq fun a => by rw [Bool.eq_iff_iff]; simp

theorem Poly.nat_decide_eq (hf : Poly f) (hg : Poly g) : Poly fun a => decide (f a = g a) :=
  ((hf.decide_lt_aux hg).bool_or (hg.decide_lt_aux hf)).bool_not.of_eq fun a => by
    by_cases h : f a = g a
    · simp [h]
    · rcases Nat.lt_or_gt_of_ne h with h' | h' <;> simp [h, h']

@[fun_prop]
theorem Poly.nat_succ (hf : Poly f) : Poly fun a => (f a).succ := hf.nat_add (.const 1)

@[fun_prop]
theorem Poly.nat_pred (hf : Poly f) : Poly fun a => (f a).pred := hf.nat_sub (.const 1)

@[fun_prop]
theorem Poly.nat_max (hf : Poly f) (hg : Poly g) : Poly fun a => max (f a) (g a) :=
  (Poly.ite (hf.decide_lt hg) hg hf).of_eq fun a => by split <;> omega

@[fun_prop]
theorem Poly.nat_min (hf : Poly f) (hg : Poly g) : Poly fun a => min (f a) (g a) :=
  (Poly.ite (hf.decide_lt hg) hf hg).of_eq fun a => by split <;> omega

@[fun_prop]
theorem Poly.nat_mul (hf : Poly f) (hg : Poly g) : Poly fun a => f a * g a := by
  have : Poly fun a => (fun s => s + f a)^[g a] 0 :=
    .iterate_grow (g := fun a s => s + f a) hg (.const 0) (by fun_prop) hf.pbdd fun a s => by
      simp only [size_nat]; omega
  refine this.of_eq fun a => ?_
  generalize g a = n
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, Nat.mul_succ]

/-- A power with a constant exponent. -/
@[fun_prop]
theorem Poly.nat_pow (hf : Poly f) (n : ℕ) : Poly fun a => f a ^ n := by
  induction n with
  | zero => exact .const 1
  | succ n ih => exact (ih.nat_mul hf).of_eq fun a => (pow_succ _ _).symm

/-- The two cases of a number. -/
@[fun_prop]
theorem Poly.nat_casesOn {u : α → β} {v : α → ℕ → β} (hf : Poly f) (hu : Poly u)
    (hv : Poly fun p : α × ℕ => v p.1 p.2) :
    Poly fun a => (Nat.casesOn (f a) (u a) (v a) : β) := by
  have : Poly fun a => if f a < 1 then u a else v a (f a - 1) := by fun_prop
  exact this.of_eq fun a => by cases f a <;> simp

end Nat

/-- An element of `Fin n` is written as a number. -/
@[fun_prop]
theorem Poly.fin_val {n : ℕ} {i : α → Fin n} (hi : Poly i) : Poly fun a => (i a).1 :=
  Poly.comp (g := fun i : Fin n => i.1) (.of_code .id (fun _ => rfl) (.const 1) (.const 0)
    PBdd.size) hi

theorem Poly.fin_mk {n : ℕ} {f : α → ℕ} (hf : Poly f) (h : ∀ a, f a < n) :
    Poly fun a => (⟨f a, h a⟩ : Fin n) := by
  have hs := hf.pbdd_size
  obtain ⟨c, c1, c2, c3⟩ := hf.code
  exact .of_code c c1 c2 c3 hs

/-! ### Pairs -/

@[fun_prop]
theorem Poly.prod_swap {f : α → β × γ} (hf : Poly f) : Poly fun a => (f a).swap :=
  hf.snd.pair hf.fst

@[fun_prop]
theorem Poly.prod_map {f : α → β → σ} {g : α → γ → δ} {x : α → β × γ}
    (hf : Poly fun p : α × β => f p.1 p.2) (hg : Poly fun p : α × γ => g p.1 p.2) (hx : Poly x) :
    Poly fun a => Prod.map (f a) (g a) (x a) :=
  (by fun_prop : Poly fun a => (f a (x a).1, g a (x a).2)).of_eq fun _ => rfl

/-! ### Options -/

/-- The two cases of an option. -/
@[fun_prop]
theorem Poly.option_casesOn {o : α → Option β} {f : α → γ} {g : α → β → γ} (ho : Poly o)
    (hf : Poly f) (hg : Poly fun p : α × β => g p.1 p.2) :
    Poly fun a => (Option.casesOn (o a) (f a) (g a) : γ) :=
  (Poly.list_casesOn (g := fun a b _ => g a b) ho.option_toList hf (by fun_prop)).of_eq fun a => by
    cases o a <;> rfl

@[fun_prop]
theorem Poly.option_elim {o : α → Option β} {f : α → γ} {g : α → β → γ} (ho : Poly o)
    (hf : Poly f) (hg : Poly fun p : α × β => g p.1 p.2) :
    Poly fun a => (o a).elim (f a) (g a) :=
  (ho.option_casesOn hf hg).of_eq fun a => by cases o a <;> rfl

@[fun_prop]
theorem Poly.option_getD {o : α → Option β} {d : α → β} (ho : Poly o) (hd : Poly d) :
    Poly fun a => (o a).getD (d a) :=
  (ho.option_casesOn (g := fun _ b => b) hd (by fun_prop)).of_eq fun a => by cases o a <;> rfl

@[fun_prop]
theorem Poly.option_isSome {o : α → Option β} (ho : Poly o) : Poly fun a => (o a).isSome :=
  (ho.option_casesOn (g := fun _ _ => true) (.const false) (by fun_prop)).of_eq fun a => by
    cases o a <;> rfl

@[fun_prop]
theorem Poly.option_isNone {o : α → Option β} (ho : Poly o) : Poly fun a => (o a).isNone :=
  ho.option_isSome.bool_not.of_eq fun a => by cases o a <;> rfl

@[fun_prop]
theorem Poly.option_map {o : α → Option β} {g : α → β → γ} (hg : Poly fun p : α × β => g p.1 p.2)
    (ho : Poly o) : Poly fun a => (o a).map (g a) :=
  (ho.option_casesOn (g := fun a b => some (g a b)) (.const none) (by fun_prop)).of_eq fun a => by
    cases o a <;> rfl

@[fun_prop]
theorem Poly.option_bind {o : α → Option β} {g : α → β → Option γ} (ho : Poly o)
    (hg : Poly fun p : α × β => g p.1 p.2) : Poly fun a => (o a).bind (g a) :=
  (ho.option_casesOn (.const none) hg).of_eq fun a => by cases o a <;> rfl

@[fun_prop]
theorem Poly.option_filter {o : α → Option β} {p : α → β → Bool}
    (hp : Poly fun q : α × β => p q.1 q.2) (ho : Poly o) : Poly fun a => (o a).filter (p a) :=
  (ho.option_bind (g := fun a b => if p a b then some b else none) (by fun_prop)).of_eq fun a => by
    cases o a <;> rfl

@[fun_prop]
theorem Poly.option_or {o o' : α → Option β} (ho : Poly o) (ho' : Poly o') :
    Poly fun a => (o a).or (o' a) :=
  (ho.option_casesOn (g := fun _ b => some b) ho' (by fun_prop)).of_eq fun a => by
    cases o a <;> rfl

/-! The same in the notation of monads. -/

@[fun_prop]
theorem Poly.option_bind' {o : α → Option β} {g : α → β → Option γ} (ho : Poly o)
    (hg : Poly fun p : α × β => g p.1 p.2) : Poly fun a => o a >>= g a := ho.option_bind hg

@[fun_prop]
theorem Poly.option_map' {o : α → Option β} {g : α → β → γ} (hg : Poly fun p : α × β => g p.1 p.2)
    (ho : Poly o) : Poly fun a => g a <$> o a := hg.option_map ho

@[fun_prop]
theorem Poly.option_pure {f : α → β} (hf : Poly f) : Poly fun a => (pure (f a) : Option β) :=
  hf.option_some

@[fun_prop]
theorem Poly.option_orElse {o o' : α → Option β} (ho : Poly o) (ho' : Poly o') :
    Poly fun a => (o a <|> o' a) :=
  (ho.option_or ho').of_eq fun a => by cases o a <;> rfl

/-! ### Lists: turning, joining, and `flatMap` -/

attribute [fun_prop] Poly.list_casesOn

theorem size_append (l m : List α) : size (l ++ m) + 1 = size l + size m := by
  simp only [size_list, List.map_append, List.sum_append]; omega

theorem size_append_le (l m : List α) : size (l ++ m) ≤ size l + size m := by
  have := size_append l m; omega

theorem _root_.List.Perm.size_eq {l m : List α} (h : l.Perm m) : size l = size m := by
  rw [size_list, size_list, (h.map _).sum_eq]

@[simp] theorem size_reverse (l : List α) : size l.reverse = size l := l.reverse_perm.size_eq

theorem _root_.List.Sublist.size_le {l m : List α} (h : l.Sublist m) : size l ≤ size m := by
  induction h with
  | slnil => exact le_rfl
  | cons b _ ih => rw [size_cons]; omega
  | cons_cons b _ ih => rw [size_cons, size_cons]; omega

@[fun_prop]
theorem Poly.list_reverse {l : α → List β} (hl : Poly l) : Poly fun a => (l a).reverse := by
  have : Poly fun a => (l a).foldl (fun s b => b :: s) [] :=
    .foldl_grow (g := fun _ s b => b :: s) (C := fun _ b => size b + 1) hl (.const []) (by fun_prop)
      (Poly.id.snd.pbdd_size.add (.const 1)) fun a s b _ => by simp only [size_cons]; omega
  refine this.of_eq fun a => ?_
  have h : ∀ (l t : List β), l.foldl (fun s b => b :: s) t = l.reverse ++ t := by
    intro l
    induction l with
    | nil => simp
    | cons b l ih => intro t; simp [ih]
  simp [h]

/-- A run from the right.  `B a` bounds the size of all states on the way. -/
theorem Poly.foldr {l : α → List β} {x : α → σ} {g : α → β → σ → σ} (hl : Poly l) (hx : Poly x)
    (hg : Poly fun p : α × β × σ => g p.1 p.2.1 p.2.2) {B : α → ℕ} (hB : PBdd B)
    (h : ∀ a l', l' <:+ l a → size (l'.foldr (g a) (x a)) ≤ B a) :
    Poly fun a => (l a).foldr (g a) (x a) :=
  (Poly.foldl (g := fun a s b => g a b s) hl.list_reverse hx (by fun_prop) hB fun a l' hl' => by
    have h1 : l'.reverse <:+ l a := by
      rw [← List.reverse_prefix, List.reverse_reverse]; exact hl'
    have h2 := h a _ h1
    rwa [List.foldr_reverse] at h2).of_eq fun a => by rw [List.foldl_reverse]

/-- The run from the right with an invariant `I a s` of the state `s`. -/
theorem Poly.foldr_inv {l : α → List β} {x : α → σ} {g : α → β → σ → σ} (I : α → σ → Prop)
    (hl : Poly l) (hx : Poly x) (hg : Poly fun p : α × β × σ => g p.1 p.2.1 p.2.2) {B : α → ℕ}
    (hB : PBdd B) (h0 : ∀ a, I a (x a)) (h1 : ∀ a s b, b ∈ l a → I a s → I a (g a b s))
    (h2 : ∀ a s, I a s → size s ≤ B a) : Poly fun a => (l a).foldr (g a) (x a) :=
  (Poly.foldl_inv (g := fun a s b => g a b s) I hl.list_reverse hx (by fun_prop) hB h0
    (fun a s b hb => h1 a s b (List.mem_reverse.1 hb)) h2).of_eq fun a => by rw [List.foldl_reverse]

/-- The run from the right, when the step with `b` adds at most `C a b` to the size. -/
theorem Poly.foldr_grow {l : α → List β} {x : α → σ} {g : α → β → σ → σ} (hl : Poly l) (hx : Poly x)
    (hg : Poly fun p : α × β × σ => g p.1 p.2.1 p.2.2) {C : α → β → ℕ}
    (hC : PBdd fun p : α × β => C p.1 p.2)
    (h : ∀ a s b, b ∈ l a → size (g a b s) ≤ size s + C a b) :
    Poly fun a => (l a).foldr (g a) (x a) :=
  (Poly.foldl_grow (g := fun a s b => g a b s) hl.list_reverse hx (by fun_prop) hC
    fun a s b hb => h a s b (List.mem_reverse.1 hb)).of_eq fun a => by rw [List.foldl_reverse]

@[fun_prop]
theorem Poly.list_append {l m : α → List β} (hl : Poly l) (hm : Poly m) :
    Poly fun a => l a ++ m a := by
  have : Poly fun a => (l a).foldr (fun b s => b :: s) (m a) :=
    .foldr_grow (g := fun _ b s => b :: s) (C := fun _ b => size b + 1) hl hm (by fun_prop)
      (Poly.id.snd.pbdd_size.add (.const 1)) fun a s b _ => by simp only [size_cons]; omega
  exact this.of_eq fun a => by simp

@[fun_prop]
theorem Poly.list_flatMap {f : α → β → List γ} {l : α → List β}
    (hf : Poly fun p : α × β => f p.1 p.2) (hl : Poly l) : Poly fun a => (l a).flatMap (f a) := by
  have : Poly fun a => (l a).foldr (fun b s => f a b ++ s) [] :=
    .foldr_grow (g := fun a b s => f a b ++ s) (C := fun a b => size (f a b)) hl (.const []) (by fun_prop) hf.pbdd_size
      fun a s b _ => by have := size_append_le (f a b) s; omega
  refine this.of_eq fun a => ?_
  induction l a with
  | nil => rfl
  | cons b l ih => rw [List.foldr_cons, ih, List.flatMap_cons]

@[fun_prop]
theorem Poly.list_flatten {l : α → List (List β)} (hl : Poly l) : Poly fun a => (l a).flatten :=
  (Poly.list_flatMap (f := fun _ m => m) (by fun_prop) hl).of_eq fun a => by simp

@[fun_prop]
theorem Poly.list_map {f : α → β → γ} {l : α → List β} (hf : Poly fun p : α × β => f p.1 p.2)
    (hl : Poly l) : Poly fun a => (l a).map (f a) :=
  (Poly.list_flatMap (f := fun a b => [f a b]) (by fun_prop) hl).of_eq fun a =>
    List.map_eq_flatMap.symm

@[fun_prop]
theorem Poly.list_filterMap {f : α → β → Option γ} {l : α → List β}
    (hf : Poly fun p : α × β => f p.1 p.2) (hl : Poly l) : Poly fun a => (l a).filterMap (f a) :=
  (Poly.list_flatMap (f := fun a b => (f a b).toList) (by fun_prop) hl).of_eq fun a =>
    (List.filterMap_eq_flatMap_toList _ _).symm

@[fun_prop]
theorem Poly.list_filter {f : α → β → Bool} {l : α → List β} (hf : Poly fun p : α × β => f p.1 p.2)
    (hl : Poly l) : Poly fun a => (l a).filter (f a) := by
  refine (Poly.list_flatMap (f := fun a b => if f a b then [b] else []) (by fun_prop) hl).of_eq
    fun a => ?_
  induction l a with
  | nil => rfl
  | cons b l ih => rw [List.flatMap_cons, ih, List.filter_cons]; split <;> simp

/-! ### Lists: numbers from lists -/

@[fun_prop]
theorem Poly.list_length {l : α → List β} (hl : Poly l) : Poly fun a => (l a).length := by
  have : Poly fun a => (l a).foldr (fun _ s => s + 1) 0 :=
    .foldr_grow (g := fun _ _ s => s + 1) (C := fun _ _ => 1) hl (.const 0) (by fun_prop)
      (.const 1) fun a s b _ => by simp only [size_nat]; omega
  refine this.of_eq fun a => ?_
  induction l a with
  | nil => rfl
  | cons b l ih => rw [List.foldr_cons, ih, List.length_cons]

@[fun_prop]
theorem Poly.list_sum {l : α → List ℕ} (hl : Poly l) : Poly fun a => (l a).sum := by
  have : Poly fun a => (l a).foldr (fun b s => b + s) 0 :=
    .foldr_grow (g := fun _ b s => b + s) (C := fun _ b => b) hl (.const 0) (by fun_prop)
      Poly.id.snd.pbdd fun a s b _ => by simp only [size_nat]; omega
  exact this.of_eq fun a => rfl

/-- The largest number of a list, 0 for the empty list. -/
@[fun_prop]
theorem Poly.list_foldr_max {l : α → List ℕ} {x : α → ℕ} (hl : Poly l) (hx : Poly x) :
    Poly fun a => (l a).foldr max (x a) :=
  .foldr_grow (g := fun _ b s => max b s) (C := fun _ b => b) hl hx (by fun_prop)
    Poly.id.snd.pbdd fun a s b _ => by simp only [size_nat]; omega

@[fun_prop]
theorem Poly.list_foldl_max {l : α → List ℕ} {x : α → ℕ} (hl : Poly l) (hx : Poly x) :
    Poly fun a => (l a).foldl max (x a) :=
  .foldl_grow (g := fun _ s b => max s b) (C := fun _ b => b) hl hx (by fun_prop)
    Poly.id.snd.pbdd fun a s b _ => by simp only [size_nat]; omega

@[fun_prop]
theorem Poly.list_max? {l : α → List ℕ} (hl : Poly l) : Poly fun a => (l a).max? :=
  (Poly.list_casesOn (g := fun _ b t => some (t.foldl max b)) hl (.const none)
    (by fun_prop)).of_eq fun a => by cases l a <;> rfl

@[fun_prop]
theorem Poly.list_min? {l : α → List ℕ} (hl : Poly l) : Poly fun a => (l a).min? := by
  have : Poly fun p : ℕ × List ℕ => p.2.foldl min p.1 :=
    .foldl_grow (g := fun _ s b => min s b) (C := fun _ _ => 0) Poly.id.snd Poly.id.fst
      (by fun_prop) (.const 0) fun a s b _ => by simp only [size_nat]; omega
  exact (Poly.list_casesOn (g := fun _ b t => some (t.foldl min b)) hl (.const none)
    (by fun_prop)).of_eq fun a => by cases l a <;> rfl

@[fun_prop]
theorem Poly.list_countP {f : α → β → Bool} {l : α → List β} (hf : Poly fun p : α × β => f p.1 p.2)
    (hl : Poly l) : Poly fun a => (l a).countP (f a) :=
  (by fun_prop : Poly fun a => ((l a).filter (f a)).length).of_eq fun a =>
    List.countP_eq_length_filter.symm

@[fun_prop]
theorem Poly.list_any {f : α → β → Bool} {l : α → List β} (hf : Poly fun p : α × β => f p.1 p.2)
    (hl : Poly l) : Poly fun a => (l a).any (f a) :=
  (by fun_prop : Poly fun a => decide (0 < (l a).countP (f a))).of_eq fun a => by
    rw [Bool.eq_iff_iff]; simp [List.countP_pos_iff]

@[fun_prop]
theorem Poly.list_all {f : α → β → Bool} {l : α → List β} (hf : Poly fun p : α × β => f p.1 p.2)
    (hl : Poly l) : Poly fun a => (l a).all (f a) :=
  (by fun_prop : Poly fun a => !(l a).any fun b => !f a b).of_eq fun a => by
    rw [Bool.eq_iff_iff]; simp

end Algorithm
