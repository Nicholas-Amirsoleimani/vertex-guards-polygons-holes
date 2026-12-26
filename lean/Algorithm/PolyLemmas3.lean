module

public import Algorithm.PolyLemmas2

/-!
# Tools for `Poly`, part 3: positions in lists, ranges, equality, bounded quantifiers, division

Not needed to read the final theorem.
-/

@[expose] public section

namespace Algorithm

variable {α β γ δ σ : Type} [Enc α] [Enc β] [Enc γ] [Enc δ] [Enc σ]

/-! ### Ends of a list -/

@[fun_prop]
theorem Poly.list_head? {l : α → List β} (hl : Poly l) : Poly fun a => (l a).head? :=
  (Poly.list_casesOn (g := fun _ b _ => some b) hl (.const none) (by fun_prop)).of_eq fun a => by
    cases l a <;> rfl

@[fun_prop]
theorem Poly.list_headD {l : α → List β} {d : α → β} (hl : Poly l) (hd : Poly d) :
    Poly fun a => (l a).headD (d a) :=
  (Poly.list_casesOn (g := fun _ b _ => b) hl hd (by fun_prop)).of_eq fun a => by
    cases l a <;> rfl

@[fun_prop]
theorem Poly.list_tail {l : α → List β} (hl : Poly l) : Poly fun a => (l a).tail :=
  (Poly.list_casesOn (g := fun _ _ t => t) hl (.const []) (by fun_prop)).of_eq fun a => by
    cases l a <;> rfl

@[fun_prop]
theorem Poly.list_isEmpty {l : α → List β} (hl : Poly l) : Poly fun a => (l a).isEmpty :=
  (Poly.list_casesOn (g := fun _ _ _ => false) hl (.const true) (by fun_prop)).of_eq fun a => by
    cases l a <;> rfl

@[fun_prop]
theorem Poly.list_getLast? {l : α → List β} (hl : Poly l) : Poly fun a => (l a).getLast? :=
  hl.list_reverse.list_head?.of_eq fun a => List.head?_reverse

@[fun_prop]
theorem Poly.list_getLastD {l : α → List β} {d : α → β} (hl : Poly l) (hd : Poly d) :
    Poly fun a => (l a).getLastD (d a) :=
  (hl.list_getLast?.option_getD hd).of_eq fun a => List.getLastD_eq_getLast?.symm

@[fun_prop]
theorem Poly.list_dropLast {l : α → List β} (hl : Poly l) : Poly fun a => (l a).dropLast :=
  hl.list_reverse.list_tail.list_reverse.of_eq fun a => by simp

/-! ### Positions -/

theorem size_tail_le (l : List α) : size l.tail ≤ size l := l.tail_sublist.size_le

@[fun_prop]
theorem Poly.list_drop {l : α → List β} {i : α → ℕ} (hi : Poly i) (hl : Poly l) :
    Poly fun a => (l a).drop (i a) :=
  (Poly.iterate_grow (g := fun _ s => s.tail) (C := fun _ => 0) hi hl (by fun_prop) (.const 0)
    fun a s => size_tail_le s).of_eq fun a => List.tail_iterate _ _

@[fun_prop]
theorem Poly.list_take {l : α → List β} {i : α → ℕ} (hi : Poly i) (hl : Poly l) :
    Poly fun a => (l a).take (i a) :=
  (by fun_prop : Poly fun a => ((l a).reverse.drop ((l a).length - i a)).reverse).of_eq fun a => by
    rw [← List.reverse_take, List.reverse_reverse]

@[fun_prop]
theorem Poly.list_getElem? {l : α → List β} {i : α → ℕ} (hl : Poly l) (hi : Poly i) :
    Poly fun a => (l a)[i a]? :=
  (hi.list_drop hl).list_head?.of_eq fun a => List.head?_drop

@[fun_prop]
theorem Poly.list_getD {l : α → List β} {i : α → ℕ} {d : α → β} (hl : Poly l) (hi : Poly i)
    (hd : Poly d) : Poly fun a => (l a).getD (i a) (d a) :=
  ((hl.list_getElem? hi).option_getD hd).of_eq fun a => List.getD_eq_getElem?_getD.symm

@[fun_prop]
theorem Poly.list_getElem! [Inhabited β] {l : α → List β} {i : α → ℕ} (hl : Poly l) (hi : Poly i) :
    Poly fun a => (l a)[i a]! :=
  ((hl.list_getElem? hi).option_getD (.const default)).of_eq fun a =>
    List.getElem!_eq_getElem?_getD.symm

/-- For functions that are only defined under a condition: `some (f a)` is enough. -/
theorem Poly.of_some {f : α → β} (h : Poly fun a => some (f a)) : Poly f := by
  rcases isEmpty_or_nonempty α with hα | ⟨⟨a⟩⟩
  · have h0 : ∀ σ : Ty, Nonempty σ.Val := fun σ => by
      induction σ with
      | nat => exact ⟨0⟩
      | prod σ τ h1 h2 => obtain ⟨⟨x⟩, ⟨y⟩⟩ := And.intro h1 h2; exact ⟨(x, y)⟩
      | list σ _ => exact ⟨[]⟩
    obtain ⟨v⟩ := h0 (Enc.ty β)
    obtain ⟨c, _, _⟩ := Code.exists_const (Enc.ty α) (Enc.ty β) v
    exact ⟨c, 0, fun a => (hα.false a).elim⟩
  · exact (h.option_getD (.const (f a))).of_eq fun _ => rfl

@[fun_prop]
theorem Poly.list_getElem {l : α → List β} {i : α → ℕ} {h : ∀ a, i a < (l a).length}
    (hl : Poly l) (hi : Poly i) : Poly fun a => (l a)[i a]'(h a) :=
  .of_some ((hl.list_getElem? hi).of_eq fun a => List.getElem?_eq_getElem (h a))

@[fun_prop]
theorem Poly.list_head {l : α → List β} {h : ∀ a, l a ≠ []} (hl : Poly l) :
    Poly fun a => (l a).head (h a) :=
  .of_some (hl.list_head?.of_eq fun a => List.head?_eq_some_head (h a))

@[fun_prop]
theorem Poly.list_getLast {l : α → List β} {h : ∀ a, l a ≠ []} (hl : Poly l) :
    Poly fun a => (l a).getLast (h a) :=
  .of_some (hl.list_getLast?.of_eq fun a => List.getLast?_eq_some_getLast (h a))

@[fun_prop]
theorem Poly.option_get {o : α → Option β} {h : ∀ a, (o a).isSome} (ho : Poly o) :
    Poly fun a => (o a).get (h a) :=
  .of_some (ho.of_eq fun a => by simp)

@[fun_prop]
theorem Poly.list_set {l : α → List β} {i : α → ℕ} {x : α → β} (hl : Poly l) (hi : Poly i)
    (hx : Poly x) : Poly fun a => (l a).set (i a) (x a) :=
  (by fun_prop : Poly fun a => if i a < (l a).length then
    (l a).take (i a) ++ x a :: (l a).drop (i a + 1) else l a).of_eq fun a =>
      List.set_eq_take_append_cons_drop.symm

@[fun_prop]
theorem Poly.list_modify {l : α → List β} {i : α → ℕ} {f : α → β → β} (hl : Poly l) (hi : Poly i)
    (hf : Poly fun p : α × β => f p.1 p.2) : Poly fun a => (l a).modify (i a) (f a) :=
  (by fun_prop : Poly fun a =>
    ((l a)[i a]?.map fun b => (l a).set (i a) (f a b)).getD (l a)).of_eq fun a =>
      (List.modify_eq_set_getElem? _ _ _).symm

@[fun_prop]
theorem Poly.list_eraseIdx {l : α → List β} {i : α → ℕ} (hl : Poly l) (hi : Poly i) :
    Poly fun a => (l a).eraseIdx (i a) :=
  (by fun_prop : Poly fun a => (l a).take (i a) ++ (l a).drop (i a + 1)).of_eq fun a =>
    (List.eraseIdx_eq_take_drop_succ _ _).symm

@[fun_prop]
theorem Poly.list_insertIdx {l : α → List β} {i : α → ℕ} {x : α → β} (hl : Poly l) (hi : Poly i)
    (hx : Poly x) : Poly fun a => (l a).insertIdx (i a) (x a) := by
  refine (by fun_prop : Poly fun a => if i a ≤ (l a).length then
    (l a).take (i a) ++ x a :: (l a).drop (i a) else l a).of_eq fun a => ?_
  generalize i a = n
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    clear ih
    generalize l a = m
    induction m generalizing n with
    | nil => simp
    | cons b m ih =>
      cases n with
      | zero => simp
      | succ n => have := ih n; simp only [List.length_cons, Nat.add_le_add_iff_right,
          List.take_succ_cons, List.drop_succ_cons, List.insertIdx_succ_cons] at this ⊢
                  rw [← this]; split <;> simp

@[fun_prop]
theorem Poly.list_splitAt {l : α → List β} {i : α → ℕ} (hi : Poly i) (hl : Poly l) :
    Poly fun a => (l a).splitAt (i a) :=
  ((hi.list_take hl).pair (hi.list_drop hl)).of_eq fun a => List.splitAt_eq.symm

/-! ### Searching -/

section Search

variable {l : α → List β} {p : α → β → Bool}

@[fun_prop]
theorem Poly.list_takeWhile (hp : Poly fun q : α × β => p q.1 q.2) (hl : Poly l) :
    Poly fun a => (l a).takeWhile (p a) := by
  have : Poly fun a => (l a).foldr (fun b s => if p a b then b :: s else []) [] :=
    .foldr_grow (g := fun a b s => if p a b then b :: s else []) (C := fun _ b => size b + 1) hl
      (.const []) (by fun_prop) (Poly.id.snd.pbdd_size.add (.const 1)) fun a s b _ => by
        have := one_le_size s
        split <;> simp <;> omega
  refine this.of_eq fun a => ?_
  induction l a with
  | nil => rfl
  | cons b l ih => rw [List.foldr_cons, ih, List.takeWhile_cons]

@[fun_prop]
theorem Poly.list_dropWhile (hp : Poly fun q : α × β => p q.1 q.2) (hl : Poly l) :
    Poly fun a => (l a).dropWhile (p a) := by
  refine (by fun_prop : Poly fun a => (l a).drop ((l a).takeWhile (p a)).length).of_eq fun a => ?_
  induction l a with
  | nil => rfl
  | cons b l ih => rw [List.takeWhile_cons, List.dropWhile_cons]; split <;> simp [ih]

@[fun_prop]
theorem Poly.list_partition (hp : Poly fun q : α × β => p q.1 q.2) (hl : Poly l) :
    Poly fun a => (l a).partition (p a) :=
  (by fun_prop : Poly fun a => ((l a).filter (p a), (l a).filter fun b => !p a b)).of_eq fun a =>
    List.partition_eq_filter_filter.symm

@[fun_prop]
theorem Poly.list_find? (hp : Poly fun q : α × β => p q.1 q.2) (hl : Poly l) :
    Poly fun a => (l a).find? (p a) :=
  (hp.list_filter hl).list_head?.of_eq fun a => List.head?_filter

@[fun_prop]
theorem Poly.list_findSome? {f : α → β → Option γ} (hf : Poly fun q : α × β => f q.1 q.2)
    (hl : Poly l) : Poly fun a => (l a).findSome? (f a) :=
  (hf.list_filterMap hl).list_head?.of_eq fun a => List.head?_filterMap

@[fun_prop]
theorem Poly.list_findIdx (hp : Poly fun q : α × β => p q.1 q.2) (hl : Poly l) :
    Poly fun a => (l a).findIdx (p a) := by
  refine (by fun_prop : Poly fun a => ((l a).takeWhile fun b => !p a b).length).of_eq fun a => ?_
  induction l a with
  | nil => rfl
  | cons b l ih => rw [List.takeWhile_cons, List.findIdx_cons, ← ih]; cases p a b <;> simp

@[fun_prop]
theorem Poly.list_findIdx? (hp : Poly fun q : α × β => p q.1 q.2) (hl : Poly l) :
    Poly fun a => (l a).findIdx? (p a) :=
  (by fun_prop : Poly fun a => if (l a).findIdx (p a) < (l a).length then
    some ((l a).findIdx (p a)) else none).of_eq fun a => by
      rw [List.findIdx?_eq_guard_findIdx_lt, Option.guard]; simp

end Search

/-! ### Ranges and lists side by side -/

theorem size_list_le {l : List α} {K : ℕ} (h : ∀ b ∈ l, size b ≤ K) :
    size l ≤ l.length * (K + 1) + 1 := by
  induction l with
  | nil => simp
  | cons b l ih =>
    have h1 := h b (by simp)
    have h2 := ih fun c hc => h c (by simp [hc])
    rw [size_cons, List.length_cons, Nat.succ_mul]; omega

theorem size_range_le (n : ℕ) : size (List.range n) ≤ n * (n + 1) + 1 := by
  simpa using size_list_le (l := List.range n) (K := n) fun b hb => by
    have := List.mem_range.1 hb; simp only [size_nat]; omega

@[fun_prop]
theorem Poly.list_range {n : α → ℕ} (hn : Poly n) : Poly fun a => List.range (n a) := by
  have key : ∀ i, (fun s : List ℕ => s.length :: s)^[i] [] = (List.range i).reverse := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply', ih, List.range_succ]; simp
  have : Poly fun a => (fun s : List ℕ => s.length :: s)^[n a] [] :=
    .iterate (g := fun _ s => s.length :: s) (B := fun a => n a * (n a + 1) + 1) hn (.const [])
      (by fun_prop) (by fun_prop : Poly fun a => n a * (n a + 1) + 1).pbdd fun a i hi => by
        rw [key, size_reverse]
        exact (size_range_le i).trans
          (Nat.add_le_add_right (Nat.mul_le_mul hi (Nat.add_le_add_right hi 1)) 1)
  exact this.list_reverse.of_eq fun a => by rw [key, List.reverse_reverse]

@[fun_prop]
theorem Poly.list_range' {s n : α → ℕ} (hs : Poly s) (hn : Poly n) :
    Poly fun a => List.range' (s a) (n a) :=
  (by fun_prop : Poly fun a => (List.range (n a)).map fun i => s a + i).of_eq fun a =>
    List.range'_eq_map_range.symm

@[fun_prop]
theorem Poly.list_replicate {n : α → ℕ} {x : α → β} (hn : Poly n) (hx : Poly x) :
    Poly fun a => List.replicate (n a) (x a) :=
  (by fun_prop : Poly fun a => (List.range (n a)).map fun _ => x a).of_eq fun a => by
    rw [List.map_const', List.length_range]

@[fun_prop]
theorem Poly.list_zip {l : α → List β} {m : α → List γ} (hl : Poly l) (hm : Poly m) :
    Poly fun a => (l a).zip (m a) := by
  refine (by fun_prop : Poly fun a => (List.range (l a).length).filterMap fun i =>
    (l a)[i]?.bind fun b => (m a)[i]?.map fun c => (b, c)).of_eq fun a => ?_
  generalize l a = l, m a = m
  induction l generalizing m with
  | nil => simp
  | cons b l ih =>
    cases m with
    | nil => simp
    | cons c m =>
      rw [List.length_cons, List.range_succ_eq_map, List.zip_cons_cons, ← ih]
      simp [List.filterMap_map, Function.comp_def]

@[fun_prop]
theorem Poly.list_zipWith {f : α → β → γ → δ} {l : α → List β} {m : α → List γ}
    (hf : Poly fun p : α × β × γ => f p.1 p.2.1 p.2.2) (hl : Poly l) (hm : Poly m) :
    Poly fun a => List.zipWith (f a) (l a) (m a) :=
  (by fun_prop : Poly fun a => ((l a).zip (m a)).map fun p => f a p.1 p.2).of_eq fun a =>
    List.map_zip_eq_zipWith

@[fun_prop]
theorem Poly.list_zipIdx {l : α → List β} {i : α → ℕ} (hl : Poly l) (hi : Poly i) :
    Poly fun a => (l a).zipIdx (i a) :=
  (by fun_prop : Poly fun a => (l a).zip (List.range' (i a) (l a).length)).of_eq fun a =>
    List.zipIdx_eq_zip_range'.symm

@[fun_prop]
theorem Poly.list_unzip {l : α → List (β × γ)} (hl : Poly l) : Poly fun a => (l a).unzip :=
  (by fun_prop : Poly fun a => ((l a).map Prod.fst, (l a).map Prod.snd)).of_eq fun a =>
    List.unzip_eq_map.symm

@[fun_prop]
theorem Poly.list_mapIdx {f : α → ℕ → β → γ} {l : α → List β}
    (hf : Poly fun p : α × ℕ × β => f p.1 p.2.1 p.2.2) (hl : Poly l) :
    Poly fun a => (l a).mapIdx (f a) :=
  (by fun_prop : Poly fun a => (l a).zipIdx.map fun p => f a p.2 p.1).of_eq fun a =>
    List.mapIdx_eq_zipIdx_map.symm

@[fun_prop]
theorem Poly.list_product {l : α → List β} {m : α → List γ} (hl : Poly l) (hm : Poly m) :
    Poly fun a => (l a).product (m a) :=
  (by fun_prop : Poly fun a => (l a).flatMap fun b => (m a).map fun c => (b, c)).of_eq fun _ => rfl

@[fun_prop]
theorem Poly.list_sprod {l : α → List β} {m : α → List γ} (hl : Poly l) (hm : Poly m) :
    Poly fun a => l a ×ˢ m a := hl.list_product hm

/-- Recursion on a number, with the index.  `B a` bounds the size of all states on the way. -/
theorem Poly.nat_rec {n : α → ℕ} {x : α → σ} {g : α → ℕ → σ → σ} (hn : Poly n) (hx : Poly x)
    (hg : Poly fun p : α × ℕ × σ => g p.1 p.2.1 p.2.2) {B : α → ℕ} (hB : PBdd B)
    (h : ∀ a i, i ≤ n a → size (Nat.rec (x a) (g a) i : σ) ≤ B a) :
    Poly fun a => (Nat.rec (x a) (g a) (n a) : σ) := by
  have key : ∀ a i, (List.range i).foldl (fun s i => g a i s) (x a) = Nat.rec (x a) (g a) i := by
    intro a i
    induction i with
    | zero => rfl
    | succ i ih => rw [List.range_succ, List.foldl_append, ih]; rfl
  refine (Poly.foldl (g := fun a s i => g a i s) hn.list_range hx (by fun_prop) hB
    fun a l' hl' => ?_).of_eq fun a => key a _
  have h1 := List.prefix_iff_eq_take.1 hl'
  rw [List.take_range] at h1
  rw [h1, key]
  exact h a _ (min_le_right _ _)

/-! ### Equality, for all types -/

/-- The values of a type of the language, written as they are. -/
@[reducible] def Ty.encVal (σ : Ty) : Enc σ.Val := ⟨σ, fun x => x, fun _ _ h => h⟩

/-- What holds for numbers, and passes to pairs and lists, holds for all types of the language. -/
theorem Ty.encVal_induction {P : (α : Type) → Enc α → Prop} (nat : P ℕ inferInstance)
    (prod : ∀ (α β : Type) [Enc α] [Enc β], P α inferInstance → P β inferInstance →
      P (α × β) inferInstance)
    (list : ∀ (α : Type) [Enc α], P α inferInstance → P (List α) inferInstance) :
    ∀ σ : Ty, P σ.Val σ.encVal
  | .nat => nat
  | .prod σ τ => @prod _ _ σ.encVal τ.encVal (encVal_induction nat prod list σ)
      (encVal_induction nat prod list τ)
  | .list σ => by
    have h := @list _ σ.encVal (encVal_induction nat prod list σ)
    have e : (Ty.list σ).encVal = @instEncList _ σ.encVal := by
      unfold Ty.encVal instEncList
      congr
      funext l
      exact (List.map_id l).symm
    rw [e]; exact h

/-- A value and its description in the language. -/
protected theorem Poly.enc : @Poly α (Enc.ty α).Val _ (Enc.ty α).encVal fun a => enc a :=
  @Poly.of_code _ _ _ (Enc.ty α).encVal _ .id (fun _ => rfl) (.const 1) (.const 0) .size

open Classical in
theorem Poly.decide_eq_aux : Poly fun p : α × α => decide (p.1 = p.2) := by
  have key := Ty.encVal_induction (P := fun α _ => Poly fun p : α × α => decide (p.1 = p.2))
    ((Poly.id.fst.nat_decide_eq Poly.id.snd).of_eq fun p => by simp)
    (fun α β _ _ h1 h2 => by
      have h1' : Poly fun p : (α × β) × (α × β) => decide (p.1.1 = p.2.1) :=
        h1.comp (f := fun p : (α × β) × (α × β) => (p.1.1, p.2.1)) (by fun_prop)
      have h2' : Poly fun p : (α × β) × (α × β) => decide (p.1.2 = p.2.2) :=
        h2.comp (f := fun p : (α × β) × (α × β) => (p.1.2, p.2.2)) (by fun_prop)
      exact (h1'.bool_and h2').of_eq fun p => by
        rw [Bool.eq_iff_iff]; simp [Prod.ext_iff])
    (fun α _ h => by
      have h' : Poly fun q : (List α × List α) × (α × α) => decide (q.2.1 = q.2.2) :=
        h.comp Poly.id.snd
      refine (by fun_prop : Poly fun p : List α × List α => decide (p.1.length ≤ p.2.length) &&
        (decide (p.2.length ≤ p.1.length) &&
          (p.1.zip p.2).all fun q => decide (q.1 = q.2))).of_eq fun p => ?_
      obtain ⟨l, m⟩ := p
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
      constructor
      · rintro ⟨h1, h2, h3⟩
        induction l generalizing m with
        | nil => simpa using h2
        | cons b l ih =>
          cases m with
          | nil => simp at h1
          | cons c m =>
            simp only [List.zip_cons_cons, List.mem_cons, forall_eq_or_imp, List.length_cons,
              Nat.add_le_add_iff_right] at h1 h2 h3
            rw [h3.1, ih m h1 h2 h3.2]
      · rintro rfl
        refine ⟨le_rfl, le_rfl, fun q hq => ?_⟩
        induction l with
        | nil => simp at hq
        | cons b l ih =>
          rw [List.zip_cons_cons, List.mem_cons] at hq
          rcases hq with rfl | hq
          · rfl
          · exact ih hq)
  let _ := (Enc.ty α).encVal
  have h1 : Poly fun p : α × α => ((Enc.enc p.1 : (Enc.ty α).Val), (Enc.enc p.2 : (Enc.ty α).Val)) :=
    (Poly.enc.comp Poly.id.fst).pair (Poly.enc.comp Poly.id.snd)
  exact ((key (Enc.ty α)).comp h1).of_eq fun p => by
    rw [Bool.eq_iff_iff]; simp [Enc.inj.eq_iff]

@[fun_prop]
theorem Poly.decide_eq {f g : α → β} [∀ a, Decidable (f a = g a)] (hf : Poly f) (hg : Poly g) :
    Poly fun a => decide (f a = g a) :=
  (Poly.decide_eq_aux.comp (hf.pair hg)).of_eq fun a => by rw [Bool.eq_iff_iff]; simp

@[fun_prop]
theorem Poly.decide_ne {f g : α → β} [∀ a, Decidable (f a ≠ g a)] (hf : Poly f) (hg : Poly g) :
    Poly fun a => decide (f a ≠ g a) :=
  (Poly.decide_eq_aux.comp (hf.pair hg)).bool_not.of_eq fun a => by rw [Bool.eq_iff_iff]; simp

@[fun_prop]
theorem Poly.beq [BEq β] [LawfulBEq β] {f g : α → β} (hf : Poly f) (hg : Poly g) :
    Poly fun a => f a == g a :=
  (Poly.decide_eq_aux.comp (hf.pair hg)).of_eq fun a => by rw [Bool.eq_iff_iff]; simp

@[fun_prop]
theorem Poly.bne [BEq β] [LawfulBEq β] {f g : α → β} (hf : Poly f) (hg : Poly g) :
    Poly fun a => f a != g a := (hf.beq hg).bool_not

/-- The size itself can be computed; so bounds may be given by any expression with sizes. -/
@[fun_prop]
protected theorem Poly.size {f : α → β} (hf : Poly f) : Poly fun a => size (f a) := by
  have key := Ty.encVal_induction (P := fun α _ => Poly fun x : α => Algorithm.size x)
    (by simp only [size_nat]; fun_prop)
    (fun α β _ _ h1 h2 => by simp only [size_prod]; fun_prop)
    (fun α _ h => by
      have h' : Poly fun p : List α × α => Algorithm.size p.2 := h.comp Poly.id.snd
      simp only [size_list]; fun_prop)
  let _ := (Enc.ty β).encVal
  exact (key (Enc.ty β)).comp (Poly.enc.comp hf)

/-! ### Membership and bounded quantifiers -/

open Classical in
@[fun_prop]
theorem Poly.decide_mem {x : α → β} {l : α → List β} [∀ a, Decidable (x a ∈ l a)] (hx : Poly x)
    (hl : Poly l) : Poly fun a => decide (x a ∈ l a) :=
  (by fun_prop : Poly fun a => (l a).any fun b => decide (x a = b)).of_eq fun a => by
    rw [Bool.eq_iff_iff]; simp

@[fun_prop]
theorem Poly.list_contains [BEq β] [LawfulBEq β] {x : α → β} {l : α → List β} (hl : Poly l)
    (hx : Poly x) : Poly fun a => (l a).contains (x a) :=
  (by fun_prop : Poly fun a => (l a).any fun b => x a == b).of_eq fun a => by
    rw [Bool.eq_iff_iff]; simp

@[fun_prop]
theorem Poly.list_elem [BEq β] [LawfulBEq β] {x : α → β} {l : α → List β} (hx : Poly x)
    (hl : Poly l) : Poly fun a => (l a).elem (x a) := hl.list_contains hx

section Quantifiers

variable {l : α → List β} {p : α → β → Prop} {n : α → ℕ} {q : α → ℕ → Prop}

open Classical in
@[fun_prop]
theorem Poly.decide_forall_mem [∀ a b, Decidable (p a b)] [∀ a, Decidable (∀ b ∈ l a, p a b)]
    (hl : Poly l) (hp : Poly fun x : α × β => decide (p x.1 x.2)) :
    Poly fun a => decide (∀ b ∈ l a, p a b) :=
  (by fun_prop : Poly fun a => (l a).all fun b => decide (p a b)).of_eq fun a => by
    rw [Bool.eq_iff_iff]; simp

@[fun_prop]
theorem Poly.decide_exists_mem [∀ a b, Decidable (p a b)] [∀ a, Decidable (∃ b ∈ l a, p a b)]
    (hl : Poly l) (hp : Poly fun x : α × β => decide (p x.1 x.2)) :
    Poly fun a => decide (∃ b ∈ l a, p a b) :=
  (by fun_prop : Poly fun a => (l a).any fun b => decide (p a b)).of_eq fun a => by
    rw [Bool.eq_iff_iff]; simp

@[fun_prop]
theorem Poly.decide_forall_lt [∀ a i, Decidable (q a i)] [∀ a, Decidable (∀ i < n a, q a i)]
    (hn : Poly n) (hq : Poly fun x : α × ℕ => decide (q x.1 x.2)) :
    Poly fun a => decide (∀ i < n a, q a i) :=
  (by fun_prop : Poly fun a => (List.range (n a)).all fun i => decide (q a i)).of_eq fun a => by
    rw [Bool.eq_iff_iff]; simp

@[fun_prop]
theorem Poly.decide_exists_lt [∀ a i, Decidable (q a i)] [∀ a, Decidable (∃ i < n a, q a i)]
    (hn : Poly n) (hq : Poly fun x : α × ℕ => decide (q x.1 x.2)) :
    Poly fun a => decide (∃ i < n a, q a i) :=
  (by fun_prop : Poly fun a => (List.range (n a)).any fun i => decide (q a i)).of_eq fun a => by
    rw [Bool.eq_iff_iff]; simp

@[fun_prop]
theorem Poly.decide_forall_le [∀ a i, Decidable (q a i)] [∀ a, Decidable (∀ i ≤ n a, q a i)]
    (hn : Poly n) (hq : Poly fun x : α × ℕ => decide (q x.1 x.2)) :
    Poly fun a => decide (∀ i ≤ n a, q a i) :=
  (by fun_prop : Poly fun a => (List.range (n a + 1)).all fun i => decide (q a i)).of_eq
    fun a => by rw [Bool.eq_iff_iff]; simp

@[fun_prop]
theorem Poly.decide_exists_le [∀ a i, Decidable (q a i)] [∀ a, Decidable (∃ i ≤ n a, q a i)]
    (hn : Poly n) (hq : Poly fun x : α × ℕ => decide (q x.1 x.2)) :
    Poly fun a => decide (∃ i ≤ n a, q a i) :=
  (by fun_prop : Poly fun a => (List.range (n a + 1)).any fun i => decide (q a i)).of_eq
    fun a => by rw [Bool.eq_iff_iff]; simp

end Quantifiers

/-! ### Division -/

theorem countP_range_lt (k m : ℕ) : (List.range m).countP (fun i => decide (i < k)) = min k m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.countP_append, ih]
    by_cases h : m < k
    · simp [h]; omega
    · simp [h]; omega

section Div

variable {f g : α → ℕ}

@[fun_prop]
theorem Poly.nat_div (hf : Poly f) (hg : Poly g) : Poly fun a => f a / g a := by
  refine (by fun_prop : Poly fun a => if 0 < g a then
    (List.range (f a)).countP (fun i => decide ((i + 1) * g a ≤ f a)) else 0).of_eq fun a => ?_
  split
  · next h =>
    have : ∀ i, (i + 1) * g a ≤ f a ↔ i < f a / g a := fun i => by
      rw [← Nat.le_div_iff_mul_le h]; omega
    simp only [this, countP_range_lt]
    exact min_eq_left (Nat.div_le_self _ _)
  · next h => simp [Nat.eq_zero_of_not_pos h]

@[fun_prop]
theorem Poly.nat_mod (hf : Poly f) (hg : Poly g) : Poly fun a => f a % g a :=
  (by fun_prop : Poly fun a => f a - g a * (f a / g a)).of_eq fun a => by
    have := Nat.div_add_mod (f a) (g a); omega

@[fun_prop]
theorem Poly.nat_sqrt (hf : Poly f) : Poly fun a => (f a).sqrt := by
  refine (by fun_prop : Poly fun a =>
    (List.range (f a)).countP (fun i => decide ((i + 1) * (i + 1) ≤ f a))).of_eq fun a => ?_
  have : ∀ i, (i + 1) * (i + 1) ≤ f a ↔ i < (f a).sqrt := fun i => by
    rw [← Nat.le_sqrt]; omega
  simp only [this, countP_range_lt]
  exact min_eq_left (Nat.sqrt_le_self _)

@[fun_prop]
theorem Poly.decide_dvd [∀ a, Decidable (f a ∣ g a)] (hf : Poly f) (hg : Poly g) :
    Poly fun a => decide (f a ∣ g a) :=
  (by fun_prop : Poly fun a => decide (g a % f a = 0)).of_eq fun a => by
    rw [Bool.eq_iff_iff]; simp [Nat.dvd_iff_mod_eq_zero]

@[fun_prop]
theorem Poly.list_rotate {l : α → List β} (hl : Poly l) (hf : Poly f) :
    Poly fun a => (l a).rotate (f a) :=
  (by fun_prop : Poly fun a => (l a).drop (f a % (l a).length) ++
    (l a).take (f a % (l a).length)).of_eq fun a => List.rotate_eq_drop_append_take_mod.symm

end Div

end Algorithm
