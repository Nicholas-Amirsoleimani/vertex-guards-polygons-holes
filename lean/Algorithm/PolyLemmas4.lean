module

public import Algorithm.PolyLemmas3

/-!
# Tools for `Poly`, part 4: erasing, sorting, best elements, small states, and bounds for sizes

Not needed to read the final theorem.
-/

@[expose] public section

namespace Algorithm

variable {α β γ δ σ : Type} [Enc α] [Enc β] [Enc γ] [Enc δ] [Enc σ]

/-! ### Counting and erasing elements -/

section Lawful

variable [BEq β] [LawfulBEq β] {l m : α → List β} {x : α → β}

@[fun_prop]
theorem Poly.list_count (hx : Poly x) (hl : Poly l) : Poly fun a => (l a).count (x a) :=
  (by fun_prop : Poly fun a => (l a).countP fun b => b == x a).of_eq fun _ => rfl

@[fun_prop]
theorem Poly.list_idxOf (hx : Poly x) (hl : Poly l) : Poly fun a => (l a).idxOf (x a) :=
  (by fun_prop : Poly fun a => (l a).findIdx fun b => b == x a).of_eq fun _ => rfl

@[fun_prop]
theorem Poly.list_idxOf? (hx : Poly x) (hl : Poly l) : Poly fun a => (l a).idxOf? (x a) :=
  (by fun_prop : Poly fun a => (l a).findIdx? fun b => b == x a).of_eq fun _ => rfl

@[fun_prop]
theorem Poly.list_erase (hl : Poly l) (hx : Poly x) : Poly fun a => (l a).erase (x a) :=
  (by fun_prop : Poly fun a => (l a).eraseIdx ((l a).idxOf (x a))).of_eq fun a =>
    List.eraseIdx_idxOf_eq_erase _ _

@[fun_prop]
theorem Poly.list_removeAll (hl : Poly l) (hm : Poly m) : Poly fun a => (l a).removeAll (m a) :=
  (by fun_prop : Poly fun a => (l a).filter fun b => !(m a).elem b).of_eq fun _ => rfl

@[fun_prop]
theorem Poly.list_insert (hx : Poly x) (hl : Poly l) : Poly fun a => (l a).insert (x a) :=
  (by fun_prop : Poly fun a => if (l a).elem (x a) = true then l a else x a :: l a).of_eq
    fun _ => rfl

@[fun_prop]
theorem Poly.list_lookup {l : α → List (β × γ)} (hx : Poly x) (hl : Poly l) :
    Poly fun a => (l a).lookup (x a) :=
  (by fun_prop : Poly fun a => (l a).findSome? fun p =>
    if (x a == p.1) = true then some p.2 else none).of_eq fun a => List.lookup_eq_findSome?.symm

end Lawful

section DecEq

variable {l m : α → List β}

@[fun_prop]
theorem Poly.list_dedup [DecidableEq β] (hl : Poly l) : Poly fun a => (l a).dedup := by
  have : Poly fun a => (l a).foldr (fun b s => if b ∈ s then s else b :: s) [] :=
    .foldr_grow (g := fun _ b s => if b ∈ s then s else b :: s) (C := fun _ b => size b + 1) hl
      (.const []) (by fun_prop) (Poly.id.snd.pbdd_size.add (.const 1)) fun a s b _ => by
        split
        · omega
        · rw [size_cons]; omega
  refine this.of_eq fun a => ?_
  induction l a with
  | nil => rfl
  | cons b l ih => rw [List.foldr_cons, ih, List.dedup_cons']

@[fun_prop]
theorem Poly.decide_nodup [∀ a, Decidable (l a).Nodup] (hl : Poly l) :
    Poly fun a => decide (l a).Nodup := by
  classical
  exact (by fun_prop : Poly fun a => decide ((l a).dedup = l a)).of_eq fun a => by
    rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq, List.dedup_eq_self]

@[fun_prop]
theorem Poly.decide_subset [∀ a, Decidable (l a ⊆ m a)] (hl : Poly l) (hm : Poly m) :
    Poly fun a => decide (l a ⊆ m a) := by
  classical
  exact (by fun_prop : Poly fun a => decide (∀ b ∈ l a, b ∈ m a)).of_eq fun a => by
    rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]; rfl

/-- `r` holds between every element and all later ones; for instance: the list is sorted. -/
@[fun_prop]
theorem Poly.decide_pairwise {r : α → β → β → Prop} [∀ a b c, Decidable (r a b c)]
    [∀ a, Decidable ((l a).Pairwise (r a))] (hl : Poly l)
    (hr : Poly fun p : α × β × β => decide (r p.1 p.2.1 p.2.2)) :
    Poly fun a => decide ((l a).Pairwise (r a)) := by
  obtain ⟨s, hs⟩ : ∃ s : α → β → β → Bool, ∀ a b c, s a b c = decide (r a b c) :=
    ⟨fun a b c => decide (r a b c), fun _ _ _ => rfl⟩
  simp only [← hs] at hr
  refine (by fun_prop : Poly fun a => (List.range (l a).length).all fun j =>
    (List.range j).all fun i => ((l a)[i]?.bind fun b =>
      (l a)[j]?.map fun c => s a b c).getD true).of_eq fun a => ?_
  simp only [hs]
  rw [Bool.eq_iff_iff, decide_eq_true_eq, List.pairwise_iff_getElem]
  simp only [List.all_eq_true, List.mem_range]
  constructor
  · intro h i j hi hj hij
    simpa [hi, hj] using h j hj i hij
  · intro h j hj i hij
    simpa [hj, hij.trans hj] using h i j (hij.trans hj) hj hij

end DecEq

/-! ### Sorting -/

@[fun_prop]
theorem Poly.list_orderedInsert {r : α → β → β → Prop} [∀ a, DecidableRel (r a)] {x : α → β}
    {l : α → List β} (hr : Poly fun p : α × β × β => decide (r p.1 p.2.1 p.2.2)) (hx : Poly x)
    (hl : Poly l) : Poly fun a => (l a).orderedInsert (r a) (x a) := by
  have h : Poly fun p : α × β => decide (r p.1 (x p.1) p.2) :=
    hr.comp (f := fun p : α × β => (p.1, x p.1, p.2)) (by fun_prop)
  have h' : Poly fun p : α × β => decide (¬r p.1 (x p.1) p.2) := by fun_prop
  exact (by fun_prop : Poly fun a => ((l a).takeWhile fun b => decide (¬r a (x a) b)) ++
    x a :: (l a).dropWhile fun b => decide (¬r a (x a) b)).of_eq fun a =>
      (List.orderedInsert_eq_take_drop _ _ _).symm

@[fun_prop]
theorem Poly.list_insertionSort {r : α → β → β → Prop} [∀ a, DecidableRel (r a)] {l : α → List β}
    (hr : Poly fun p : α × β × β => decide (r p.1 p.2.1 p.2.2)) (hl : Poly l) :
    Poly fun a => (l a).insertionSort (r a) :=
  (Poly.foldr_grow (g := fun a b s => s.orderedInsert (r a) b) (C := fun _ b => size b + 1) hl
    (.const []) (by
      have : Poly fun p : (α × β × List β) × β × β => decide (r p.1.1 p.2.1 p.2.2) :=
        hr.comp (Poly.id.fst.fst.pair Poly.id.snd)
      fun_prop) (Poly.id.snd.pbdd_size.add (.const 1)) fun a s b _ => by
        rw [(List.perm_orderedInsert (r a) b s).size_eq, size_cons]; omega).of_eq fun a => by
          induction l a with
          | nil => simp
          | cons b l ih => rw [List.foldr_cons, ih, List.insertionSort_cons]

/-- Merge sort and insertion sort give the same list, also when different elements compare equal. -/
theorem mergeSort_eq_insertionSort {α : Type} {r : α → α → Bool}
    (trans : ∀ a b c, r a b → r b c → r a c) (total : ∀ a b, r a b || r b a) (l : List α) :
    l.mergeSort r = l.insertionSort fun a b => r a b = true := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨l₁, l₂, h1, h2, h3⟩ := List.mergeSort_cons trans total a l
    have h4 := List.pairwise_mergeSort trans total (a :: l)
    rw [List.insertionSort_cons, ← ih, h2, h1]
    rw [h1, List.pairwise_append, List.pairwise_cons] at h4
    have h5 := h4.2.1.1
    clear h1 h2 h4 ih
    induction l₁ with
    | nil =>
      cases l₂ with
      | nil => simp
      | cons b l₂ => rw [List.nil_append, List.nil_append, List.orderedInsert_cons,
          ite_eq_left (h5 b (by simp))]
    | cons b l₁ ih =>
      have := h3 b (by simp)
      rw [List.cons_append, List.cons_append, List.orderedInsert_cons, ite_eq_right (by simpa using this),
        ← ih fun c hc => h3 c (by simp [hc])]

/-- `mergeSort` for a total and transitive comparison; see `Poly.list_mergeSort_key`. -/
theorem Poly.list_mergeSort {r : α → β → β → Bool} {l : α → List β}
    (hr : Poly fun p : α × β × β => r p.1 p.2.1 p.2.2) (hl : Poly l)
    (trans : ∀ a b c d, r a b c → r a c d → r a b d) (total : ∀ a b c, r a b c || r a c b) :
    Poly fun a => (l a).mergeSort (r a) :=
  (by fun_prop : Poly fun a => (l a).insertionSort fun b c => r a b c = true).of_eq fun a =>
    (mergeSort_eq_insertionSort (trans a) (total a) _).symm

/-- Sorting by a number, `(l a).mergeSort fun b c => key a b ≤ key a c`. -/
@[fun_prop]
theorem Poly.list_mergeSort_key {k : α → β → ℕ} {l : α → List β}
    (hk : Poly fun p : α × β => k p.1 p.2) (hl : Poly l) :
    Poly fun a => (l a).mergeSort fun b c => decide (k a b ≤ k a c) := by
  refine .list_mergeSort (r := fun a b c => decide (k a b ≤ k a c)) ?_ hl
    (fun a b c d h1 h2 => by simp only [decide_eq_true_eq] at *; omega)
    (fun a b c => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
  fun_prop

/-- Sorting numbers. -/
@[fun_prop]
theorem Poly.list_mergeSort_nat {l : α → List ℕ} (hl : Poly l) :
    Poly fun a => (l a).mergeSort fun b c => decide (b ≤ c) :=
  .list_mergeSort_key (k := fun _ b => b) (by fun_prop) hl

/-! ### Best elements -/

@[fun_prop]
theorem Poly.list_argmin {k : α → β → ℕ} {l : α → List β} (hk : Poly fun p : α × β => k p.1 p.2)
    (hl : Poly l) : Poly fun a => (l a).argmin (k a) := by
  refine .foldl_inv (g := fun a o b => (Option.casesOn o (some b) fun c =>
      if k a b < k a c then some b else some c : Option β)) (B := fun a => size (l a))
    (fun a o => ∀ b ∈ o, b ∈ l a) hl (.const none) (by fun_prop) hl.pbdd_size
    (fun a b h => by simp at h) (fun a o b hb ho => ?_) fun a o ho => ?_
  · cases o with
    | none => simpa using hb
    | some c => dsimp only; split <;> simp_all
  · cases o with
    | none => exact one_le_size _
    | some c => rw [size_some]; exact size_add_two_le_of_mem (ho c rfl)

@[fun_prop]
theorem Poly.list_argmax {k : α → β → ℕ} {l : α → List β} (hk : Poly fun p : α × β => k p.1 p.2)
    (hl : Poly l) : Poly fun a => (l a).argmax (k a) := by
  refine .foldl_inv (g := fun a o b => (Option.casesOn o (some b) fun c =>
      if k a c < k a b then some b else some c : Option β)) (B := fun a => size (l a))
    (fun a o => ∀ b ∈ o, b ∈ l a) hl (.const none) (by fun_prop) hl.pbdd_size
    (fun a b h => by simp at h) (fun a o b hb ho => ?_) fun a o ho => ?_
  · cases o with
    | none => simpa using hb
    | some c => dsimp only; split <;> simp_all
  · cases o with
    | none => exact one_le_size _
    | some c => rw [size_some]; exact size_add_two_le_of_mem (ho c rfl)

/-! ### Sums over a range -/

@[fun_prop]
theorem Poly.finset_sum_range {n : α → ℕ} {f : α → ℕ → ℕ} (hn : Poly n)
    (hf : Poly fun p : α × ℕ => f p.1 p.2) : Poly fun a => ∑ i ∈ Finset.range (n a), f a i := by
  refine (by fun_prop : Poly fun a => ((List.range (n a)).map (f a)).sum).of_eq fun a => ?_
  induction n a with
  | zero => rfl
  | succ n ih => rw [List.range_succ, Finset.sum_range_succ, ← ih]; simp

/-! ### Loops that only collect -/

section Collect

variable {l : α → List β}

@[fun_prop]
theorem Poly.foldl_add {x : α → ℕ} {f : α → β → ℕ} (hl : Poly l) (hx : Poly x)
    (hf : Poly fun p : α × β => f p.1 p.2) :
    Poly fun a => (l a).foldl (fun s b => s + f a b) (x a) :=
  .foldl_grow (g := fun a s b => s + f a b) (C := f) hl hx (by fun_prop) hf.pbdd fun a s b _ => by
    simp only [size_nat]; omega

@[fun_prop]
theorem Poly.foldr_add {x : α → ℕ} {f : α → β → ℕ} (hl : Poly l) (hx : Poly x)
    (hf : Poly fun p : α × β => f p.1 p.2) :
    Poly fun a => (l a).foldr (fun b s => f a b + s) (x a) :=
  .foldr_grow (g := fun a b s => f a b + s) (C := f) hl hx (by fun_prop) hf.pbdd fun a s b _ => by
    simp only [size_nat]; omega

@[fun_prop]
theorem Poly.foldl_cons {x : α → List γ} {f : α → β → γ} (hl : Poly l) (hx : Poly x)
    (hf : Poly fun p : α × β => f p.1 p.2) :
    Poly fun a => (l a).foldl (fun s b => f a b :: s) (x a) :=
  .foldl_grow (g := fun a s b => f a b :: s) (C := fun a b => size (f a b) + 1) hl hx (by fun_prop)
    (hf.pbdd_size.add (.const 1)) fun a s b _ => by rw [size_cons]; omega

@[fun_prop]
theorem Poly.foldl_append {x : α → List γ} {f : α → β → List γ} (hl : Poly l) (hx : Poly x)
    (hf : Poly fun p : α × β => f p.1 p.2) :
    Poly fun a => (l a).foldl (fun s b => s ++ f a b) (x a) :=
  .foldl_grow (g := fun a s b => s ++ f a b) (C := fun a b => size (f a b)) hl hx (by fun_prop)
    hf.pbdd_size fun a s b _ => size_append_le _ _

end Collect

/-! ### Loops whose states have bounded size

For states like `Bool`, `Option Bool`, `Bool × Bool` nothing has to be shown. -/

/-- All values of the type have size at most a constant. -/
class BddSize (σ : Type) [Enc σ] : Prop where
  bdd : ∃ K, ∀ s : σ, size s ≤ K

instance : BddSize Bool := ⟨2, size_bool_le⟩
instance {n : ℕ} : BddSize (Fin n) := ⟨n, fun i => by simp only [size_fin]; omega⟩
instance [BddSize σ] [BddSize β] : BddSize (σ × β) := by
  obtain ⟨K, hK⟩ := BddSize.bdd (σ := σ)
  obtain ⟨L, hL⟩ := BddSize.bdd (σ := β)
  exact ⟨K + L + 1, fun s => by have := hK s.1; have := hL s.2; rw [size_prod]; omega⟩
instance [BddSize σ] : BddSize (Option σ) := by
  obtain ⟨K, hK⟩ := BddSize.bdd (σ := σ)
  exact ⟨K + 2, fun s => by
    cases s with
    | none => simp
    | some s => have := hK s; rw [size_some]; omega⟩

@[fun_prop]
theorem Poly.iterate_bdd [BddSize σ] {n : α → ℕ} {x : α → σ} {g : α → σ → σ} (hn : Poly n)
    (hx : Poly x) (hg : Poly fun p : α × σ => g p.1 p.2) : Poly fun a => (g a)^[n a] (x a) := by
  obtain ⟨K, hK⟩ := BddSize.bdd (σ := σ)
  exact .iterate hn hx hg (.const K) fun _ _ _ => hK _

@[fun_prop]
theorem Poly.foldl_bdd [BddSize σ] {l : α → List β} {x : α → σ} {g : α → σ → β → σ} (hl : Poly l)
    (hx : Poly x) (hg : Poly fun p : α × σ × β => g p.1 p.2.1 p.2.2) :
    Poly fun a => (l a).foldl (g a) (x a) := by
  obtain ⟨K, hK⟩ := BddSize.bdd (σ := σ)
  exact .foldl hl hx hg (.const K) fun _ _ _ => hK _

@[fun_prop]
theorem Poly.foldr_bdd [BddSize σ] {l : α → List β} {x : α → σ} {g : α → β → σ → σ} (hl : Poly l)
    (hx : Poly x) (hg : Poly fun p : α × β × σ => g p.1 p.2.1 p.2.2) :
    Poly fun a => (l a).foldr (g a) (x a) := by
  obtain ⟨K, hK⟩ := BddSize.bdd (σ := σ)
  exact .foldr hl hx hg (.const K) fun _ _ _ => hK _

/-! ### Bounds for sizes, for the side conditions of the loops

See also `size_append`, `size_reverse`, `size_tail_le`, `size_range_le`, `size_list_le`,
`List.Sublist.size_le`, `List.Perm.size_eq`, `size_le_of_mem`, `length_lt_size`. -/

theorem lt_size_of_mem {n : ℕ} {l : List ℕ} (h : n ∈ l) : n < size l := by
  have := size_le_of_mem h; simp only [size_nat] at this; omega

theorem sum_lt_size (l : List ℕ) : l.sum < size l := by
  induction l with
  | nil => simp
  | cons b l ih => rw [size_cons, List.sum_cons, size_nat]; omega

/-- At most `L` numbers, all of them at most `M`. -/
theorem size_nat_list_le {l : List ℕ} {L M : ℕ} (h : ∀ n ∈ l, n ≤ M) (hl : l.length ≤ L) :
    size l ≤ (M + 2) * L + 1 := by
  have h1 := size_list_le (l := l) (K := M + 1) fun n hn => by
    have := h n hn; simp only [size_nat]; omega
  rw [mul_comm]
  exact h1.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hl) 1)

/-- At most `L` elements of size at most `K`. -/
theorem size_list_le' {l : List α} {L K : ℕ} (h : ∀ b ∈ l, size b ≤ K) (hl : l.length ≤ L) :
    size l ≤ L * (K + 1) + 1 :=
  (size_list_le h).trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hl) 1)

omit [Enc α] in
theorem size_map_le {l : List α} {f : α → β} {K : ℕ} (h : ∀ b ∈ l, size (f b) ≤ K) :
    size (l.map f) ≤ l.length * (K + 1) + 1 := by
  simpa using size_list_le (l := l.map f) (K := K) (by simpa using h)

omit [Enc α] in
theorem size_flatMap_le {l : List α} {f : α → List β} {K : ℕ} (h : ∀ b ∈ l, size (f b) ≤ K) :
    size (l.flatMap f) ≤ l.length * K + 1 := by
  induction l with
  | nil => simp
  | cons b l ih =>
    have h1 := h b (by simp)
    have h2 := ih fun c hc => h c (by simp [hc])
    have h3 := size_append (f b) (l.flatMap f)
    rw [List.flatMap_cons, List.length_cons, Nat.succ_mul]; omega

@[simp] theorem size_replicate (n : ℕ) (a : α) :
    size (List.replicate n a) = n * (size a + 1) + 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ, size_cons, ih, Nat.succ_mul]; omega

theorem size_set_le (l : List α) (i : ℕ) (x : α) : size (l.set i x) ≤ size l + size x := by
  induction l generalizing i with
  | nil => simp
  | cons b l ih =>
    cases i with
    | zero => simp only [List.set_cons_zero, size_cons]; omega
    | succ i => have := ih i; simp only [List.set_cons_succ, size_cons]; omega

theorem size_modify_le (l : List α) (i : ℕ) (f : α → α) {K : ℕ}
    (h : ∀ b ∈ l, size (f b) ≤ size b + K) : size (l.modify i f) ≤ size l + K := by
  induction l generalizing i with
  | nil => simp
  | cons b l ih =>
    cases i with
    | zero => have := h b (by simp); simp only [List.modify_zero_cons, size_cons]; omega
    | succ i =>
      have := ih i fun c hc => h c (by simp [hc])
      simp only [List.modify_succ_cons, size_cons]; omega

theorem size_take_le (i : ℕ) (l : List α) : size (l.take i) ≤ size l :=
  (List.take_sublist _ _).size_le

theorem size_drop_le (i : ℕ) (l : List α) : size (l.drop i) ≤ size l :=
  (List.drop_sublist _ _).size_le

theorem size_filter_le (p : α → Bool) (l : List α) : size (l.filter p) ≤ size l :=
  List.filter_sublist.size_le

theorem size_dropLast_le (l : List α) : size l.dropLast ≤ size l := (List.dropLast_sublist _).size_le

theorem size_eraseIdx_le (l : List α) (i : ℕ) : size (l.eraseIdx i) ≤ size l :=
  (List.eraseIdx_sublist _ _).size_le

theorem size_erase_le [BEq α] (l : List α) (a : α) : size (l.erase a) ≤ size l :=
  List.erase_sublist.size_le

theorem size_dedup_le [DecidableEq α] (l : List α) : size l.dedup ≤ size l :=
  (List.dedup_sublist _).size_le

@[simp] theorem size_insertionSort (r : α → α → Prop) [DecidableRel r] (l : List α) :
    size (l.insertionSort r) = size l := (List.perm_insertionSort r l).size_eq

@[simp] theorem size_mergeSort (r : α → α → Bool) (l : List α) :
    size (l.mergeSort r) = size l := (List.mergeSort_perm l r).size_eq

theorem size_getElem?_le (l : List α) (i : ℕ) : size l[i]? ≤ size l := by
  cases h : l[i]? with
  | none => exact one_le_size _
  | some b => rw [size_some]; exact size_add_two_le_of_mem (List.mem_of_getElem? h)

theorem size_option_getD_le (o : Option α) (d : α) : size (o.getD d) ≤ size o + size d := by
  cases o <;> simp; omega

theorem size_getD_le (l : List α) (i : ℕ) (d : α) : size (l.getD i d) ≤ size l + size d := by
  rw [List.getD_eq_getElem?_getD]
  exact (size_option_getD_le _ _).trans (Nat.add_le_add_right (size_getElem?_le _ _) _)

theorem size_head?_le (l : List α) : size l.head? ≤ size l := by
  cases l with
  | nil => exact le_rfl
  | cons b l => exact size_getElem?_le (b :: l) 0

theorem size_zip_le (l : List α) (m : List β) : size (l.zip m) ≤ size l + size m := by
  induction l generalizing m with
  | nil => simp
  | cons b l ih =>
    cases m with
    | nil => simp
    | cons c m => have := ih m; simp only [List.zip_cons_cons, size_cons, size_pair]; omega

/-- A list without repetitions whose elements all come from `m`. -/
theorem size_le_of_nodup_of_subset {l m : List α} (h : l.Nodup) (h' : l ⊆ m) :
    size l ≤ size m := by
  obtain ⟨k, hk, hk'⟩ := h.subperm h'
  exact hk.size_eq ▸ hk'.size_le

/-! ### Other types

A structure gets its `Enc` from an injective function to an encoded type (for instance the tuple of its
fields): `instance : Enc S := Enc.of e he`.  Then `e` is `Poly`, a function `f` to `S` is `Poly` when
`e ∘ f` is, and the fields are projections of `e`. -/

/-- The writing of `α` through an injective function to `β`. -/
@[reducible] def _root_.Algorithm.Enc.of {α β : Type} [Enc β] (e : α → β)
    (he : Function.Injective e) : Enc α := ⟨Enc.ty β, fun a => enc (e a), Enc.inj.comp he⟩

theorem Poly.enc_of {α β : Type} [Enc β] (e : α → β) (he : Function.Injective e) :
    @Poly α β (Enc.of e he) _ e :=
  let _ := Enc.of e he
  .of_code .id (fun _ => rfl) (.const 1) (.const 0) .size

theorem Poly.of_enc_of {α β γ : Type} [Enc β] [Enc γ] (e : α → β) (he : Function.Injective e)
    {f : γ → α} (hf : Poly fun c => e (f c)) : @Poly γ α _ (Enc.of e he) f := by
  have hs := hf.pbdd_size
  obtain ⟨c, c1, c2, c3⟩ := hf.code
  exact @Poly.of_code _ _ _ (Enc.of e he) _ c c1 c2 c3 hs

instance : Enc Unit := Enc.of (fun _ => 0) (fun _ _ _ => rfl)

/-! ### Conditions with a proof

In `if h : p a then f a h else g a h` the branches are functions of a subtype; an element of a subtype
is written as its value. -/

instance {p : α → Prop} : Enc {a // p a} := Enc.of Subtype.val Subtype.val_injective

@[fun_prop]
theorem Poly.subtype_val {p : β → Prop} {f : α → {b // p b}} (hf : Poly f) :
    Poly fun a => (f a).1 :=
  (Poly.enc_of Subtype.val Subtype.val_injective).comp hf

@[fun_prop]
theorem Poly.dite {p : α → Prop} [∀ a, Decidable (p a)] {f : ∀ a, p a → β} {g : ∀ a, ¬p a → β}
    (hp : Poly fun a => decide (p a)) (hf : Poly fun a : {a // p a} => f a.1 a.2)
    (hg : Poly fun a : {a // ¬p a} => g a.1 a.2) :
    Poly fun a => if h : p a then f a h else g a h := by
  obtain ⟨c, k, hc⟩ : ∃ (c : Code (Enc.ty α) (Enc.ty β)) (k : ℕ), ∀ a : {a // p a},
    c.eval (enc a.1) = enc (f a.1 a.2) ∧ c.cost (enc a.1) ≤ (size a.1 + 2) ^ k ∧
      c.peak (enc a.1) ≤ (size a.1 + 2) ^ k ∧ size (f a.1 a.2) ≤ (size a.1 + 2) ^ k := hf
  obtain ⟨d, m, hd⟩ : ∃ (d : Code (Enc.ty α) (Enc.ty β)) (k : ℕ), ∀ a : {a // ¬p a},
    d.eval (enc a.1) = enc (g a.1 a.2) ∧ d.cost (enc a.1) ≤ (size a.1 + 2) ^ k ∧
      d.peak (enc a.1) ≤ (size a.1 + 2) ^ k ∧ size (g a.1 a.2) ≤ (size a.1 + 2) ^ k := hg
  obtain ⟨e, e1, e2, e3⟩ := hp.code
  have key : ∀ a, (Code.eval (.pair (.num 0) e) (enc a)).1 <
      (Code.eval (.pair (.num 0) e) (enc a)).2 ↔ p a := fun a => by
    change (0 : ℕ) < (e.eval (enc a) : ℕ) ↔ _
    rw [e1]
    change (0 : ℕ) < (if decide (p a) = true then 1 else 0 : ℕ) ↔ _
    split <;> simp_all
  have hk : PBdd fun a : α => (size a + 2) ^ k + (size a + 2) ^ m :=
    ((PBdd.size.add (.const 2)).pow k).add ((PBdd.size.add (.const 2)).pow m)
  refine .of_code (.ifLess (.pair (.num 0) e) c d) (fun a => ?_)
    (((e2.add (.const 3)).add hk).mono fun a => ?_) ((e3.add hk).mono fun a => ?_)
    (hk.mono fun a => ?_)
  · rw [Code.eval]
    simp only [key]
    by_cases h : p a
    · simp [h, (hc ⟨a, h⟩).1]
    · simp [h, (hd ⟨a, h⟩).1]
  · rw [Code.cost]
    simp only [key]
    simp only [Code.cost]
    by_cases h : p a
    · have := hc ⟨a, h⟩; dsimp only at this; simp only [h, ite_true]; omega
    · have := hd ⟨a, h⟩; dsimp only at this; simp only [h, ite_false]; omega
  · rw [Code.peak]
    simp only [key]
    simp only [Code.peak]
    by_cases h : p a
    · have := hc ⟨a, h⟩; dsimp only at this; simp only [h, ite_true]; omega
    · have := hd ⟨a, h⟩; dsimp only at this; simp only [h, ite_false]; omega
  · by_cases h : p a
    · have := hc ⟨a, h⟩; dsimp only at this; simp only [h, dite_true]; omega
    · have := hd ⟨a, h⟩; dsimp only at this; simp only [h, dite_false]; omega

end Algorithm
