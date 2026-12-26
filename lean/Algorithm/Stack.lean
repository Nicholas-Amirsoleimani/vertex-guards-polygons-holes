module

public import Algorithm.PolyLemmas

/-!
# Recursion, with a stack

Not needed to read the final theorem.  The language of `Algorithm/Code.lean` has loops, but no function
that calls itself.  Here is one general loop for all of them.  The user writes only one function:
`step i as` says what to do for the question `i`, if `as` are the answers to the questions that were
asked for `i` until now (the oldest first):

* `(some j, _)`: ask the question `j` next (its answer will stand at the end of `as`);
* `(none, s)`: finished, `s` is the answer to `i`.

`solve step n b i s₀` is the answer to `i`; `n` bounds the number of all questions, `b` the size of
every question and of every answer.  A state that is larger than `n` and `b` allow is forgotten, and
then the value is `s₀`; so there are two theorems that need nothing from each other:

* `Poly.solve`: `solve` is `Poly` if `step`, `n`, `b` are, for all inputs, also for nonsense;
* `solve_right`: the answer is right, if every question that is `Ok` ends well (`Ends`), and `c i`
  bounds the number of questions below `i`, `i` itself included.

`parts` is the most common case: all questions for `i` are known at once (`solve_parts`).
`Algorithm/StackExamples.lean` shows how to use all this.
-/

@[expose] public section

namespace Algorithm

variable {α I S : Type} [Enc α] [Enc I] [Enc S]

/-! ### The loop -/

/-- The state of the loop: the open questions with their answers so far, the newest question first; and
the last answer, if nobody has taken it yet. -/
abbrev Stack (I S : Type) : Type := List (I × List S) × Option S

omit [Enc I] [Enc S] in
/-- One move: hand an answer to the question that waits for it, or ask, or answer. -/
def Stack.move (step : I → List S → Option I × S) (st : Stack I S) : Stack I S :=
  match st.1, st.2 with
  | [], o => ([], o)
  | f :: fs, some s => ((f.1, f.2 ++ [s]) :: fs, none)
  | f :: fs, none => match (step f.1 f.2).1 with
    | some j => ((j, []) :: f :: fs, none)
    | none => (fs, some (step f.1 f.2).2)

/-- Forgets a state that is larger than `B`. -/
def Stack.forget (B : ℕ) (st : Stack I S) : Stack I S := if size st ≤ B then st else ([], none)

/-- One move, but large states are forgotten. -/
def Stack.moveB (step : I → List S → Option I × S) (n b : ℕ) (st : Stack I S) : Stack I S :=
  Stack.forget ((n + 1) * (b + 4)) (Stack.move step st)

/-- The answer to the question `i`, with at most `n` questions in all, each question and each answer of
size at most `b`.  If this is not enough: `s₀`. -/
def solve (step : I → List S → Option I × S) (n b : ℕ) (i : I) (s₀ : S) : S :=
  ((Stack.moveB step n b)^[3 * n] ([(i, [])], none)).2.getD s₀

/-! ### It is `Poly` -/

section Poly

variable {step : α → I → List S → Option I × S} {n b : α → ℕ}

theorem Poly.stack_move (h : Poly fun p : α × I × List S => step p.1 p.2.1 p.2.2) :
    Poly fun p : α × Stack I S => Stack.move (step p.1) p.2 := by
  obtain ⟨f, rfl⟩ : ∃ f : α × I × List S → Option I × S, step = fun a i as => f (a, i, as) :=
    ⟨fun p => step p.1 p.2.1 p.2.2, rfl⟩
  have hf : Poly f := h
  poly [Stack.move]

theorem Poly.stack_moveB (h : Poly fun p : α × I × List S => step p.1 p.2.1 p.2.2) (hn : Poly n)
    (hb : Poly b) :
    Poly fun p : α × Stack I S => Stack.moveB (step p.1) (n p.1) (b p.1) p.2 := by
  have hm := Poly.stack_move h
  unfold Stack.moveB Stack.forget
  exact .ite (.decide_le hm.size (by fun_prop)) hm (.const _)

/-- **The recursion is `Poly`**, for all inputs. -/
@[fun_prop]
protected theorem Poly.solve {i : α → I} {s₀ : α → S}
    (hstep : Poly fun p : α × I × List S => step p.1 p.2.1 p.2.2) (hn : Poly n) (hb : Poly b)
    (hi : Poly i) (hs : Poly s₀) :
    Poly fun a => Algorithm.solve (step a) (n a) (b a) (i a) (s₀ a) := by
  have key : Poly fun a => (Stack.moveB (step a) (n a) (b a))^[3 * n a] ([(i a, [])], none) := by
    refine .iterate_inv (fun a _ st => size st ≤ (n a + 1) * (b a + 4) + size (i a) + 6)
      (by fun_prop) (by fun_prop) (Poly.stack_moveB hstep hn hb) (Poly.pbdd (by fun_prop))
      (fun a => ?_) (fun a _ st _ _ => ?_) fun _ _ _ _ h => h
    · simp only [size_pair, size_cons, size_nil, size_none]; omega
    · unfold Stack.moveB Stack.forget
      split
      · omega
      · simp only [size_pair, size_nil, size_none]; omega
  exact key.snd.option_getD hs

omit [Enc I] in
/-- Every bound that is `PBdd` is at most one that can be computed. -/
theorem PBdd.exists_poly {f : α → ℕ} (hf : PBdd f) : ∃ g : α → ℕ, Poly g ∧ ∀ a, f a ≤ g a :=
  hf.elim fun k hk => ⟨fun a => (size a + 2) ^ k, by fun_prop, hk⟩

end Poly

/-! ### It is right -/

section Right

variable {step : I → List S → Option I × S} {Ok : I → Prop} {Spec : I → S → Prop} {c : I → ℕ}

omit [Enc I] [Enc S] in
/-- `Ends step Ok Spec c i m as`: if `as` are the answers so far, the question `i` ends with an answer as
in `Spec`, whatever the right answers to the questions that it still asks are.  These questions are
`Ok`, and their `c` together are at most `m`. -/
inductive Ends (step : I → List S → Option I × S) (Ok : I → Prop) (Spec : I → S → Prop) (c : I → ℕ)
    (i : I) : ℕ → List S → Prop
  /-- the answer is given -/
  | done {m : ℕ} {as : List S} {s : S} (h : step i as = (none, s)) (hs : Spec i s) :
      Ends step Ok Spec c i m as
  /-- the question `j` is asked; `m'` is left for the questions after it -/
  | ask {m : ℕ} {as : List S} (j : I) (m' : ℕ) (h : (step i as).1 = some j) (hj : Ok j)
      (hm : c j + m' ≤ m) (hs : ∀ s, Spec j s → Ends step Ok Spec c i m' (as ++ [s])) :
      Ends step Ok Spec c i m as

omit [Enc I] [Enc S] in
theorem Ends.mono {i : I} {m m' : ℕ} {as : List S} (h : Ends step Ok Spec c i m as) (hm : m ≤ m') :
    Ends step Ok Spec c i m' as := by
  cases h with
  | done h hs => exact .done h hs
  | ask j k h hj hk hs => exact .ask j k h hj (hk.trans hm) hs

omit [Enc I] [Enc S] in
/-- A whole list `js` of questions, one after the other. -/
theorem Ends.asks {i : I} (js : List I) (m' : ℕ) {m : ℕ} {as : List S}
    (h : ∀ as' : List S, as'.length < js.length → (step i (as ++ as')).1 = js[as'.length]?)
    (hj : ∀ j ∈ js, Ok j) (hm : (js.map c).sum + m' ≤ m)
    (hs : ∀ as', List.Forall₂ Spec js as' → Ends step Ok Spec c i m' (as ++ as')) :
    Ends step Ok Spec c i m as := by
  induction js generalizing m as with
  | nil => simpa using (hs [] .nil).mono (by simpa using hm)
  | cons j js ih =>
    rw [List.map_cons, List.sum_cons] at hm
    refine .ask j ((js.map c).sum + m') (by simpa using h [] (by simp)) (hj j (by simp)) (by omega)
      fun s hs' => ih (fun as' h' => ?_) (fun k hk => hj k (by simp [hk])) le_rfl fun as' h' => ?_
    · simpa using h (s :: as') (by simpa using h')
    · simpa using hs (s :: as') (.cons hs' h')

/-- The number of the open questions and of the answers that they have so far; every one of them stands
for a different question, so it is never larger than the number of all questions. -/
def Stack.weight (fs : List (I × List S)) : ℕ := (fs.map fun f => f.2.length + 1).sum

/-- All pieces of the stack are small. -/
def Stack.Fits (b : ℕ) (fs : List (I × List S)) : Prop :=
  ∀ f ∈ fs, size f.1 ≤ b ∧ ∀ s ∈ f.2, size s ≤ b

theorem Stack.size_le {n b : ℕ} {fs : List (I × List S)} {o : Option S} (h : Stack.Fits b fs)
    (hn : Stack.weight fs ≤ n) (ho : ∀ s ∈ o, size s ≤ b) : size (fs, o) ≤ (n + 1) * (b + 4) := by
  have h1 : size fs ≤ Stack.weight fs * (b + 3) + 1 := by
    clear hn
    induction fs with
    | nil => simp
    | cons f fs ih =>
      have h2 := ih fun g hg => h g (by simp [hg])
      obtain ⟨h3, h4⟩ := h f (by simp)
      have h5 := size_list_le h4
      have h6 : Stack.weight (f :: fs) = f.2.length + 1 + Stack.weight fs := by simp [Stack.weight]
      rw [size_cons, size_prod, h6]
      nlinarith
  have h2 : size o ≤ b + 2 := by
    cases o with
    | none => simp
    | some s => have := ho s rfl; rw [size_some]; omega
  have h3 := Nat.mul_le_mul_right (b + 3) hn
  rw [size_pair]
  nlinarith

theorem Stack.moveB_eq {n b : ℕ} {st : Stack I S} {fs : List (I × List S)} {o : Option S}
    (e : Stack.move step st = (fs, o)) (h : Stack.Fits b fs) (hn : Stack.weight fs ≤ n)
    (ho : ∀ s ∈ o, size s ≤ b) : Stack.moveB step n b st = (fs, o) := by
  rw [Stack.moveB, Stack.forget, e, ite_eq_left (Stack.size_le h hn ho)]

/-- A question on top of any stack: after at most `3 * c i - 2` moves its answer is there, and the
stack is as before. -/
theorem Stack.solve_frame {n b : ℕ} (h1 : ∀ i, Ok i → 1 ≤ c i) (hI : ∀ i, Ok i → size i ≤ b)
    (hS : ∀ i s, Ok i → Spec i s → size s ≤ b)
    (h : ∀ i, Ok i → Ends step Ok Spec c i (c i - 1) []) (N : ℕ) :
    ∀ i, c i ≤ N → Ok i → ∀ fs : List (I × List S), Stack.Fits b fs → Stack.weight fs + c i ≤ n →
      ∃ t s, t + 2 ≤ 3 * c i ∧ Spec i s ∧
        (Stack.moveB step n b)^[t] ((i, []) :: fs, none) = (fs, some s) := by
  induction N with
  | zero => intro i hi ho; have := h1 i ho; omega
  | succ N ih =>
    intro i hi ho fs hfs hn
    have hc := h1 i ho
    have inner : ∀ m as, Ends step Ok Spec c i m as → m < c i → (∀ s ∈ as, size s ≤ b) →
        Stack.weight fs + (as.length + 1) + m ≤ n → ∃ t s, t ≤ 3 * m + 1 ∧ Spec i s ∧
          (Stack.moveB step n b)^[t] ((i, as) :: fs, none) = (fs, some s) := by
      intro m as hE
      induction hE with
      | @done m as s hs hs' =>
        intro _ _ hw
        refine ⟨1, s, by omega, hs', ?_⟩
        refine Stack.moveB_eq (by simp [Stack.move, hs]) hfs (by omega) fun s' e => ?_
        obtain rfl : s = s' := by simpa using e
        exact hS i s ho hs'
      | @ask m as j m' hj hok hm _ ih' =>
        intro hlt has hw
        have hcj := h1 j hok
        have fit : ∀ as' : List S, (∀ s ∈ as', size s ≤ b) → Stack.Fits b ((i, as') :: fs) := by
          intro as' h' f hf
          rcases List.mem_cons.1 hf with rfl | hf
          · exact ⟨hI i ho, h'⟩
          · exact hfs f hf
        have we : ∀ (k : I) (as' : List S) (gs : List (I × List S)),
            Stack.weight ((k, as') :: gs) = as'.length + 1 + Stack.weight gs := by
          intros; simp [Stack.weight]
        -- ask
        have e1 : Stack.moveB step n b ((i, as) :: fs, none) = ((j, []) :: (i, as) :: fs, none) := by
          refine Stack.moveB_eq (by simp [Stack.move, hj]) ?_
            (by rw [we, we, List.length_nil]; omega) (by simp)
          intro f hf
          rcases List.mem_cons.1 hf with rfl | hf
          · exact ⟨hI j hok, by simp⟩
          · exact fit as has f hf
        -- the answer to `j`
        obtain ⟨t, s, ht, hs, e2⟩ := ih j (by omega) hok _ (fit as has) (by rw [we]; omega)
        have has' : ∀ s' ∈ as ++ [s], size s' ≤ b := by
          intro s' h'
          rcases List.mem_append.1 h' with h' | h'
          · exact has s' h'
          · rw [List.mem_singleton.1 h']; exact hS j s hok hs
        -- hand it over
        have e3 : Stack.moveB step n b ((i, as) :: fs, some s) = ((i, as ++ [s]) :: fs, none) := by
          refine Stack.moveB_eq (by simp [Stack.move]) (fit _ has') ?_ (by simp)
          rw [we, List.length_append, List.length_singleton]; omega
        obtain ⟨t', s', ht', hs', e4⟩ := ih' s hs (by omega) has' (by
          rw [List.length_append, List.length_singleton]; omega)
        refine ⟨t' + 1 + t + 1, s', by omega, hs', ?_⟩
        rw [Function.iterate_succ_apply, e1, Function.iterate_add_apply, e2,
          Function.iterate_succ_apply, e3, e4]
    obtain ⟨t, s, ht, hs, e⟩ := inner _ _ (h i ho) (by omega) (by simp) (by simp; omega)
    exact ⟨t, s, by omega, hs, e⟩

/-- **The recursion is right.**  `Ok i`: the question `i` makes sense; `Spec i s`: `s` is a right answer
to `i`; `c i`: a bound for the number of questions below `i`, together with `i` itself. -/
theorem solve_right (Ok : I → Prop) (Spec : I → S → Prop) (c : I → ℕ) {n b : ℕ}
    (h1 : ∀ i, Ok i → 1 ≤ c i) (hI : ∀ i, Ok i → size i ≤ b)
    (hS : ∀ i s, Ok i → Spec i s → size s ≤ b)
    (h : ∀ i, Ok i → Ends step Ok Spec c i (c i - 1) []) {i : I} (hi : Ok i) (hn : c i ≤ n) (s₀ : S) :
    Spec i (solve step n b i s₀) := by
  obtain ⟨t, s, ht, hs, e⟩ := Stack.solve_frame h1 hI hS h (c i) i le_rfl hi []
    (fun f hf => by simp at hf) (by simpa [Stack.weight] using hn)
  have e' : Stack.moveB step n b ([], some s) = ([], some s) :=
    Stack.moveB_eq rfl (fun f hf => by simp at hf) (by simp [Stack.weight]) fun s' e => by
      obtain rfl : s = s' := by simpa using e
      exact hS i s hi hs
  have : 3 * n = (3 * n - t) + t := by omega
  rw [solve, this, Function.iterate_add_apply, e, Function.iterate_fixed e']
  exact hs

omit [Enc I] [Enc S] in
/-- `Hist step Spec i js as`: for `i` the questions `js` were asked, in this order, and got the right
answers `as`. -/
inductive Hist (step : I → List S → Option I × S) (Spec : I → S → Prop) (i : I) :
    List I → List S → Prop
  | nil : Hist step Spec i [] []
  | snoc {js : List I} {as : List S} {j : I} {s : S} (h : Hist step Spec i js as)
      (hj : (step i as).1 = some j) (hs : Spec j s) : Hist step Spec i (js ++ [j]) (as ++ [s])

omit [Enc I] [Enc S] in
/-- `Ends`, if it is known what `step` does after every history. -/
theorem Ends.of_hist {i : I} (h1 : ∀ i, Ok i → 1 ≤ c i) (hc : 1 ≤ c i)
    (h : ∀ js as, Hist step Spec i js as → match step i as with
      | (some j, _) => Ok j ∧ 1 + (js.map c).sum + c j ≤ c i
      | (none, s) => Spec i s) : Ends step Ok Spec c i (c i - 1) [] := by
  have key : ∀ m js as, Hist step Spec i js as → 1 + (js.map c).sum + m = c i →
      Ends step Ok Spec c i m as := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro js as hh hm
      have h' := h js as hh
      rcases e : step i as with ⟨_ | j, s⟩
      · rw [e] at h'; exact .done e h'
      · rw [e] at h'
        have := h1 j h'.1
        have := h'.2
        refine .ask j (m - c j) (by rw [e]) h'.1 (by omega) fun s hs =>
          ih _ (by omega) _ _ (hh.snoc (by rw [e]) hs) ?_
        rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        omega
  exact key _ [] [] .nil (by simp; omega)

/-- `solve_right`, if it is known what `step` does after every history. -/
theorem solve_right_hist (Ok : I → Prop) (Spec : I → S → Prop) (c : I → ℕ) {n b : ℕ}
    (h1 : ∀ i, Ok i → 1 ≤ c i) (hI : ∀ i, Ok i → size i ≤ b)
    (hS : ∀ i s, Ok i → Spec i s → size s ≤ b)
    (h : ∀ i, Ok i → ∀ js as, Hist step Spec i js as → match step i as with
      | (some j, _) => Ok j ∧ 1 + (js.map c).sum + c j ≤ c i
      | (none, s) => Spec i s) {i : I} (hi : Ok i) (hn : c i ≤ n) (s₀ : S) :
    Spec i (solve step n b i s₀) :=
  solve_right Ok Spec c h1 hI hS (fun i hi => .of_hist h1 (h1 i hi) (h i hi)) hi hn s₀

end Right

/-! ### All questions known at once -/

section Parts

omit [Enc I] [Enc S] in
/-- The step that asks all questions `sub i`, one after the other, and makes the answer of the answers
with `join i`. -/
def parts (sub : I → List I) (join : I → List S → S) (i : I) (as : List S) : Option I × S :=
  ((sub i)[as.length]?, join i as)

@[fun_prop]
protected theorem Poly.parts {sub : α → I → List I} {join : α → I → List S → S} {i : α → I}
    {as : α → List S}
    (hsub : Poly fun p : α × I => sub p.1 p.2)
    (hjoin : Poly fun p : α × I × List S => join p.1 p.2.1 p.2.2) (hi : Poly i) (has : Poly as) :
    Poly fun a => Algorithm.parts (sub a) (join a) (i a) (as a) :=
  ((hsub.comp (Poly.id.pair hi)).list_getElem? has.list_length).pair
    (hjoin.comp (Poly.id.pair (hi.pair has)))

/-- **The recursion with parts is right.** -/
theorem solve_parts {sub : I → List I} {join : I → List S → S} (Ok : I → Prop) (Spec : I → S → Prop)
    (c : I → ℕ) {n b : ℕ} (hI : ∀ i, Ok i → size i ≤ b) (hS : ∀ i s, Ok i → Spec i s → size s ≤ b)
    (h1 : ∀ i, Ok i → ∀ j ∈ sub i, Ok j) (h2 : ∀ i, Ok i → ((sub i).map c).sum + 1 ≤ c i)
    (h3 : ∀ i, Ok i → ∀ as, List.Forall₂ Spec (sub i) as → Spec i (join i as)) {i : I} (hi : Ok i)
    (hn : c i ≤ n) (s₀ : S) : Spec i (solve (parts sub join) n b i s₀) := by
  refine solve_right Ok Spec c (fun i hi => by have := h2 i hi; omega) hI hS (fun i hi => ?_) hi hn s₀
  have := h2 i hi
  refine .asks (sub i) 0 (fun as' _ => rfl) (h1 i hi) (by omega) fun as' h' => ?_
  refine .done (s := join i as') ?_ (h3 i hi as' h')
  rw [List.nil_append, parts, List.getElem?_eq_none h'.length_eq.le]

end Parts

end Algorithm
