module

public import Algorithm.Ears
public import Algorithm.WaysOK
public import Plane.Pieces

/-!
# The list of the triangles is a triangulation

Not needed to read the final theorem.  `Has c l W`: the list `l` holds the numbers of the edges in `W`.  In
these words the tests of `Algorithm/Ears.lean` are the conditions of `Pick` (`picks_ok`, `picks_mem`), the
cut is `peelW` (`cut_ok`), and `m` steps give `m` triangles or use up all edges (`run_ok`).  `triang_ok`: the
list of the triangles is a `Tiling` of the region.
-/

@[expose] public section

open Filter

namespace Algorithm

open Corners

theorem mem_cutW {W : List (ℕ × ℕ)} {v w z : ℕ} {e : ℕ × ℕ} : e ∈ cutW W (v, w, z) ↔
    (e ∈ W ∧ e ≠ (v, w) ∧ e ≠ (w, z) ∧ e ≠ (z, v)) ∨
    (e = (z, w) ∧ (w, z) ∉ W) ∨ (e = (v, z) ∧ (z, v) ∉ W) := by
  simp only [cutW, List.mem_append, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false,
    Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not, decide_eq_true_iff, and_assoc, ne_eq]
  constructor
  · rintro (h | ⟨rfl | rfl, h⟩)
    · exact .inl h
    · exact .inr (.inl ⟨rfl, h⟩)
    · exact .inr (.inr ⟨rfl, h⟩)
  · rintro (h | ⟨rfl, h⟩ | ⟨rfl, h⟩)
    · exact .inl h
    · exact .inr ⟨.inl rfl, h⟩
    · exact .inr ⟨.inr rfl, h⟩

/-- the list `l` holds the numbers of the edges in `W` -/
def Has {V : Type} (c : V → ℕ) (l : List (ℕ × ℕ)) (W : Finset (V × V)) : Prop :=
  ∀ e, e ∈ l ↔ ∃ d ∈ W, e = (c d.1, c d.2)

section
variable {V : Type} {c : V → ℕ} {l : List (ℕ × ℕ)} {W : Finset (V × V)}

theorem Has.mem_iff (h : Has c l W) (hc : Function.Injective c) (a b : V) :
    (c a, c b) ∈ l ↔ (a, b) ∈ W := by
  rw [h]
  constructor
  · rintro ⟨⟨a', b'⟩, hd, e⟩
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    obtain rfl := hc e1
    obtain rfl := hc e2
    exact hd
  · intro hd; exact ⟨(a, b), hd, rfl⟩

theorem Has.all_iff (h : Has c l W) (f : ℕ × ℕ → Bool) :
    l.all f = true ↔ ∀ d ∈ W, f (c d.1, c d.2) = true := by
  rw [List.all_eq_true]
  constructor
  · intro h1 d hd; exact h1 _ ((h _).2 ⟨d, hd, rfl⟩)
  · intro h1 e he
    obtain ⟨d, hd, rfl⟩ := (h e).1 he
    exact h1 d hd

theorem Has.on_iff (h : Has c l W) (hc : Function.Injective c) (a : V) :
    onW l (c a) = true ↔ On W a := by
  rw [onW, List.any_eq_true]
  constructor
  · rintro ⟨e, he, e1⟩
    obtain ⟨⟨a', b⟩, hd, rfl⟩ := (h e).1 he
    obtain rfl : a' = a := hc (of_decide_eq_true e1)
    exact ⟨b, hd⟩
  · rintro ⟨b, hb⟩
    exact ⟨_, (h.mem_iff hc a b).2 hb, decide_eq_true rfl⟩

theorem cut_ok [DecidableEq V] (hc : Function.Injective c) (h : Has c l W) (v w x : V) :
    Has c (cutW l (c v, c w, c x)) (peelW W v w x) := by
  have e1 : ∀ a b a' b' : V, (c a, c b) = (c a', c b') ↔ (a, b) = (a', b') := by
    intro a b a' b'; simp only [Prod.mk.injEq, hc.eq_iff]
  have h0 : ∀ a b : V, (c a, c b) ∈ cutW l (c v, c w, c x) ↔ (a, b) ∈ peelW W v w x := by
    intro a b
    rw [mem_cutW, mem_peelW, h.mem_iff hc, h.mem_iff hc, h.mem_iff hc]
    simp only [ne_eq, e1]
  intro e
  constructor
  · intro he
    obtain ⟨a, b, rfl⟩ : ∃ a b, e = (c a, c b) := by
      rcases mem_cutW.1 he with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
      · obtain ⟨d, _, rfl⟩ := (h e).1 h1; exact ⟨d.1, d.2, rfl⟩
      · exact ⟨x, w, h1⟩
      · exact ⟨v, x, h1⟩
    exact ⟨(a, b), (h0 a b).1 he, rfl⟩
  · rintro ⟨d, hd, rfl⟩; exact (h0 d.1 d.2).2 hd

end

/-! ## The tests are the conditions of `Pick` -/

section
variable {V : Type} {K : List Pt} {p : V → Pt} {c : V → ℕ} {z : List ℕ} {l : List (ℕ × ℕ)}
  {W : Finset (V × V)}

theorem Num.not_lX (hN : Num K p c) (a b : V) :
    (!Algorithm.lX (inputOf z K) (c a) (c b)) = true ↔ (p b).1 ≤ (p a).1 :=
  (bnot_iff (hN.lX_iff a b)).trans not_lt

theorem Num.not_lY (hN : Num K p c) (a b : V) :
    (!Algorithm.lY (inputOf z K) (c a) (c b)) = true ↔ (p b).2 ≤ (p a).2 :=
  (bnot_iff (hN.lY_iff a b)).trans not_lt

/-- "not strictly to the right" is asked with the two last corners exchanged -/
theorem Num.not_tri (hN : Num K p c) (a b x : V) :
    (!Algorithm.tn (inputOf z K) (c a) (c x) (c a) (c b)) = true ↔ 0 ≤ ccw (p a) (p b) (p x) := by
  rw [bnot_iff (hN.tri_iff a x b), not_lt,
    show ccw (p a) (p x) (p b) = - ccw (p a) (p b) (p x) by simp only [ccw]; ring, neg_nonpos]

theorem Num.eq_iff (hN : Num K p c) (a b : V) : decide (c a = c b) = true ↔ a = b :=
  decide_eq_true_iff.trans hN.inj.eq_iff

theorem inT_iff (hN : Num K p c) (a b d x : V) :
    inT (inputOf z K) (c a) (c b) (c d) (c x) = true ↔ p x ∈ CTri (p a) (p b) (p d) := by
  unfold inT
  rw [Bool.and_eq_true, Bool.and_eq_true, and_assoc]
  exact and_congr (hN.not_tri a b x) (and_congr (hN.not_tri b d x) (hN.not_tri d a x))

theorem isV_iff (hN : Num K p c) (h : Has c l W) (v : V) :
    isV (inputOf z K) l (c v) = true ↔ First p W v := by
  unfold isV
  rw [Bool.and_eq_true, h.on_iff hN.inj, h.all_iff]
  simp only [Bool.or_eq_true, Bool.and_eq_true, hN.lX_iff, hN.not_lX, hN.not_lY]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun x ⟨y, hy⟩ => ?_⟩
    rcases h2 (x, y) hy with h3 | ⟨h3, h4⟩
    · exact .inl h3
    · rcases h3.lt_or_eq with h5 | h5
      · exact .inl h5
      · exact .inr ⟨h5, h4⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun d hd => ?_⟩
    rcases h2 d.1 ⟨d.2, hd⟩ with h3 | ⟨h3, h4⟩
    · exact .inl h3
    · exact .inr ⟨h3.le, h4⟩

theorem isU_iff (hN : Num K p c) (h : Has c l W) (v w u : V) :
    isU (inputOf z K) l (c v) (c w) (c u) = true ↔ 0 < ccw (p v) (p w) (p u) ∧
      ∀ y, ((v, y) ∈ W ∨ (y, v) ∈ W) → 0 < ccw (p v) (p w) (p y) → 0 ≤ ccw (p v) (p u) (p y) := by
  have key : ∀ x y : V, (!decide (c x = c v) || !tn (inputOf z K) (c v) (c w) (c v) (c y) ||
      !tn (inputOf z K) (c v) (c y) (c v) (c u)) = true ↔
      (x = v → 0 < ccw (p v) (p w) (p y) → 0 ≤ ccw (p v) (p u) (p y)) := by
    intro x y
    rw [Bool.or_eq_true, Bool.or_eq_true, hN.not_tri v u y, bnot_iff (hN.tri_iff v w y),
      bnot_iff (hN.eq_iff x v)]
    tauto
  unfold isU
  rw [Bool.and_eq_true, hN.tri_iff, h.all_iff]
  refine and_congr Iff.rfl ⟨fun h1 y hy => ?_, fun h1 ⟨a, b⟩ hd => ?_⟩
  · rcases hy with hy | hy
    · exact (key v y).1 (Bool.and_eq_true_iff.1 (h1 _ hy)).1 rfl
    · exact (key v y).1 (Bool.and_eq_true_iff.1 (h1 _ hy)).2 rfl
  · exact Bool.and_eq_true_iff.2 ⟨(key a b).2 fun e => h1 b (.inl (by rw [← e]; exact hd)),
      (key b a).2 fun e => h1 a (.inr (by rw [← e]; exact hd))⟩

theorem isZ_iff (hN : Num K p c) (hp : Function.Injective p) (h : Has c l W) (v w u x : V) :
    isZ (inputOf z K) l (c v) (c w) (c u) (c x) = true ↔
      x ≠ v ∧ x ≠ w ∧ p x ∈ CTri (p v) (p w) (p u) ∧
      ∀ y, On W y → y ≠ v → y ≠ w → p y ∈ CTri (p v) (p w) (p u) →
        ccw (p w) (p x) (p y) ≤ 0 ∧ (p y ∈ CTri (p v) (p w) (p x) → p y = p x) := by
  have key : ∀ y : V, (decide (c y = c v) || decide (c y = c w) ||
      !inT (inputOf z K) (c v) (c w) (c u) (c y) ||
      (!tn (inputOf z K) (c w) (c x) (c w) (c y) &&
        (decide (c y = c x) || !inT (inputOf z K) (c v) (c w) (c x) (c y)))) = true ↔
      (y ≠ v → y ≠ w → p y ∈ CTri (p v) (p w) (p u) →
        ccw (p w) (p x) (p y) ≤ 0 ∧ (p y ∈ CTri (p v) (p w) (p x) → p y = p x)) := by
    intro y
    simp only [Bool.or_eq_true, Bool.and_eq_true, hN.eq_iff]
    rw [bnot_iff (inT_iff hN v w u y), bnot_iff (inT_iff hN v w x y), bnot_iff (hN.tri_iff w x y),
      not_lt, hp.eq_iff]
    tauto
  unfold isZ
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, and_assoc, and_assoc, h.all_iff]
  refine and_congr (bnot_iff (hN.eq_iff x v)) (and_congr (bnot_iff (hN.eq_iff x w))
    (and_congr (inT_iff hN v w u x) ⟨fun h1 y ⟨b, hb⟩ => (key y).1 (h1 (y, b) hb),
      fun h1 d hd => (key d.1).2 (h1 d.1 ⟨d.2, hd⟩)⟩))

variable [Fintype V] [DecidableEq V]

/-- every triangle in the list is a choice as in `Pick` -/
theorem picks_ok (hN : Num K p c) (hW : Rim p W) (h : Has c l W) {t : Tri}
    (ht : t ∈ picks (inputOf z K) K.length l) :
    ∃ v w u x, t = (c v, c w, c x) ∧ Pick p W v w u x := by
  obtain ⟨v', hv, w', hw, u', hu, x', hx, rfl, h1, h2, h3, h4, h5, h6⟩ := mem_picks.1 ht
  obtain ⟨v, rfl⟩ := hN.surj v' hv
  obtain ⟨w, rfl⟩ := hN.surj w' hw
  obtain ⟨u, rfl⟩ := hN.surj u' hu
  obtain ⟨x, rfl⟩ := hN.surj x' hx
  rw [h.mem_iff hN.inj] at h2 h3
  obtain ⟨h7, h8⟩ := (isU_iff hN h v w u).1 h4
  obtain ⟨a1, a2, a3, a4⟩ := (isZ_iff hN hW.inj h v w u x).1 h6
  exact ⟨v, w, u, x, rfl, (isV_iff hN h v).1 h1, h2, h3, h7, h8, (h.on_iff hN.inj x).1 h5,
    a1, a2, a3, a4⟩

/-- every choice as in `Pick` is in the list -/
theorem picks_mem (hN : Num K p c) (hp : Function.Injective p) (h : Has c l W) {v w u x : V}
    (P : Pick p W v w u x) : (c v, c w, c x) ∈ picks (inputOf z K) K.length l :=
  mem_picks.2 ⟨c v, hN.lt v, c w, hN.lt w, c u, hN.lt u, c x, hN.lt x, rfl,
    (isV_iff hN h v).2 P.first, (h.mem_iff hN.inj v w).2 P.vw, (h.mem_iff hN.inj u v).2 P.uv,
    (isU_iff hN h v w u).2 ⟨P.pos, P.next⟩, (h.on_iff hN.inj x).2 P.on,
    (isZ_iff hN hp h v w u x).2 ⟨P.zv, P.zw, P.inside, P.near⟩⟩

end

/-! ## The triangles as a tiling -/

/-- the numbers of the corners of a triangle -/
def tc {V : Type} (c : V → ℕ) (t : V × V × V) : Tri := (c t.1, c t.2.1, c t.2.2)

section
variable {V : Type} [Fintype V] [DecidableEq V] {p : V → Pt} {W : Finset (V × V)}

/-- the triangles of `T` are those in the list `L`, each once -/
structure IsT (T : Tiling p W) (L : List (V × V × V)) : Prop where
  nodup : (L.flatMap sd).Nodup
  mem : ∀ d, d ∈ L.flatMap sd ↔ d ∈ T.D
  th : ∀ t ∈ L, T.th (t.1, t.2.1) = t.2.2 ∧ T.th (t.2.1, t.2.2) = t.1 ∧ T.th (t.2.2, t.1) = t.2.1

omit [Fintype V] in
theorem mem_triW {v w x : V} {d : V × V} : d ∈ triW v w x ↔ d ∈ sd (v, w, x) := by
  simp [triW, sd]

/-- an ear is put back -/
theorem isT_cons (h : Rim p W) {v w x : V} (E : Ear p W v w x) (T' : Tiling p (peelW W v w x)) :
    ∃ T : Tiling p W, T.D.card = T'.D.card + 3 ∧ ∀ L, IsT T' L → IsT T ((v, w, x) :: L) := by
  obtain ⟨T, e1, e2, t1, t2, t3, hd⟩ := T'.add' h E
  obtain ⟨n1, n2, n3⟩ := E.ne
  have k1 : ((v, w) : V × V) ≠ (w, x) := fun e => n1 (congrArg Prod.fst e)
  have k2 : ((v, w) : V × V) ≠ (x, v) := fun e => n3 (congrArg Prod.fst e).symm
  have k3 : ((w, x) : V × V) ≠ (x, v) := fun e => n2 (congrArg Prod.fst e)
  refine ⟨T, ?_, fun L hL => ⟨?_, fun d => ?_, fun t ht => ?_⟩⟩
  · rw [e1, Finset.card_union_of_disjoint hd]
    congr 1
    exact Finset.card_eq_three.2 ⟨_, _, _, k1, k2, k3, rfl⟩
  · rw [List.flatMap_cons]
    refine List.Nodup.append (by simp [sd, k1, k2, k3]) hL.nodup fun d h1 h2 => ?_
    exact Finset.disjoint_left.1 hd ((hL.mem d).1 h2) (mem_triW.2 h1)
  · rw [List.flatMap_cons, List.mem_append, hL.mem, e1, Finset.mem_union, mem_triW, or_comm]
  · rcases List.mem_cons.1 ht with rfl | ht
    · exact ⟨t1, t2, t3⟩
    · have hm : ∀ d ∈ sd t, T.th d = T'.th d := fun d hd =>
        e2 d ((hL.mem d).1 (List.mem_flatMap.2 ⟨t, ht, hd⟩))
      rw [hm _ (by simp [sd]), hm _ (by simp [sd]), hm _ (by simp [sd])]
      exact hL.th t ht

variable {K : List Pt} {c : V → ℕ} {z : List ℕ}

/-- **`m` steps**: they cut off `m` triangles, or nothing is left.  A tiling of the rest and these triangles
make a tiling of the whole. -/
theorem run_ok (hN : Num K p c) (m : ℕ) : ∀ {W : Finset (V × V)} {l : List (ℕ × ℕ)} (acc : List Tri),
    Rim p W → Has c l W → ∃ (L : List (V × V × V)) (W' : Finset (V × V)) (l' : List (ℕ × ℕ)),
      (peel1 (inputOf z K) K.length)^[m] (l, acc) = (l', acc ++ L.map (tc c)) ∧ Rim p W' ∧
      (W' = ∅ ∨ L.length = m) ∧ ∀ T' : Tiling p W', ∃ T : Tiling p W,
        T.D.card = T'.D.card + 3 * L.length ∧ ∀ L', IsT T' L' → IsT T (L ++ L') := by
  induction m with
  | zero => intro W l acc h _; exact ⟨[], W, l, by simp, h, .inr rfl, fun T => ⟨T, by simp, fun L' hL => hL⟩⟩
  | succ m ih =>
    intro W l acc h hl
    rcases W.eq_empty_or_nonempty with rfl | hW
    · have h0 : picks (inputOf z K) K.length l = [] := by
        rw [List.eq_nil_iff_forall_not_mem]; intro t ht
        obtain ⟨v, w, u, x, -, P⟩ := picks_ok hN h hl ht
        exact absurd P.vw (Finset.notMem_empty _)
      have h1 : peel1 (inputOf z K) K.length (l, acc) = (l, acc) := by simp only [peel1, h0]
      refine ⟨[], ∅, l, ?_, h, .inl rfl, fun T => ⟨T, by simp, fun L' hL => hL⟩⟩
      rw [Function.iterate_fixed h1]; simp
    · obtain ⟨v0, w0, u0, x0, P0⟩ := h.exists_pick hW
      obtain ⟨t, r, ht⟩ := List.exists_cons_of_ne_nil
        (List.ne_nil_of_mem (picks_mem (z := z) hN h.inj hl P0))
      obtain ⟨v, w, u, x, rfl, P⟩ := picks_ok hN h hl (t := t) (by rw [ht]; exact List.mem_cons_self)
      have h1 : peel1 (inputOf z K) K.length (l, acc) =
          (cutW l (c v, c w, c x), acc ++ [(c v, c w, c x)]) := by simp only [peel1, ht]
      have E := P.ear h
      obtain ⟨L, W', l', e1, h2, h3, h4⟩ :=
        ih (acc ++ [(c v, c w, c x)]) (h.peel E) (cut_ok hN.inj hl v w x)
      refine ⟨(v, w, x) :: L, W', l', ?_, h2, h3.imp id fun e => by rw [List.length_cons, e], fun T' => ?_⟩
      · rw [Function.iterate_succ_apply, h1, e1]; simp [tc]
      · obtain ⟨T1, c1, k1⟩ := h4 T'
        obtain ⟨T, c2, k2⟩ := isT_cons h E T1
        exact ⟨T, by rw [c2, c1, List.length_cons]; ring, fun L' hL => k2 _ (k1 _ hL)⟩

end

/-! ## The triangles of the region -/

variable {h : ℕ} {C : Fin (h + 1) → Polygon}

theorem card_cor : Fintype.card (Cor C) = ∑ i, (C i).N := by
  rw [Fintype.card_sigma]
  exact Finset.sum_congr rfl fun i _ => ZMod.card _

/-- **`triang` is a triangulation of the region.** -/
theorem triang_ok {P : Set Pt} (hR : IsRegion C P) : ∃ O : Loops (Cor C), O.p = pt C ∧
    (∀ v, (O.σ v).1 = v.1) ∧ O.Same (fun u v => u.1 = v.1) ∧
    (∀ᶠ x in Al, (x ∈ P → wind O.p (ind (O.W Finset.univ)) x = 1) ∧
      (x ∉ P → wind O.p (ind (O.W Finset.univ)) x = 0)) ∧
    Rim O.p (O.W Finset.univ) ∧ ∃ (T : Tiling O.p (O.W Finset.univ)) (L : List (Cor C × Cor C × Cor C)),
      IsT T L ∧ triang (input C) = L.map (tc num) := by
  obtain ⟨O, hp, h1, h2, hw, hr, hs⟩ := ways_ok hR
  have hN : Num (corners C) O.p num := by rw [hp]; exact num_ok
  have hn : (input C).1.sum = (corners C).length := by rw [sum_input, length_corners]
  have h3 : Has num (edgL (input C)) (O.W Finset.univ) := by
    intro e
    simp only [edgL, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨k, hk, rfl⟩
      obtain ⟨v, rfl⟩ := hN.surj k (by rw [← hn]; exact hk)
      exact ⟨(v, O.σ v), O.mem_W.2 ⟨Finset.mem_univ _, rfl⟩, by rw [hs]⟩
    · rintro ⟨⟨a, b⟩, hd, rfl⟩
      obtain ⟨-, rfl⟩ := O.mem_W.1 hd
      exact ⟨num a, by rw [hn]; exact hN.lt a, by rw [hs]⟩
  obtain ⟨L, W', l', e1, h4, h5, h6⟩ := run_ok (z := (List.finRange (h + 1)).map fun i => (C i).N) hN
    ((corners C).length + 2 * (h + 1)) [] hr h3
  have hI : ∀ v, O.σ v ∈ (Finset.univ : Finset (Cor C)) ↔ v ∈ (Finset.univ : Finset (Cor C)) := by simp
  -- there are fewer than `n + 2 (h + 1)` triangles, so nothing is left
  have h8 : W' = ∅ := by
    rcases h5 with h5 | h5
    · exact h5
    by_contra hne
    obtain ⟨⟨a, b⟩, hab⟩ := Finset.ne_empty_iff_nonempty.1 hne
    obtain ⟨T'⟩ := h4.tiling
    obtain ⟨T, c1, -⟩ := h6 T'
    have h9 : 0 < T'.D.card := by
      have h10 := T'.bal a b
      rw [h4.net_one hab] at h10
      rcases net_ind_ne (W := T'.D) (by rw [h10]; exact one_ne_zero) with h11 | h11 <;>
        exact Finset.card_pos.2 ⟨_, h11⟩
    have h7 := T.count_pieces hI hr (fun v => v.1) h1 h2
    have h12 : (Finset.univ.image fun v : Cor C => v.1).card ≤ h + 1 :=
      (Finset.card_le_univ _).trans (by simp)
    rw [Finset.card_univ, card_cor, ← length_corners] at h7
    omega
  subst h8
  let T0 : Tiling O.p (∅ : Finset (Cor C × Cor C)) :=
    ⟨∅, fun d => d.1, by simp, by simp, fun _ _ => rfl, by simp⟩
  obtain ⟨T, -, k1⟩ := h6 T0
  refine ⟨O, hp, h1, h2, hw, hr, T, L, ?_, ?_⟩
  · have := k1 [] ⟨List.nodup_nil, by simp [T0], by simp⟩
    rwa [List.append_nil] at this
  · unfold triang
    rw [hn, length_input_fst]
    exact congrArg Prod.snd e1

end Algorithm
