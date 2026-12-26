module

public import Corners.Core.Comps
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Find
public import Mathlib.Tactic.ByContra
public import Mathlib.Tactic.Linarith

/-! # A complex to which no reduction applies

`M : Min ν r S d k` says that no reduction (`Red.lean`) applies to `S`, with the root `d` and the number `k`, nor to
any complex that is reached from `S` by at most `ν` allowed flips. A smallest counterexample to Theorem 2.8 has
this property, but `M` does not say that `S` is a counterexample; the program looks for such complexes. This file
proves the first properties:

* `Base.two_exits`: Lemma 4.2, every part has at least two links to the rest;
* `Base.no_leaf`, `Base.two_lines`, `Base.conn_of_exits`: Corollary 4.3(a), (b), (c);
* `Base.no_am`, `Base.dm_le_one`: Lemma 4.4, no demand at a vertex and at most one on a
  wall;
* `Min.no_double`, `Min.ends_ne`: Lemma 4.5(a), no two links have the same ends, and no
  side joins a vertex to itself. -/

@[expose] public section

noncomputable section

namespace Corners
namespace Reg

/-! ## Demands on one dart; the root of a part -/
section Wish
variable {D : Type} [DecidableEq D] {t p : D} {m : ℕ} {B : Finset D}

/-- `m` demands on the dart `t` -/
def wishAt (t : D) (m : ℕ) : D → ℕ := fun p => if p = t then m else 0

theorem wishAt_self : wishAt t m t = m := by
  show (if t = t then m else 0) = m
  exact ite_eq_left rfl

theorem wishAt_eq (h : 0 < wishAt t m p) : p = t := by
  by_contra h1
  have h2 : (if p = t then m else 0) = 0 := ite_eq_right h1
  have h3 : wishAt t m p = 0 := h2
  omega

theorem wishAt_sum (ht : t ∈ B) : ∑ p ∈ B, wishAt t m p = m := by
  have h1 : ∑ p ∈ B, (if p = t then m else 0) = if t ∈ B then m else 0 :=
    Finset.sum_ite_eq' B t fun _ => m
  have h2 : (if t ∈ B then m else 0) = m := ite_eq_left ht
  exact h1.trans h2

/-- a root for a part: `d` if `d` lies in it, otherwise any dart -/
theorem exists_wanted (d : D) (hne : B.Nonempty) : ∃ e ∈ B, d ∈ B → e = d := by
  by_cases h : d ∈ B
  · exact ⟨d, h, fun _ => rfl⟩
  · obtain ⟨x, hx⟩ := hne
    exact ⟨x, hx, fun h1 => absurd h1 h⟩

end Wish

/-! ## One triangle -/

/-- Pure counting for one triangle: the vertices `p0 p1 p2` carry `a0 a1 a2` demands, and the walls
`p0 p1`, `p1 p2`, `p2 p0` carry `e0 e1 e2`. If 1, the demands on the walls, and twice the demands at
the vertices are together at most `3 k`, then there are at most `k` vertices, at least one of them a
vertex of the triangle, that satisfy all these demands. -/
theorem tri_guards {V : Type} (p0 p1 p2 : V) (e0 e1 e2 a0 a1 a2 k : ℕ)
    (h : 1 + (e0 + e1 + e2) + 2 * (a0 + a1 + a2) ≤ 3 * k) :
    ∃ G : Finset V, G.card ≤ k ∧ (p0 ∈ G ∨ p1 ∈ G ∨ p2 ∈ G) ∧
      (0 < e0 → p0 ∈ G ∨ p1 ∈ G) ∧ (0 < e1 → p1 ∈ G ∨ p2 ∈ G) ∧ (0 < e2 → p2 ∈ G ∨ p0 ∈ G) ∧
      (0 < a0 → p0 ∈ G) ∧ (0 < a1 → p1 ∈ G) ∧ (0 < a2 → p2 ∈ G) := by
  classical
  have no : ∀ {n : ℕ} {P : Prop}, n = 0 → 0 < n → P := by
    intro n P h1 h2
    exfalso
    omega
  rcases (by omega : k = 1 ∨ k = 2 ∨ 3 ≤ k) with hk | hk | hk
  · -- one guard
    rcases (by omega : (e1 = 0 ∧ a1 = 0 ∧ a2 = 0) ∨ (e2 = 0 ∧ a0 = 0 ∧ a2 = 0) ∨
      (e0 = 0 ∧ a0 = 0 ∧ a1 = 0)) with ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩
    · have m0 : p0 ∈ ({p0} : Finset V) := Finset.mem_singleton_self p0
      have hc : ({p0} : Finset V).card ≤ k := by
        rw [Finset.card_singleton]
        omega
      exact ⟨{p0}, hc, Or.inl m0, fun _ => Or.inl m0, no c1, fun _ => Or.inr m0, fun _ => m0,
        no c2, no c3⟩
    · have m1 : p1 ∈ ({p1} : Finset V) := Finset.mem_singleton_self p1
      have hc : ({p1} : Finset V).card ≤ k := by
        rw [Finset.card_singleton]
        omega
      exact ⟨{p1}, hc, Or.inr (Or.inl m1), fun _ => Or.inr m1, fun _ => Or.inl m1, no c1, no c2,
        fun _ => m1, no c3⟩
    · have m2 : p2 ∈ ({p2} : Finset V) := Finset.mem_singleton_self p2
      have hc : ({p2} : Finset V).card ≤ k := by
        rw [Finset.card_singleton]
        omega
      exact ⟨{p2}, hc, Or.inr (Or.inr m2), no c1, fun _ => Or.inr m2, fun _ => Or.inl m2, no c2,
        no c3, fun _ => m2⟩
  · -- two guards: one vertex carries no demand
    rcases (by omega : a0 = 0 ∨ a1 = 0 ∨ a2 = 0) with c | c | c
    · have m1 : p1 ∈ ({p1, p2} : Finset V) := Finset.mem_insert_self p1 {p2}
      have m2 : p2 ∈ ({p1, p2} : Finset V) :=
        Finset.mem_insert_of_mem (Finset.mem_singleton_self p2)
      have hc : ({p1, p2} : Finset V).card ≤ k := by
        have h1 : ({p1, p2} : Finset V).card ≤ 2 := Finset.card_le_two
        omega
      exact ⟨{p1, p2}, hc, Or.inr (Or.inl m1), fun _ => Or.inr m1, fun _ => Or.inl m1,
        fun _ => Or.inl m2, no c, fun _ => m1, fun _ => m2⟩
    · have m0 : p0 ∈ ({p0, p2} : Finset V) := Finset.mem_insert_self p0 {p2}
      have m2 : p2 ∈ ({p0, p2} : Finset V) :=
        Finset.mem_insert_of_mem (Finset.mem_singleton_self p2)
      have hc : ({p0, p2} : Finset V).card ≤ k := by
        have h1 : ({p0, p2} : Finset V).card ≤ 2 := Finset.card_le_two
        omega
      exact ⟨{p0, p2}, hc, Or.inl m0, fun _ => Or.inl m0, fun _ => Or.inr m2, fun _ => Or.inl m2,
        fun _ => m0, no c, fun _ => m2⟩
    · have m0 : p0 ∈ ({p0, p1} : Finset V) := Finset.mem_insert_self p0 {p1}
      have m1 : p1 ∈ ({p0, p1} : Finset V) :=
        Finset.mem_insert_of_mem (Finset.mem_singleton_self p1)
      have hc : ({p0, p1} : Finset V).card ≤ k := by
        have h1 : ({p0, p1} : Finset V).card ≤ 2 := Finset.card_le_two
        omega
      exact ⟨{p0, p1}, hc, Or.inl m0, fun _ => Or.inl m0, fun _ => Or.inl m1, fun _ => Or.inr m0,
        fun _ => m0, fun _ => m1, no c⟩
  · -- all three vertices
    have m0 : p0 ∈ ({p0, p1, p2} : Finset V) := Finset.mem_insert_self p0 {p1, p2}
    have m1 : p1 ∈ ({p0, p1, p2} : Finset V) :=
      Finset.mem_insert_of_mem (Finset.mem_insert_self p1 {p2})
    have m2 : p2 ∈ ({p0, p1, p2} : Finset V) :=
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self p2))
    have hc : ({p0, p1, p2} : Finset V).card ≤ k := by
      have h1 : ({p0, p1, p2} : Finset V).card ≤ 3 := Finset.card_le_three
      omega
    exact ⟨{p0, p1, p2}, hc, Or.inl m0, fun _ => Or.inl m0, fun _ => Or.inl m1, fun _ => Or.inl m2,
      fun _ => m0, fun _ => m1, fun _ => m2⟩

section One
variable {D V : Type} [DecidableEq D] {S : Reg D V} {r : Rule V} {x : D}

/-- **One triangle**: at most `k` of its vertices satisfy all demands, at least one if there is no demand. This is
the first step of the proof of Lemma 4.2 -/
theorem one_guards {k : ℕ} (h : S.OK) (hx : x ∈ S.A) (hA : S.tri x = S.A) (hk : S.val6 ≤ 18 * k + 6) :
    ∃ G : Finset V, G.card ≤ k ∧ (∀ v ∈ G, ∃ y ∈ S.A, S.org y = v) ∧ (∀ y ∈ S.A, S.Hit G y) ∧
      (∀ y ∈ S.A, 0 < S.dm y → S.org y ∈ G ∨ S.dst y ∈ G) ∧ ∀ y ∈ S.A, 0 < S.am y → S.org y ∈ G := by
  classical
  obtain ⟨ln, o, hP⟩ := h
  have hg : S.Glued := hP.toGlued
  have hin : ∀ y ∈ S.A, y ∈ S.tri x := by
    intro y hy
    rw [hA]
    exact hy
  -- no link
  have hno : ∀ y ∈ S.A, ¬ S.Link y := fun y hy hl =>
    hP.lk_not_mem_tri' hx (hin y hy) hl (hin (S.lk y) hl.2.1)
  have hW : S.W = S.A := by
    ext y
    constructor
    · intro hy
      exact (mem_W.1 hy).1
    · intro hy
      exact mem_W.2 ⟨hy, hno y hy⟩
  have hc : S.A.card = 3 := by
    rw [← hA]
    exact hg.tri_card hx
  have e1 : ∑ y ∈ S.A, S.dm y = S.dm x + S.dm (S.nx x) + S.dm (S.pv x) := by
    rw [← hA]
    exact Eul.sum_tri hg hx S.dm
  have e2 : ∑ y ∈ S.A, S.am y = S.am x + S.am (S.nx x) + S.am (S.pv x) := by
    rw [← hA]
    exact Eul.sum_tri hg hx S.am
  have hv : S.val6 = S.A.card + 3 * S.W.card + 6 * (∑ y ∈ S.A, S.dm y) +
      12 * (∑ y ∈ S.A, S.am y) := rfl
  rw [hW, e1, e2, hc] at hv
  obtain ⟨G, hG, h0, w0, w1, w2, a0, a1, a2⟩ :=
    tri_guards (S.org x) (S.org (S.nx x)) (S.org (S.pv x)) (S.dm x) (S.dm (S.nx x))
      (S.dm (S.pv x)) (S.am x) (S.am (S.nx x)) (S.am (S.pv x)) k (by omega)
  have hit : S.Hit G x := hit_iff.2 h0
  have hall : ∀ y ∈ S.A, S.Hit G y := by
    intro y hy
    have e : S.tri y = S.tri x := hg.tri_eq hx (hin y hy)
    obtain ⟨z, hz, hzG⟩ := hit
    refine ⟨z, ?_, hzG⟩
    rw [e]
    exact hz
  have hd : ∀ y ∈ S.A, 0 < S.dm y → S.org y ∈ G ∨ S.dst y ∈ G := by
    intro y hy hp
    rcases mem_tri.1 (hin y hy) with e | e | e
    · rw [e] at hp ⊢
      exact w0 hp
    · rw [e] at hp ⊢
      exact w1 hp
    · rw [e] at hp ⊢
      have e3 : S.dst (S.pv x) = S.org x := hg.dst_pv hx
      rw [e3]
      exact w2 hp
  have ha : ∀ y ∈ S.A, 0 < S.am y → S.org y ∈ G := by
    intro y hy hp
    rcases mem_tri.1 (hin y hy) with e | e | e
    · rw [e] at hp ⊢
      exact a0 hp
    · rw [e] at hp ⊢
      exact a1 hp
    · rw [e] at hp ⊢
      exact a2 hp
  -- only the vertices of the triangle are needed
  have hm : ∀ {y}, y ∈ S.A → S.org y ∈ G → S.org y ∈ G.filter fun v => ∃ y ∈ S.A, S.org y = v := fun hy h1 =>
    Finset.mem_filter.2 ⟨h1, _, hy, rfl⟩
  refine ⟨G.filter fun v => ∃ y ∈ S.A, S.org y = v, (Finset.card_filter_le _ _).trans hG,
    fun v hv => (Finset.mem_filter.1 hv).2, fun y hy => ?_, fun y hy h1 => ?_, fun y hy h1 => hm hy (ha y hy h1)⟩
  · obtain ⟨z, hz, hzG⟩ := hall y hy
    exact ⟨z, hz, hm (hg.tri_sub hy hz) hzG⟩
  · exact (hd y hy h1).imp (hm hy) (hm (hg.nxA y hy))

/-- Theorem 2.8 holds if `S` is one triangle; no flip is needed -/
theorem one_triangle (h : S.OK) (hx : x ∈ S.A) (hA : S.tri x = S.A) : S.Kf r x := by
  intro k hk
  obtain ⟨G, hG, -, hall, hd, ha⟩ := one_guards h hx hA hk
  exact ⟨S, Reach.refl, G, hG, hall x hx, fun y hy => ⟨Or.inl (hall y hy), fun _ => hall y hy, hd y hy, ha y hy⟩⟩

end One

/-! ## The definition -/

/-- **No reduction applies to `S`**, with the root `d` and the number `k`. `val` says that the weight is `3 k + 2`:
`val6 = 6 (w - 1)` -/
structure Base {D V : Type} [DecidableEq D] (S : Reg D V) (d : D) (k : ℕ) : Prop where
  ok : S.OK
  exact : S.Exact
  hd : d ∈ S.A
  val : S.val6 = 18 * k + 6
  not0 : ¬ S.Red0 d k

/-- **No reduction applies to `S`, whatever allowed flips are made first**, up to `ν` flips, nor to a mirror
image (`far`) -/
structure Min {D V : Type} [DecidableEq D] (ν : ℕ) (r : Rule V) (S : Reg D V) (d : D) (k : ℕ) : Prop extends
    S.Base d k where
  far : ∀ T : Reg D V, ReachN r d S ν T → ¬ T.Red d k

section Basic
variable {D V : Type} [DecidableEq D] {S T : Reg D V} {r : Rule V} {d : D} {k ν : ℕ}

theorem Min.of_far (hS : S.OK) (hE : S.Exact) (hd : d ∈ S.A) (hv : S.val6 = 18 * k + 6)
    (hf : ∀ T : Reg D V, ReachN r d S ν T → ¬ T.Red d k) : Min ν r S d k :=
  ⟨⟨hS, hE, hd, hv, fun h => hf S (.refl ν) (Or.inl h)⟩, hf⟩

/-- **After one allowed flip the same holds with one flip less** -/
theorem Min.reach1 (M : Min (ν + 1) r S d k) (h : ReachN r d S 1 T) : Min ν r T d k :=
  .of_far (h.reach.ok M.ok) (h.reach.exact M.ok M.exact) (by rw [h.reach.A]; exact M.hd) (h.reach.val6.trans M.val)
    fun U hU => M.far U (h.cons hU)

theorem Min.mono (M : Min ν r S d k) {n : ℕ} (hn : n ≤ ν) : Min n r S d k :=
  ⟨M.toBase, fun T hT => M.far T (hT.mono hn)⟩

/-- no cut step of the small family is cheap -/
theorem Base.no_cut (M : S.Base d k) {Q : Finset D} {A : Finset V} (h1 : S.Tries Q) (h2 : A.card ≤ 2)
    (h3 : ∀ a ∈ A, ∃ x ∈ S.A, S.org x = a) (h4 : S.CutOK d Q A) : ¬ S.Cheap k Q A := fun h =>
  M.not0 (Or.inr (Or.inr ⟨Q, A, h1, h2, h3, h4, h⟩))

theorem Base.glued (M : S.Base d k) : S.Glued := M.ok.glued

theorem Base.conn (M : S.Base d k) : S.Conn := by
  obtain ⟨_, _, hP⟩ := M.ok
  exact hP.conn

end Basic

/-! ## Induction for parts -/
section Serve
variable {D V : Type} [DecidableEq D] {S T U : Reg D V} {r : Rule V} {d e x : D} {k j ν : ℕ}
  {B : Finset D} {u v : D → ℕ} {G G2 : Finset V}

/-- the weight depends only on the darts in use, the gluing, and the demands -/
theorem val6_congr {P Q : Reg D V} (hA : Q.A = P.A) (hl : Q.lk = P.lk) (hd : Q.dm = P.dm)
    (ha : Q.am = P.am) : Q.val6 = P.val6 := by
  have hL : ∀ x, Q.Link x ↔ P.Link x := by
    intro x
    show (x ∈ Q.A ∧ Q.lk x ∈ Q.A ∧ Q.lk x ≠ x) ↔ (x ∈ P.A ∧ P.lk x ∈ P.A ∧ P.lk x ≠ x)
    rw [hA, hl]
  have hW : Q.W = P.W := by
    ext x
    have h1 : x ∈ Q.W ↔ Q.Wall x := mem_W
    have h2 : x ∈ P.W ↔ P.Wall x := mem_W
    have h3 : Q.Wall x ↔ P.Wall x := by
      show (x ∈ Q.A ∧ ¬ Q.Link x) ↔ (x ∈ P.A ∧ ¬ P.Link x)
      rw [hA, hL x]
    exact h1.trans (h3.trans h2.symm)
  have e1 : Q.val6 = Q.A.card + 3 * Q.W.card + 6 * (∑ x ∈ Q.A, Q.dm x) +
      12 * (∑ x ∈ Q.A, Q.am x) := rfl
  have e2 : P.val6 = P.A.card + 3 * P.W.card + 6 * (∑ x ∈ P.A, P.dm x) +
      12 * (∑ x ∈ P.A, P.am x) := rfl
  rw [e1, e2, hW, hA, hd, ha]

/-- flips do not change which links leave a part -/
theorem exits_reach (h : Reach r d S T) (B : Finset D) : T.exits B = S.exits B := by
  ext p
  have h1 : T.Link p ↔ S.Link p := h.link
  rw [mem_exits, mem_exits, h1, h.lk]

/-! ## Every part has at least two links to the rest -/

/-- if one link leaves `B`, one link leaves the rest -/
theorem one_exit_compl (h : S.Glued) (hx : S.exits B = {x}) : S.exits (S.A \ B) = {S.lk x} := by
  have hx1 : x ∈ S.exits B := by
    rw [hx]
    exact Finset.mem_singleton_self x
  ext p
  rw [Finset.mem_singleton]
  constructor
  · intro hp
    have h1 : S.lk p ∈ S.exits B := h.lk_exit_compl hp
    rw [hx] at h1
    have h2 : S.lk p = x := Finset.mem_singleton.1 h1
    have h3 : S.lk (S.lk p) = p := h.lk2 p (mem_exits.1 hp).2.1.1
    exact h3.symm.trans (congrArg S.lk h2)
  · intro e
    rw [e]
    exact h.lk_exit hx1

/-- **Lemma 4.2**: at least two links lead from a part to the rest. Otherwise the second reduction applies. -/
theorem Base.two_exits (M : S.Base d k) (hB : S.TSet B) (hne : B.Nonempty) (hBA : B ≠ S.A) :
    2 ≤ (S.exits B).card := by
  by_contra hlt
  exact M.not0 (Or.inr (Or.inl ⟨B, hB, hne, hBA, by omega⟩))

end Serve

/-! ## Connected parts, no leaves, the two ends of a link -/
section Conseq
variable {D V : Type} [DecidableEq D] {S : Reg D V} {r : Rule V} {d x : D} {k ν : ℕ}
  {B : Finset D} {ln : V → ℕ} {o : ℕ}

/-- **A part with at most three links to the rest is connected.** The rest has the same number of
links (`Glued.exits_compl`), so it is connected, too (Corollary 4.3(c)) -/
theorem Base.conn_of_exits (M : S.Base d k) (hB : S.TSet B) (hne : B.Nonempty)
    (h3 : (S.exits B).card ≤ 3) : (S.res B).Conn := by
  have hg : S.Glued := M.glued
  -- a link that leaves a closed set of the part leaves the part
  have key : ∀ C : Finset D, (S.res B).Closed C → S.exits C ⊆ S.exits B := by
    intro C hC p hp
    obtain ⟨h1, h2, h4⟩ := mem_exits.1 hp
    have h5 : C ⊆ B := hC.1.1
    refine mem_exits.2 ⟨h5 h1, h2, fun h6 => h4 ?_⟩
    have h7 : (S.res B).Link p := ⟨h5 h1, h6, h2.2.2⟩
    exact hC.2 p h1 h7
  refine ⟨hne, fun C hC hCn => ?_⟩
  by_contra hCB
  have hCs : C ⊆ B := hC.1.1
  have tC : S.TSet C := TSet.of_res hB.1 hC.1
  have hD : (S.res B).Closed (B \ C) := Closed.compl (hg.res hB) hC
  have tD : S.TSet (B \ C) := TSet.of_res hB.1 hD.1
  have hDn : (B \ C).Nonempty := by
    refine Finset.nonempty_of_ne_empty fun e => hCB ?_
    exact Finset.Subset.antisymm hCs (Finset.sdiff_eq_empty_iff_subset.1 e)
  have nC : C ≠ S.A := by
    intro e
    obtain ⟨p, hp⟩ := hDn
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hp
    refine h2 ?_
    rw [e]
    exact hB.1 h1
  have nD : B \ C ≠ S.A := by
    intro e
    obtain ⟨p, hp⟩ := hCn
    have h1 : p ∈ B \ C := by
      rw [e]
      exact hB.1 (hCs hp)
    exact (Finset.mem_sdiff.1 h1).2 hp
  have c1 : 2 ≤ (S.exits C).card := M.two_exits tC hCn nC
  have c2 : 2 ≤ (S.exits (B \ C)).card := M.two_exits tD hDn nD
  have hdis : Disjoint (S.exits C) (S.exits (B \ C)) := by
    refine Finset.disjoint_left.2 fun p h1 h2 => ?_
    have h4 : p ∈ B \ C := (mem_exits.1 h2).1
    exact (Finset.mem_sdiff.1 h4).2 (mem_exits.1 h1).1
  have c4 : (S.exits C ∪ S.exits (B \ C)).card = (S.exits C).card + (S.exits (B \ C)).card :=
    Finset.card_union_of_disjoint hdis
  have c5 : (S.exits C ∪ S.exits (B \ C)).card ≤ (S.exits B).card :=
    Finset.card_le_card (Finset.union_subset (key C hC) (key (B \ C) hD))
  omega

/-- **There are no leaves**: every triangle has at least two links (Corollary 4.3(a)) -/
theorem Base.no_leaf (M : S.Base d k) (x : D) : ¬ S.Leaf x := by
  intro hL
  obtain ⟨hx, hc⟩ := hL
  have hg : S.Glued := M.glued
  by_cases hA : S.tri x = S.A
  · have hdx : d ∈ S.tri x := by
      rw [hA]
      exact M.hd
    have hd : S.tri d = S.A := (hg.tri_eq hx hdx).trans hA
    exact M.not0 (Or.inl hd)
  · have h2 : 2 ≤ (S.exits (S.tri x)).card :=
      M.two_exits (hg.tset_tri hx) ⟨x, mem_tri_self⟩ hA
    have h3 : S.exits (S.tri x) ⊆ (S.tri x).filter fun y => S.Link y := by
      intro y hy
      obtain ⟨h4, h5, _⟩ := mem_exits.1 hy
      exact Finset.mem_filter.2 ⟨h4, h5⟩
    have h4 : (S.exits (S.tri x)).card ≤ ((S.tri x).filter fun y => S.Link y).card :=
      Finset.card_le_card h3
    omega

/-- the two other sides of a triangle with a wall are links -/
theorem Base.links_of_wall (M : S.Base d k) (hx : S.Wall x) :
    S.Link (S.nx x) ∧ S.Link (S.pv x) := by
  have hn : ¬ S.Leaf x := M.no_leaf x
  constructor
  · by_contra h0
    refine hn ⟨hx.1, ?_⟩
    have h1 : ((S.tri x).filter fun y => S.Link y) ⊆ {S.pv x} := by
      intro y hy
      obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hy
      rcases mem_tri.1 h2 with e | e | e
      · rw [e] at h3
        exact absurd h3 hx.2
      · rw [e] at h3
        exact absurd h3 h0
      · exact Finset.mem_singleton.2 e
    have h4 : ((S.tri x).filter fun y => S.Link y).card ≤ ({S.pv x} : Finset D).card :=
      Finset.card_le_card h1
    rw [Finset.card_singleton] at h4
    exact h4
  · by_contra h0
    refine hn ⟨hx.1, ?_⟩
    have h1 : ((S.tri x).filter fun y => S.Link y) ⊆ {S.nx x} := by
      intro y hy
      obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hy
      rcases mem_tri.1 h2 with e | e | e
      · rw [e] at h3
        exact absurd h3 hx.2
      · exact Finset.mem_singleton.2 e
      · rw [e] at h3
        exact absurd h3 h0
    have h4 : ((S.tri x).filter fun y => S.Link y).card ≤ ({S.nx x} : Finset D).card :=
      Finset.card_le_card h1
    rw [Finset.card_singleton] at h4
    exact h4

/-- **The two ends of a link lie on different boundary curves** (Corollary 4.3(b)) -/
theorem Base.two_lines (M : S.Base d k) (hP : S.Piece ln o) (hx : S.Link x) :
    ln (S.org x) ≠ ln (S.dst x) := by
  intro e
  have he : ln (S.org (S.nx x)) = ln (S.org x) := e.symm
  obtain ⟨B, hB, hBA, hBx⟩ :=
    exit_of_same_line (f := fun z => ln (S.org z)) hP.toGlued hP.conn hP.lab hP.flat hx he
  have h1 : x ∈ S.exits B := by
    rw [hBx]
    exact Finset.mem_singleton_self x
  have hxB : x ∈ B := (mem_exits.1 h1).1
  have h2 : 2 ≤ (S.exits B).card := M.two_exits hB ⟨x, hxB⟩ hBA
  rw [hBx, Finset.card_singleton] at h2
  omega

/-! ## A triangle with a wall is taken away -/

/-- `S` without the triangle of the wall `c` is connected, and its weight is at most that of `S`
minus the demands on `c` (2 for each demand at the start of `c`) -/
theorem Base.rest (M : S.Base d k) {c : D} (hc : S.Wall c) :
    S.TSet (S.A \ S.tri c) ∧ (S.res (S.A \ S.tri c)).Conn ∧ S.A \ S.tri c ≠ S.A ∧
      S.lk (S.pv c) ∈ S.A \ S.tri c ∧
      (S.res (S.A \ S.tri c)).val6 + 6 * S.dm c + 12 * S.am c ≤ 18 * k + 6 := by
  have hg : S.Glued := M.glued
  obtain ⟨_, h2⟩ := M.links_of_wall hc
  have ht : S.TSet (S.tri c) := hg.tset_tri hc.1
  have hRt : S.TSet (S.A \ S.tri c) := TSet.compl hg ht
  have hpR : S.lk (S.pv c) ∈ S.A \ S.tri c := by
    obtain ⟨_, _, hP⟩ := M.ok
    exact Finset.mem_sdiff.2 ⟨h2.2.1, hP.lk_not_mem_tri' hc.1 pv_mem_tri h2⟩
  have hRA : S.A \ S.tri c ≠ S.A := by
    intro e
    have h3 : c ∈ S.A \ S.tri c := by
      rw [e]
      exact hc.1
    exact (Finset.mem_sdiff.1 h3).2 mem_tri_self
  have hex : S.exits (S.tri c) ⊆ {S.nx c, S.pv c} := by
    intro y hy
    obtain ⟨y1, y2, _⟩ := mem_exits.1 hy
    rcases mem_tri.1 y1 with e | e | e
    · rw [e] at y2
      exact absurd y2 hc.2
    · exact Finset.mem_insert.2 (Or.inl e)
    · exact Finset.mem_insert.2 (Or.inr (Finset.mem_singleton.2 e))
  have n1 : ({S.nx c, S.pv c} : Finset D).card ≤ 2 := Finset.card_le_two
  have n2 : (S.exits (S.tri c)).card ≤ 2 := (Finset.card_le_card hex).trans n1
  have n3 : (S.exits (S.A \ S.tri c)).card ≤ 3 := by
    rw [hg.exits_compl ht]
    omega
  have hRc : (S.res (S.A \ S.tri c)).Conn := M.conn_of_exits hRt ⟨_, hpR⟩ n3
  -- the weight
  have v1 : (S.res (S.tri c)).val6 + (S.res (S.A \ S.tri c)).val6 =
      S.val6 + 6 * (S.exits (S.tri c)).card := hg.val6_split ht
  have v2 : (S.res (S.tri c)).val6 = (S.tri c).card +
      3 * ((S.W ∩ S.tri c).card + (S.exits (S.tri c)).card) +
      6 * (∑ x ∈ S.tri c, S.dm x) + 12 * (∑ x ∈ S.tri c, S.am x) := val6_res ht.1
  have v3 : (S.tri c).card = 3 := hg.tri_card hc.1
  have v4 : 1 ≤ (S.W ∩ S.tri c).card :=
    Finset.one_le_card.2 ⟨c, Finset.mem_inter.2 ⟨mem_W.2 hc, mem_tri_self⟩⟩
  have v5 : S.dm c ≤ ∑ x ∈ S.tri c, S.dm x :=
    Finset.single_le_sum (f := S.dm) (fun _ _ => Nat.zero_le _) mem_tri_self
  have v6 : S.am c ≤ ∑ x ∈ S.tri c, S.am x :=
    Finset.single_le_sum (f := S.am) (fun _ _ => Nat.zero_le _) mem_tri_self
  have v7 : S.val6 = 18 * k + 6 := M.val
  refine ⟨hRt, hRc, hRA, hpR, ?_⟩
  omega

/-- **At most one demand on a wall and none at its start** (Lemma 4.4). Otherwise take
the triangle of `c` out and make the vertex `org c` a guard; this costs 2, and the weight of the rest is at
most that of `S`. The guard at `org c` hits the triangle of `c` and satisfies its demands. -/
theorem Base.wish_le (M : S.Base d k) {c : D} (hc : S.Wall c) : S.dm c + 2 * S.am c ≤ 1 := by
  by_contra hlt
  have h := M.glued
  obtain ⟨l1, l2⟩ := M.links_of_wall hc
  obtain ⟨tY, hYc, _, hpY, hv⟩ := M.rest hc
  have mt : ∀ x ∈ S.tri c, S.Hit {S.org c} x := fun x hx =>
    ⟨c, h.mem_tri_symm hc.1 hx, Finset.mem_singleton_self _⟩
  have only : ∀ x ∈ S.tri c, ¬ S.Link x → x = c := by
    intro x hx hl
    rcases mem_tri.1 hx with e | e | e
    · exact e
    · exact absurd (e ▸ l1) hl
    · exact absurd (e ▸ l2) hl
  have hA := h.tri_sub hc.1
  refine M.no_cut (Q := S.tri c) (A := {S.org c}) ⟨⟨c, mem_tri_self⟩, c, hc.1, Or.inl rfl⟩ (by simp)
    (fun a ha => ⟨c, hc.1, (Finset.mem_singleton.1 ha).symm⟩)
    ⟨h.tset_tri hc.1, fun x hx => Or.inl (mt x hx), fun x hx h0 => Or.inl ?_, fun x hx h0 => ?_⟩ ?_
  · rw [only x hx (h.dmW x (hA hx) h0)]
    exact Finset.mem_singleton_self _
  · rw [only x hx (h.amW x (hA hx) h0)]
    exact Finset.mem_singleton_self _
  · have h1 : 0 < S.cops (S.A \ S.tri c) {S.org c} := by
      refine cops_pos M.ok tY hYc hpY ?_
      rw [h.org_lk l2, h.dst_pv hc.1]
      exact Finset.mem_singleton_self _
    unfold Cheap share
    rw [comps_eq_self h tY hYc, Finset.sum_singleton, Finset.sum_singleton, Finset.card_singleton]
    omega

/-- **No vertex carries a demand** (Lemma 4.4) -/
theorem Base.no_am (M : S.Base d k) : ∀ x ∈ S.A, S.am x = 0 := by
  intro x hx
  by_contra h0
  have h1 : 0 < S.am x := Nat.pos_of_ne_zero h0
  have h2 : ¬ S.Link x := M.glued.amW x hx h1
  have h3 : S.dm x + 2 * S.am x ≤ 1 := M.wish_le ⟨hx, h2⟩
  omega

/-- no side carries more than one demand (Lemma 4.4) -/
theorem Base.dm_le_one (M : S.Base d k) (hx : x ∈ S.A) : S.dm x ≤ 1 := by
  by_contra h0
  have h1 : 0 < S.dm x := by omega
  have h2 : ¬ S.Link x := M.glued.dmW x hx h1
  have h3 : S.dm x + 2 * S.am x ≤ 1 := M.wish_le ⟨hx, h2⟩
  omega

end Conseq

/-! ## Sums along the walls -/
section Walls
variable {D V : Type} [DecidableEq D] {S : Reg D V} {x y : D} {B : Finset D} {ln : V → ℕ} {o : ℕ}

/-- a function that is 1 at `a` and 0 elsewhere -/
theorem exists_ind_int {α : Type} (a : α) : ∃ g : α → ℤ, g a = 1 ∧ ∀ b, b ≠ a → g b = 0 := by
  classical
  refine ⟨fun b => if b = a then 1 else 0, ?_, ?_⟩
  · show (if a = a then (1 : ℤ) else 0) = 1
    exact ite_eq_left rfl
  · intro b hb
    show (if b = a then (1 : ℤ) else 0) = 0
    exact ite_eq_right hb

/-- the changes of a function of the vertices along all walls add up to 0: as many walls end at a
vertex as start there -/
theorem wall_sum (h : S.Glued) (g : V → ℤ) : ∑ p ∈ S.W, (g (S.dst p) - g (S.org p)) = 0 := by
  have h1 : ∑ p ∈ S.A, g (S.dst p) = ∑ p ∈ S.A, g (S.org p) :=
    h.sum_nx h.tset_A fun p => g (S.org p)
  have h2 : ∑ p ∈ S.Lks, g (S.dst p) = ∑ p ∈ S.Lks, g (S.org p) := by
    have k1 : ∀ p ∈ S.Lks, S.lk p ∈ S.Lks := fun p hp => mem_Lks.2 (Link.symm h (mem_Lks.1 hp))
    have k2 : ∀ p ∈ S.Lks, S.lk (S.lk p) = p := fun p hp => h.lk2 p (mem_Lks.1 hp).1
    have k3 : ∀ p ∈ S.Lks, g (S.dst p) = g (S.org (S.lk p)) :=
      fun p hp => congrArg g (h.ends p (mem_Lks.1 hp)).symm
    exact Finset.sum_nbij' S.lk S.lk k1 k1 k2 k2 k3
  have h3 : ∑ p ∈ S.Lks, (g (S.dst p) - g (S.org p)) + ∑ p ∈ S.W, (g (S.dst p) - g (S.org p)) =
      ∑ p ∈ S.A, (g (S.dst p) - g (S.org p)) :=
    Finset.sum_filter_add_sum_filter_not S.A (fun p => S.Link p)
      fun p => g (S.dst p) - g (S.org p)
  have h4 : ∑ p ∈ S.Lks, (g (S.dst p) - g (S.org p)) = 0 := by
    rw [Finset.sum_sub_distrib, h2, sub_self]
  have h5 : ∑ p ∈ S.A, (g (S.dst p) - g (S.org p)) = 0 := by
    rw [Finset.sum_sub_distrib, h1, sub_self]
  rw [h4, h5, zero_add] at h3
  exact h3

/-- the same for a part: its walls are the walls of `S` in it and the links that leave it -/
theorem wall_sum_part (h : S.Glued) (hB : S.TSet B) (g : V → ℤ) :
    ∑ p ∈ S.W ∩ B, (g (S.dst p) - g (S.org p)) +
      ∑ p ∈ S.exits B, (g (S.dst p) - g (S.org p)) = 0 := by
  have h1 : ∑ p ∈ (S.res B).W, (g (S.dst p) - g (S.org p)) = 0 := wall_sum (h.res hB) g
  rw [W_res hB.1, Finset.sum_union (disjoint_W_exits S B)] at h1
  exact h1

/-- if two links leave `B`, they cannot both lead from the curve of `org x` to that of `dst x` -/
theorem not_same_way (hP : S.Piece ln o) (hB : S.TSet B) (hex : S.exits B = {y, x}) (hyx : y ≠ x)
    (e1 : S.org x = S.org y) (e2 : S.dst x = S.dst y) (hl : ln (S.org x) ≠ ln (S.dst x)) :
    False := by
  obtain ⟨g, g1, g0⟩ := exists_ind_int (ln (S.org x))
  have g2 : g (ln (S.dst x)) = 0 := g0 (ln (S.dst x)) hl.symm
  have s : ∑ p ∈ S.W ∩ B, (g (ln (S.dst p)) - g (ln (S.org p))) +
      ∑ p ∈ S.exits B, (g (ln (S.dst p)) - g (ln (S.org p))) = 0 :=
    wall_sum_part hP.toGlued hB fun a => g (ln a)
  have s1 : ∑ p ∈ S.W ∩ B, (g (ln (S.dst p)) - g (ln (S.org p))) = 0 := by
    refine Finset.sum_eq_zero fun p hp => ?_
    have h1 : S.Wall p := mem_W.1 (Finset.mem_inter.1 hp).1
    rw [hP.wall p h1, sub_self]
  rw [s1, hex, Finset.sum_pair hyx, ← e1, ← e2, g1, g2] at s
  omega

/-- **A property of the vertices that never changes along a wall is constant on each boundary
curve** -/
theorem Piece.finest_names (h : S.Piece ln o) (K : V → Prop)
    (hK : ∀ p, S.Wall p → (K (S.dst p) ↔ K (S.org p))) {a b : D} (ha : a ∈ S.A) (hb : b ∈ S.A)
    (e : ln (S.org a) = ln (S.org b)) (h0 : K (S.org a)) : K (S.org b) := by
  have hg : S.Lab fun p => K (S.org p) := by
    constructor
    · intro p hp
      have h1 : S.org (S.nx (S.lk p)) = S.org p := h.toGlued.org_back hp
      show K (S.org (S.nx (S.lk p))) = K (S.org p)
      rw [h1]
    · intro p hp
      show K (S.org (S.nx p)) = K (S.org p)
      exact propext (hK p hp)
  have h1 : K (S.org a) = K (S.org b) :=
    Lab.finest (f := fun p => ln (S.org p)) h.toGlued h.conn h.flat h.lab hg a ha b hb e
  exact h1.mp h0

end Walls

/-! ## Two links with the same two ends -/

/-- The links `x` and `y` both go from `z` to `w`, and only these two connect `B` with the rest: `y`
and the partner of `x` leave `B`. The lemmas of this section show that this is impossible
(`Dbl.impossible`), as in the proof of Lemma 4.5(a). There `B` and the rest are called
`G₁` and `G₂`. -/
structure Dbl {D V : Type} [DecidableEq D] (S : Reg D V) (B : Finset D) (x y : D) (z w : V) :
    Prop where
  ts : S.TSet B
  lx : S.Link x
  ly : S.Link y
  ox : S.org x = z
  oy : S.org y = z
  dx : S.dst x = w
  dy : S.dst y = w
  ex : S.exits B = {y, S.lk x}

section Double
variable {D V : Type} [DecidableEq D] {S : Reg D V} {x y : D} {B Q : Finset D} {z w : V}
  {ln : V → ℕ} {o : ℕ}

namespace Dbl

theorem y_exit (H : S.Dbl B x y z w) : y ∈ S.exits B := by
  rw [H.ex]
  exact Finset.mem_insert_self y {S.lk x}

theorem lk_exit (H : S.Dbl B x y z w) : S.lk x ∈ S.exits B := by
  rw [H.ex]
  exact Finset.mem_insert_of_mem (Finset.mem_singleton_self (S.lk x))

theorem y_mem (H : S.Dbl B x y z w) : y ∈ B := (mem_exits.1 H.y_exit).1

theorem lk_mem (H : S.Dbl B x y z w) : S.lk x ∈ B := (mem_exits.1 H.lk_exit).1

theorem org_lk (H : S.Dbl B x y z w) (h : S.Glued) : S.org (S.lk x) = w :=
  (h.ends x H.lx).trans H.dx

theorem dst_lk (H : S.Dbl B x y z w) (h : S.Glued) : S.dst (S.lk x) = z := by
  have h1 : S.dst (S.lk x) = S.org x := h.org_back H.lx
  exact h1.trans H.ox

theorem ne (H : S.Dbl B x y z w) (h : S.Glued) (hzw : z ≠ w) : y ≠ S.lk x := by
  intro e
  have h1 : S.org y = S.org (S.lk x) := congrArg S.org e
  exact hzw (H.oy.symm.trans (h1.trans (H.org_lk h)))

/-- both links that leave `B` join `z` and `w` -/
theorem ends (H : S.Dbl B x y z w) (h : S.Glued) {a : D} (ha : a ∈ S.exits B) :
    (S.org a = z ∧ S.dst a = w) ∨ (S.org a = w ∧ S.dst a = z) := by
  rw [H.ex] at ha
  rcases Finset.mem_insert.1 ha with e | e
  · rw [e]
    exact Or.inl ⟨H.oy, H.dy⟩
  · rw [Finset.mem_singleton.1 e]
    exact Or.inr ⟨H.org_lk h, H.dst_lk h⟩

/-- the same for the rest -/
theorem compl (H : S.Dbl B x y z w) (h : S.Glued) : S.Dbl (S.A \ B) y x z w where
  ts := TSet.compl h H.ts
  lx := H.ly
  ly := H.lx
  ox := H.oy
  oy := H.ox
  dx := H.dy
  dy := H.dx
  ex := by
    have k : S.lk (S.lk x) = x := h.lk2 x H.lx.1
    ext p
    rw [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hp
      have h1 : S.lk p ∈ S.exits B := h.lk_exit_compl hp
      have hpA : p ∈ S.A := (mem_exits.1 hp).2.1.1
      have h2 : S.lk (S.lk p) = p := h.lk2 p hpA
      rw [H.ex] at h1
      rcases Finset.mem_insert.1 h1 with e | e
      · exact Or.inr (h2.symm.trans (congrArg S.lk e))
      · exact Or.inl (h.lk_inj hpA H.lx.1 (Finset.mem_singleton.1 e))
    · rintro (e | e)
      · have h1 : S.lk (S.lk x) ∈ S.exits (S.A \ B) := h.lk_exit H.lk_exit
        rw [k] at h1
        rw [e]
        exact h1
      · rw [e]
        exact h.lk_exit H.y_exit

/-- the same with the darts reversed: `z` and `w` change places -/
theorem turn (H : S.Dbl B x y z w) (h : S.Glued) : S.Dbl B (S.lk y) (S.lk x) w z where
  ts := H.ts
  lx := Link.symm h H.ly
  ly := Link.symm h H.lx
  ox := (h.ends y H.ly).trans H.dy
  oy := H.org_lk h
  dx := by
    have h1 : S.dst (S.lk y) = S.org y := h.org_back H.ly
    exact h1.trans H.oy
  dy := H.dst_lk h
  ex := by
    rw [h.lk2 y H.ly.1, H.ex]
    exact Finset.pair_comm y (S.lk x)

/-- if no wall of `S` in `B` starts at `z`, then none ends there -/
theorem no_end (H : S.Dbl B x y z w) (h : S.Glued) (hzw : z ≠ w)
    (hz : ∀ p, S.Wall p → p ∈ B → S.org p ≠ z) : ∀ p, S.Wall p → p ∈ B → S.dst p ≠ z := by
  obtain ⟨g, g1, g0⟩ := exists_ind_int z
  have s : ∑ p ∈ S.W ∩ B, (g (S.dst p) - g (S.org p)) +
      ∑ p ∈ S.exits B, (g (S.dst p) - g (S.org p)) = 0 := wall_sum_part h H.ts g
  -- the two links cancel
  have s1 : ∑ p ∈ S.exits B, (g (S.dst p) - g (S.org p)) = 0 := by
    rw [H.ex, Finset.sum_pair (H.ne h hzw), H.dy, H.oy, H.dst_lk h, H.org_lk h]
    omega
  have s2 : ∑ p ∈ S.W ∩ B, (g (S.dst p) - g (S.org p)) = ∑ p ∈ S.W ∩ B, g (S.dst p) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨k1, k2⟩ := Finset.mem_inter.1 hp
    have k3 : g (S.org p) = 0 := g0 (S.org p) (hz p (mem_W.1 k1) k2)
    rw [k3, sub_zero]
  rw [s1, s2, add_zero] at s
  have gn : ∀ a, 0 ≤ g a := by
    intro a
    by_cases c : a = z
    · have k1 : g a = 1 := by
        rw [c]
        exact g1
      omega
    · have k1 : g a = 0 := g0 a c
      omega
  intro p hp hpB e
  have k1 : g (S.dst p) ≤ ∑ q ∈ S.W ∩ B, g (S.dst q) :=
    Finset.single_le_sum (f := fun q => g (S.dst q)) (fun q _ => gn (S.dst q))
      (Finset.mem_inter.2 ⟨mem_W.2 hp, hpB⟩)
  rw [s, e, g1] at k1
  omega

/-- **The walls at `z` and at `w` all lie outside `B`.** Then the two links form a boundary curve of
`B` with only two walls, a contradiction -/
theorem no_walls (H : S.Dbl B x y z w) (hP : S.Piece ln o) (hcB : (S.res B).Conn)
    (hl : ln z ≠ ln w) (hz : ∀ p, S.Wall p → p ∈ B → S.org p ≠ z)
    (hw : ∀ p, S.Wall p → p ∈ B → S.org p ≠ w) : False := by
  have hg : S.Glued := hP.toGlued
  have hzw : z ≠ w := fun e => hl (congrArg ln e)
  have hz' : ∀ p, S.Wall p → p ∈ B → S.dst p ≠ z := H.no_end hg hzw hz
  have hw' : ∀ p, S.Wall p → p ∈ B → S.dst p ≠ w := (H.turn hg).no_end hg hzw.symm hw
  obtain ⟨c, o', hR⟩ := hP.part H.ts hcB
  have hy : c (ln (S.org y)) = c (ln z) := by rw [H.oy]
  have hi : c (ln z) ∈ (S.res B).labels (c ∘ ln) := mem_labels.2 ⟨y, H.y_mem, hy⟩
  have h3 : 3 ≤ ((S.res B).W.filter fun p => (c ∘ ln) ((S.res B).org p) = c (ln z)).card :=
    hR.three_walls hi
  -- whether a vertex is `z` or `w` does not change along the walls of the part
  have hK : ∀ a, (S.res B).Wall a → ((S.dst a = z ∨ S.dst a = w) ↔ (S.org a = z ∨ S.org a = w)) := by
    intro a ha
    rcases (wall_res H.ts.1).1 ha with ⟨h1, h2⟩ | h1
    · constructor
      · rintro (k | k)
        · exact absurd k (hz' a h1 h2)
        · exact absurd k (hw' a h1 h2)
      · rintro (k | k)
        · exact absurd k (hz a h1 h2)
        · exact absurd k (hw a h1 h2)
    · rcases H.ends hg h1 with ⟨k1, k2⟩ | ⟨k1, k2⟩
      · exact ⟨fun _ => Or.inl k1, fun _ => Or.inr k2⟩
      · exact ⟨fun _ => Or.inr k1, fun _ => Or.inl k2⟩
  -- so only the two links are walls on this curve
  have h4 : ((S.res B).W.filter fun p => (c ∘ ln) ((S.res B).org p) = c (ln z)) ⊆ S.exits B := by
    intro p hp
    obtain ⟨h5, h6⟩ := Finset.mem_filter.1 hp
    have h7 : (S.res B).Wall p := mem_W.1 h5
    rcases (wall_res H.ts.1).1 h7 with ⟨h8, h9⟩ | h8
    · exfalso
      have k0 : S.org y = z ∨ S.org y = w := Or.inl H.oy
      have k1 : (c ∘ ln) ((S.res B).org y) = (c ∘ ln) ((S.res B).org p) := hy.trans h6.symm
      have k2 : S.org p = z ∨ S.org p = w :=
        hR.finest_names (fun a => a = z ∨ a = w) hK H.y_mem h9 k1 k0
      rcases k2 with k2 | k2
      · exact hz p h8 h9 k2
      · exact hw p h8 h9 k2
    · exact h8
  have h5 : (S.exits B).card ≤ 2 := by
    rw [H.ex]
    exact Finset.card_le_two
  have h6 := Finset.card_le_card h4
  omega

/-- if the walls at `w` lie in `B`, then `w` is the only vertex on its curve that has a triangle in
`Q`, the rest -/
theorem only_w (H' : S.Dbl Q y x z w) (hP : S.Piece ln o) (hl : ln z ≠ ln w)
    (hw : ∀ p, S.Wall p → p ∈ Q → S.org p ≠ w) : ∀ p ∈ Q, ln (S.org p) = ln w → S.org p = w := by
  have hg : S.Glued := hP.toGlued
  have hzw : z ≠ w := fun e => hl (congrArg ln e)
  have hw' : ∀ p, S.Wall p → p ∈ Q → S.dst p ≠ w := (H'.turn hg).no_end hg hzw.symm hw
  -- "`p ∈ Q`, on the curve of `w`, but not at `w`" is a label of `S`
  have hG : S.Lab fun p => (p ∈ Q ∧ ln (S.org p) = ln w ∧ S.org p ≠ w) := by
    constructor
    · intro p hp
      have e : S.org (S.nx (S.lk p)) = S.org p := hg.org_back hp
      have e2 : S.lk (S.lk p) = p := hg.lk2 p hp.1
      show (S.nx (S.lk p) ∈ Q ∧ ln (S.org (S.nx (S.lk p))) = ln w ∧
        S.org (S.nx (S.lk p)) ≠ w) = (p ∈ Q ∧ ln (S.org p) = ln w ∧ S.org p ≠ w)
      rw [e]
      -- a link that leaves `Q` starts at `z` or at `w`
      have key : ∀ q, q ∈ S.exits Q → S.org q = z ∨ S.org q = w := by
        intro q hq
        rcases H'.ends hg hq with ⟨k, _⟩ | ⟨k, _⟩
        · exact Or.inl k
        · exact Or.inr k
      refine propext ⟨fun h => ⟨?_, h.2⟩, fun h => ⟨?_, h.2⟩⟩
      · by_contra hpQ
        have h1 : S.pv (S.nx (S.lk p)) ∈ Q := H'.ts.pv_mem h.1
        rw [hg.pv_nx hp.2.1] at h1
        -- the link `lk p` leaves `Q`; it ends where `p` starts
        have h2 : S.lk (S.lk p) ∉ Q := by
          rw [e2]
          exact hpQ
        have h3 : S.lk p ∈ S.exits Q := mem_exits.2 ⟨h1, Link.symm hg hp, h2⟩
        have h4 : S.dst (S.lk p) = S.org p := hg.org_back hp
        rcases H'.ends hg h3 with ⟨_, k⟩ | ⟨_, k⟩
        · exact h.2.2 (h4.symm.trans k)
        · exact hl ((congrArg ln (h4.symm.trans k)).symm.trans h.2.1)
      · refine H'.ts.2 (S.lk p) ?_
        by_contra hk
        have h3 : p ∈ S.exits Q := mem_exits.2 ⟨h.1, hp, hk⟩
        rcases key p h3 with k | k
        · exact hl ((congrArg ln k).symm.trans h.2.1)
        · exact h.2.2 k
    · intro p hp
      show (S.nx p ∈ Q ∧ ln (S.dst p) = ln w ∧ S.dst p ≠ w) =
        (p ∈ Q ∧ ln (S.org p) = ln w ∧ S.org p ≠ w)
      rw [hP.wall p hp]
      refine propext ⟨fun h => ?_, fun h => ?_⟩
      · have h1 : S.pv (S.nx p) ∈ Q := H'.ts.pv_mem h.1
        rw [hg.pv_nx hp.1] at h1
        exact ⟨h1, h.2.1, hw p hp h1⟩
      · exact ⟨H'.ts.2 p h.1, h.2.1, hw' p hp h.1⟩
  intro p hp hpw
  by_contra hne
  have hoy : S.org (S.lk y) = w := H'.org_lk hg
  have h1 : (p ∈ Q ∧ ln (S.org p) = ln w ∧ S.org p ≠ w) =
      (S.lk y ∈ Q ∧ ln (S.org (S.lk y)) = ln w ∧ S.org (S.lk y) ≠ w) :=
    Lab.finest (f := fun a => ln (S.org a)) hg hP.conn hP.flat hP.lab hG p (H'.ts.1 hp) (S.lk y)
      (H'.ts.1 H'.lk_mem) (hpw.trans (congrArg ln hoy).symm)
  have h2 : S.lk y ∈ Q ∧ ln (S.org (S.lk y)) = ln w ∧ S.org (S.lk y) ≠ w := h1.mp ⟨hp, hpw, hne⟩
  exact h2.2.2 hoy

/-- **The walls at `z` lie in `Q`, those at `w` in `B`.** If the outer curve `o` of `S` has a dart
in `Q`, then it goes into the curve of `B` that contains the two links. The excess of this curve is
`exc (ln w) + (angle of z in B) - (angle of w in Q) - 2`, and it is at most -2. So `exc (ln w) < 2`,
and the curve of `w` is no hole curve: `w` lies on `o`. -/
theorem line (H : S.Dbl B x y z w) (H' : S.Dbl Q y x z w) (hP : S.Piece ln o) (hBQ : B = S.A \ Q)
    (hcB : (S.res B).Conn) (hcQ : (S.res Q).Conn) (hl : ln z ≠ ln w)
    (hz : ∀ p, S.Wall p → p ∈ B → S.org p ≠ z) (hw : ∀ p, S.Wall p → p ∈ Q → S.org p ≠ w)
    {q : D} (hq : q ∈ Q) (hqo : ln (S.org q) = o) : ln w = o := by
  have hg : S.Glued := hP.toGlued
  have hzw : z ≠ w := fun e => hl (congrArg ln e)
  have hz' : ∀ p, S.Wall p → p ∈ B → S.dst p ≠ z := H.no_end hg hzw hz
  have c1 : ∀ p ∈ Q, ln (S.org p) = ln w → S.org p = w := H'.only_w hP hl hw
  -- take `Q` away: the curves `M` that it touches go into `ln z`
  have hcB' : (S.res (S.A \ Q)).Conn := by
    rw [← hBQ]
    exact hcB
  have hm : ln z ∈ (S.res Q).labels ln := mem_touch.2 ⟨x, H'.y_mem, congrArg ln H.ox⟩
  have hwM : ln w ∈ (S.res Q).labels ln :=
    mem_touch.2 ⟨S.lk y, H'.lk_mem, congrArg ln (H'.org_lk hg)⟩
  have hoM : o ∈ (S.res Q).labels ln := mem_touch.2 ⟨q, hq, hqo⟩
  have hR := hP.part_compl H'.ts hcQ hcB' hm
  rw [← hBQ, melt_of_mem hoM] at hR
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℕ, c = melt ((S.res Q).labels ln) (ln z) := ⟨_, rfl⟩
  have cz : c (ln z) = ln z := by
    rw [hc]
    exact melt_of_mem hm
  have cw : c (ln w) = ln z := by
    rw [hc]
    exact melt_of_mem hwM
  rw [← hc] at hR
  -- the darts of `B` on the new curve start at `z` or on the curve of `w`
  have c2 : ∀ p ∈ B, c (ln (S.org p)) = ln z → S.org p = z ∨ ln (S.org p) = ln w := by
    intro p hp hpm
    have hK : ∀ a, (S.res B).Wall a →
        ((S.dst a = z ∨ ln (S.dst a) = ln w) ↔ (S.org a = z ∨ ln (S.org a) = ln w)) := by
      intro a ha
      rcases (wall_res H.ts.1).1 ha with ⟨h1, h2⟩ | h1
      · have e : ln (S.dst a) = ln (S.org a) := hP.wall a h1
        constructor
        · rintro (k | k)
          · exact absurd k (hz' a h1 h2)
          · exact Or.inr (e.symm.trans k)
        · rintro (k | k)
          · exact absurd k (hz a h1 h2)
          · exact Or.inr (e.trans k)
      · rcases H.ends hg h1 with ⟨k1, k2⟩ | ⟨k1, k2⟩
        · exact ⟨fun _ => Or.inl k1, fun _ => Or.inr (congrArg ln k2)⟩
        · exact ⟨fun _ => Or.inr (congrArg ln k1), fun _ => Or.inl k2⟩
    have k0 : S.org y = z ∨ ln (S.org y) = ln w := Or.inl H.oy
    have k1 : (c ∘ ln) ((S.res B).org y) = (c ∘ ln) ((S.res B).org p) := by
      have k2 : c (ln (S.org y)) = ln z := by
        rw [H.oy]
        exact cz
      exact k2.trans hpm.symm
    exact hR.finest_names (fun a => a = z ∨ ln a = ln w) hK H.y_mem hp k1 k0
  -- the walls on the new curve
  have n1 : ((S.res B).W.filter fun p => (c ∘ ln) ((S.res B).org p) = ln z).card ≤
      (S.W.filter fun p => ln (S.org p) = ln w).card + 2 := by
    have s1 : ((S.res B).W.filter fun p => (c ∘ ln) ((S.res B).org p) = ln z) ⊆
        (S.W.filter fun p => ln (S.org p) = ln w) ∪ S.exits B := by
      intro p hp
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
      have h3 : (S.res B).Wall p := mem_W.1 h1
      rcases (wall_res H.ts.1).1 h3 with ⟨h4, h5⟩ | h4
      · have h6 : ln (S.org p) = ln w := by
          rcases c2 p h5 h2 with k | k
          · exact absurd k (hz p h4 h5)
          · exact k
        exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨mem_W.2 h4, h6⟩)
      · exact Finset.mem_union_right _ h4
    have s2 := Finset.card_le_card s1
    have s3 := Finset.card_union_le (S.W.filter fun p => ln (S.org p) = ln w) (S.exits B)
    have s4 : (S.exits B).card ≤ 2 := by
      rw [H.ex]
      exact Finset.card_le_two
    omega
  -- the angles on the curve of `w`: those in `B` count on the new curve, those in `Q` are at `w`
  have n2 : ∑ p ∈ S.A with ln (S.org p) = ln w, S.ang p <
      ∑ p ∈ B with (c ∘ ln) (S.org p) = ln z, S.ang p + 2 := by
    have s1 : ∑ p ∈ (S.A.filter fun p => ln (S.org p) = ln w) with p ∈ B, S.ang p +
        ∑ p ∈ (S.A.filter fun p => ln (S.org p) = ln w) with ¬ p ∈ B, S.ang p =
          ∑ p ∈ S.A with ln (S.org p) = ln w, S.ang p :=
      Finset.sum_filter_add_sum_filter_not (S.A.filter fun p => ln (S.org p) = ln w)
        (fun p => p ∈ B) S.ang
    have s2 : ∑ p ∈ (S.A.filter fun p => ln (S.org p) = ln w) with p ∈ B, S.ang p ≤
        ∑ p ∈ B with (c ∘ ln) (S.org p) = ln z, S.ang p := by
      refine Finset.sum_le_sum_of_subset_of_nonneg (f := S.ang) (fun p hp => ?_) (fun p hp _ => ?_)
      · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
        have h3 : ln (S.org p) = ln w := (Finset.mem_filter.1 h1).2
        have h4 : (c ∘ ln) (S.org p) = ln z := (congrArg c h3).trans cw
        exact Finset.mem_filter.2 ⟨h2, h4⟩
      · exact (hP.pos p (H.ts.1 (Finset.mem_filter.1 hp).1)).le
    have s3 : ∑ p ∈ (S.A.filter fun p => ln (S.org p) = ln w) with ¬ p ∈ B, S.ang p ≤
        S.tot w := by
      unfold tot
      classical
      refine Finset.sum_le_sum_of_subset_of_nonneg (f := S.ang) (fun p hp => ?_) (fun p hp _ => ?_)
      · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
        obtain ⟨h3, h4⟩ := Finset.mem_filter.1 h1
        have h5 : p ∈ Q := by
          by_contra h6
          refine h2 ?_
          rw [hBQ]
          exact Finset.mem_sdiff.2 ⟨h3, h6⟩
        exact Finset.mem_filter.2 ⟨h3, c1 p h5 h4⟩
      · exact (hP.pos p (Finset.mem_filter.1 hp).1).le
    have s4 : S.tot w < 2 := hP.lt2 w
    linarith
  -- the turnings of the two curves
  by_contra hne
  have hwL : ln w ∈ S.labels ln :=
    mem_labels.2 ⟨S.lk y, H.ly.2.1, congrArg ln (H'.org_lk hg)⟩
  have k1 : 2 ≤ S.exc ln (ln w) := hP.hole (ln w) hwL hne
  have k2 : S.exc ln (ln w) = ∑ p ∈ S.A with ln (S.org p) = ln w, S.ang p -
      ((S.W.filter fun p => ln (S.org p) = ln w).card : ℝ) := exc_eq S ln (ln w)
  have k3 : (S.res B).exc (c ∘ ln) (ln z) = ∑ p ∈ B with (c ∘ ln) (S.org p) = ln z, S.ang p -
      (((S.res B).W.filter fun p => (c ∘ ln) ((S.res B).org p) = ln z).card : ℝ) :=
    exc_eq (S.res B) (c ∘ ln) (ln z)
  have k4 : (S.res B).exc (c ∘ ln) (ln z) ≤ -2 := hR.outer_exc
  have k5 : (((S.res B).W.filter fun p => (c ∘ ln) ((S.res B).org p) = ln z).card : ℝ) ≤
      ((S.W.filter fun p => ln (S.org p) = ln w).card : ℝ) + 2 := by
    exact_mod_cast n1
  linarith

/-- the walls at `z` lie in `Q`, those at `w` in `B`: then `z` and `w` both lie on the outer curve,
a contradiction -/
theorem crossed (H : S.Dbl B x y z w) (H' : S.Dbl Q y x z w) (hP : S.Piece ln o)
    (hBQ : B = S.A \ Q) (hQB : Q = S.A \ B) (hcB : (S.res B).Conn) (hcQ : (S.res Q).Conn)
    (hl : ln z ≠ ln w) (hz : ∀ p, S.Wall p → p ∈ B → S.org p ≠ z)
    (hw : ∀ p, S.Wall p → p ∈ Q → S.org p ≠ w) : False := by
  have hg : S.Glued := hP.toGlued
  have k1 : ∀ q ∈ Q, ln (S.org q) = o → ln w = o :=
    fun q h1 h2 => H.line H' hP hBQ hcB hcQ hl hz hw h1 h2
  have k2 : ∀ q ∈ B, ln (S.org q) = o → ln z = o :=
    fun q h1 h2 => (H'.turn hg).line (H.turn hg) hP hQB hcQ hcB hl.symm hw hz h1 h2
  obtain ⟨q, hqA, hqo⟩ := mem_labels.1 hP.outer_mem
  by_cases hqB : q ∈ B
  · have e1 : ln z = o := k2 q hqB hqo
    have e2 : ln w = o := k1 x H'.y_mem ((congrArg ln H.ox).trans e1)
    exact hl (e1.trans e2.symm)
  · have hqQ : q ∈ Q := by
      rw [hQB]
      exact Finset.mem_sdiff.2 ⟨hqA, hqB⟩
    have e2 : ln w = o := k1 q hqQ hqo
    have e1 : ln z = o := k2 (S.lk x) H.lk_mem ((congrArg ln (H.org_lk hg)).trans e2)
    exact hl (e1.trans e2.symm)

/-- the four cases for the walls that start at `z` and at `w` -/
theorem impossible (H : S.Dbl B x y z w) (hP : S.Piece ln o) (hE : S.Exact) (hcB : (S.res B).Conn)
    (hcQ : (S.res (S.A \ B)).Conn) (hl : ln z ≠ ln w) : False := by
  have hg : S.Glued := hP.toGlued
  have H' : S.Dbl (S.A \ B) y x z w := H.compl hg
  have hBQ : B = S.A \ (S.A \ B) := (Finset.sdiff_sdiff_eq_self H.ts.1).symm
  obtain ⟨a, ha, haz⟩ := hP.name_has_wall H.lx.1
  obtain ⟨b, hb, hbw⟩ := hP.name_has_wall H.lx.2.1
  have haz' : S.org a = z := haz.trans H.ox
  have hbw' : S.org b = w := hbw.trans (H.org_lk hg)
  have ua : ∀ p, S.Wall p → S.org p = z → p = a :=
    fun p h1 h2 => hE p a h1 ha (h2.trans haz'.symm)
  have ub : ∀ p, S.Wall p → S.org p = w → p = b :=
    fun p h1 h2 => hE p b h1 hb (h2.trans hbw'.symm)
  -- a wall in one part is not in the other
  have inB : ∀ c p : D, p = c → c ∈ B → p ∈ S.A \ B → False := by
    intro c p e h1 h2
    rw [e] at h2
    exact (Finset.mem_sdiff.1 h2).2 h1
  have inQ : ∀ c p : D, p = c → c ∉ B → p ∈ B → False := by
    intro c p e h1 h2
    rw [e] at h2
    exact h1 h2
  by_cases haB : a ∈ B
  · have zQ : ∀ p, S.Wall p → p ∈ S.A \ B → S.org p ≠ z :=
      fun p h1 h2 h3 => inB a p (ua p h1 h3) haB h2
    by_cases hbB : b ∈ B
    · have wQ : ∀ p, S.Wall p → p ∈ S.A \ B → S.org p ≠ w :=
        fun p h1 h2 h3 => inB b p (ub p h1 h3) hbB h2
      exact H'.no_walls hP hcQ hl zQ wQ
    · have wB : ∀ p, S.Wall p → p ∈ B → S.org p ≠ w :=
        fun p h1 h2 h3 => inQ b p (ub p h1 h3) hbB h2
      exact H'.crossed H hP rfl hBQ hcQ hcB hl zQ wB
  · have zB : ∀ p, S.Wall p → p ∈ B → S.org p ≠ z :=
      fun p h1 h2 h3 => inQ a p (ua p h1 h3) haB h2
    by_cases hbB : b ∈ B
    · have wQ : ∀ p, S.Wall p → p ∈ S.A \ B → S.org p ≠ w :=
        fun p h1 h2 h3 => inB b p (ub p h1 h3) hbB h2
      exact H.crossed H' hP hBQ rfl hcB hcQ hl zB wQ
    · have wB : ∀ p, S.Wall p → p ∈ B → S.org p ≠ w :=
        fun p h1 h2 h3 => inQ b p (ub p h1 h3) hbB h2
      exact H.no_walls hP hcB hl zB wB

end Dbl
end Double

/-! ## No two links with the same ends; the three vertices of a triangle -/
section NoDouble
variable {D V : Type} [DecidableEq D] {S : Reg D V} {r : Rule V} {d x y : D} {k ν : ℕ}
  {ln : V → ℕ} {o : ℕ}

/-- `S` is still connected if the gluing is undone at one link -/
theorem Min.unlink_conn (M : Min ν r S d k) (hx : S.Link x) : (S.unlink x).Conn := by
  have hg : S.Glued := M.glued
  refine ⟨M.conn.1, fun C hC hne => ?_⟩
  by_contra hCA
  have hCt : S.TSet C := hC.1
  have hCA' : C ≠ S.A := hCA
  have h2 : 2 ≤ (S.exits C).card := M.two_exits hCt hne hCA'
  -- only `x` and its partner can leave `C`, and not both
  have hsub : ∀ p ∈ S.exits C, p = x ∨ p = S.lk x := by
    intro p hp
    obtain ⟨p1, p2, p3⟩ := mem_exits.1 hp
    by_contra hno
    have h3 : (S.unlink x).lk p = S.lk p := unlink_lk_ne hno
    have h4 : (S.unlink x).Link p :=
      (hg.link_unlink hx).2 ⟨p2, fun e => hno (Or.inl e), fun e => hno (Or.inr e)⟩
    have h5 : (S.unlink x).lk p ∈ C := hC.2 p p1 h4
    rw [h3] at h5
    exact p3 h5
  have h3 : 1 < (S.exits C).card := by omega
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.1 h3
  obtain ⟨p1, _, p3⟩ := mem_exits.1 hp
  obtain ⟨q1, _, q3⟩ := mem_exits.1 hq
  rcases hsub p hp with e1 | e1
  · rcases hsub q hq with e2 | e2
    · exact hpq (e1.trans e2.symm)
    · rw [e1] at p3
      rw [e2] at q1
      exact p3 q1
  · rcases hsub q hq with e2 | e2
    · rw [e1] at p1
      rw [e2] at q3
      exact q3 p1
    · exact hpq (e1.trans e2.symm)

/-- Two links with the same ends cut `S` into two parts. First the gluing is undone at `x`: the
curves of its two ends become one, so both ends of `y` lie on the same curve, and `y` is the only
link that leaves some part -/
theorem Min.cut_double (M : Min ν r S d k) (hP : S.Piece ln o) (hx : S.Link x) (hy : S.Link y)
    (hxy : x ≠ y) (h1 : S.org x = S.org y) (h2 : S.dst x = S.dst y) :
    ∃ B, S.TSet B ∧ S.exits B = {y, S.lk x} := by
  have hg : S.Glued := hP.toGlued
  have hl : ln (S.org x) ≠ ln (S.dst x) := M.two_lines hP hx
  have hylk : y ≠ S.lk x := by
    intro e
    have k1 : S.org y = S.dst x := (congrArg S.org e).trans (hg.ends x hx)
    exact hl (congrArg ln (h1.trans k1))
  have hyx : y ≠ x := fun e => hxy e.symm
  have hyn : ¬ (y = x ∨ y = S.lk x) := by
    rintro (e | e)
    · exact hyx e
    · exact hylk e
  have hUy : (S.unlink x).Link y := (hg.link_unlink hx).2 ⟨hy, hyx, hylk⟩
  -- the curve of `org x` goes into that of `dst x`
  obtain ⟨f, fa, fo⟩ : ∃ f : ℕ → ℕ, f (ln (S.org x)) = ln (S.dst x) ∧
      ∀ i, i ≠ ln (S.org x) → f i = i := by
    refine ⟨fun i => if i = ln (S.org x) then ln (S.dst x) else i, ?_, ?_⟩
    · show (if ln (S.org x) = ln (S.org x) then ln (S.dst x) else ln (S.org x)) = ln (S.dst x)
      exact ite_eq_left rfl
    · intro i hi
      show (if i = ln (S.org x) then ln (S.dst x) else i) = i
      exact ite_eq_right hi
  have fb : f (ln (S.dst x)) = ln (S.dst x) := fo (ln (S.dst x)) hl.symm
  have hUl : (S.unlink x).Lab fun p => f (ln (S.org p)) := by
    constructor
    · intro p hp
      obtain ⟨k1, k2, k3⟩ := (hg.link_unlink hx).1 hp
      have k4 : ¬ (p = x ∨ p = S.lk x) := by
        rintro (e | e)
        · exact k2 e
        · exact k3 e
      have k5 : (S.unlink x).lk p = S.lk p := unlink_lk_ne k4
      have k6 : S.org (S.nx (S.lk p)) = S.org p := hg.org_back k1
      show f (ln (S.org (S.nx ((S.unlink x).lk p)))) = f (ln (S.org p))
      rw [k5, k6]
    · intro p hp
      have hpA : p ∈ S.A := hp.1
      show f (ln (S.dst p)) = f (ln (S.org p))
      by_cases c1 : p = x
      · rw [c1]
        exact fb.trans fa.symm
      · by_cases c2 : p = S.lk x
        · have k5 : S.dst (S.lk x) = S.org x := hg.org_back hx
          have k6 : S.org (S.lk x) = S.dst x := hg.ends x hx
          rw [c2, k5, k6]
          exact fa.trans fb.symm
        · have c3 : ¬ S.Link p := fun k1 => hp.2 ((hg.link_unlink hx).2 ⟨k1, c1, c2⟩)
          exact congrArg f (hP.wall p ⟨hpA, c3⟩)
  have flat : (S.unlink x).A.card + 12 ≤
      6 * ((S.unlink x).A.image fun p => f (ln (S.org p))).card + 3 * (S.unlink x).W.card := by
    have k1 : (S.labels ln).erase (ln (S.org x)) ⊆ S.A.image fun p => f (ln (S.org p)) := by
      intro i hi
      obtain ⟨j1, j2⟩ := Finset.mem_erase.1 hi
      obtain ⟨p, hp, hpi⟩ := mem_labels.1 j2
      have j3 : f (ln (S.org p)) = i := by
        rw [hpi]
        exact fo i j1
      exact Finset.mem_image.2 ⟨p, hp, j3⟩
    have k2 : ((S.labels ln).erase (ln (S.org x))).card ≤
        (S.A.image fun p => f (ln (S.org p))).card := Finset.card_le_card k1
    have k3 : ln (S.org x) ∈ S.labels ln := mem_labels.2 ⟨x, hx.1, rfl⟩
    have k4 : ((S.labels ln).erase (ln (S.org x))).card + 1 = (S.labels ln).card :=
      Finset.card_erase_add_one k3
    have k5 : (S.unlink x).W.card = S.W.card + 2 := hg.card_W_unlink hx
    have k6 : S.A.card + 12 ≤ 6 * (S.labels ln).card + 3 * S.W.card := hP.flat
    show S.A.card + 12 ≤
      6 * (S.A.image fun p => f (ln (S.org p))).card + 3 * (S.unlink x).W.card
    omega
  have he : f (ln (S.org ((S.unlink x).nx y))) = f (ln (S.org y)) := by
    show f (ln (S.dst y)) = f (ln (S.org y))
    rw [← h1, ← h2]
    exact fb.trans fa.symm
  obtain ⟨B, hBt, hBA, hBx⟩ :=
    exit_of_same_line (f := fun p => f (ln (S.org p))) (hg.unlink hx) (M.unlink_conn hx) hUl flat
      hUy he
  -- back in `S`
  have hB : S.TSet B := hBt
  have hBA' : B ≠ S.A := hBA
  have hyU : y ∈ (S.unlink x).exits B := by
    rw [hBx]
    exact Finset.mem_singleton_self y
  obtain ⟨hyB, _, hyo⟩ := mem_exits.1 hyU
  have kyl : (S.unlink x).lk y = S.lk y := unlink_lk_ne hyn
  rw [kyl] at hyo
  have hye : y ∈ S.exits B := mem_exits.2 ⟨hyB, hy, hyo⟩
  have hsub : ∀ p ∈ S.exits B, p = y ∨ p = x ∨ p = S.lk x := by
    intro p hp
    obtain ⟨p1, p2, p3⟩ := mem_exits.1 hp
    by_cases c : p = x ∨ p = S.lk x
    · exact Or.inr c
    · have q1 : (S.unlink x).lk p = S.lk p := unlink_lk_ne c
      have q2 : (S.unlink x).Link p :=
        (hg.link_unlink hx).2 ⟨p2, fun e => c (Or.inl e), fun e => c (Or.inr e)⟩
      have q3 : (S.unlink x).lk p ∉ B := by
        rw [q1]
        exact p3
      have q4 : p ∈ (S.unlink x).exits B := mem_exits.2 ⟨p1, q2, q3⟩
      rw [hBx] at q4
      exact Or.inl (Finset.mem_singleton.1 q4)
  have h3 : 2 ≤ (S.exits B).card := M.two_exits hB ⟨y, hyB⟩ hBA'
  have h4 : 1 < (S.exits B).card := by omega
  obtain ⟨q, hq, hqy⟩ := Finset.exists_mem_ne h4 y
  by_cases c : S.lk x ∈ S.exits B
  · refine ⟨B, hB, ?_⟩
    ext p
    rw [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hp
      rcases hsub p hp with e | e | e
      · exact Or.inl e
      · exfalso
        rw [e] at hp
        exact (mem_exits.1 hp).2.2 (mem_exits.1 c).1
      · exact Or.inr e
    · rintro (e | e)
      · rw [e]
        exact hye
      · rw [e]
        exact c
  · -- `x` and `y` would leave `B` in the same direction
    exfalso
    have hxe : x ∈ S.exits B := by
      rcases hsub q hq with e | e | e
      · exact absurd e hqy
      · rw [e] at hq
        exact hq
      · rw [e] at hq
        exact absurd hq c
    have hex : S.exits B = {y, x} := by
      ext p
      rw [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hp
        rcases hsub p hp with e | e | e
        · exact Or.inl e
        · exact Or.inr e
        · rw [e] at hp
          exact absurd hp c
      · rintro (e | e)
        · rw [e]
          exact hye
        · rw [e]
          exact hxe
    exact not_same_way hP hB hex hyx h1 h2 hl

/-- **Two links with the same two ends are equal** (Lemma 4.5(a)) -/
theorem Min.no_double (M : Min ν r S d k) (hx : S.Link x) (hy : S.Link y) (h1 : S.org x = S.org y)
    (h2 : S.dst x = S.dst y) : x = y := by
  by_contra hxy
  obtain ⟨ln, o, hP⟩ := M.ok
  have hg : S.Glued := hP.toGlued
  have hl : ln (S.org x) ≠ ln (S.dst x) := M.two_lines hP hx
  obtain ⟨B, hB, hex⟩ := M.cut_double hP hx hy hxy h1 h2
  have H : S.Dbl B x y (S.org x) (S.dst x) :=
    { ts := hB
      lx := hx
      ly := hy
      ox := rfl
      oy := h1.symm
      dx := rfl
      dy := h2.symm
      ex := hex }
  have H' : S.Dbl (S.A \ B) y x (S.org x) (S.dst x) := H.compl hg
  have c1 : (S.exits B).card ≤ 2 := by
    rw [hex]
    exact Finset.card_le_two
  have c2 : (S.exits (S.A \ B)).card ≤ 2 := by
    rw [hg.exits_compl hB]
    exact c1
  have hcB : (S.res B).Conn := M.conn_of_exits hB ⟨y, H.y_mem⟩ (by omega)
  have hcQ : (S.res (S.A \ B)).Conn := M.conn_of_exits H'.ts ⟨x, H'.y_mem⟩ (by omega)
  exact H.impossible hP M.exact hcB hcQ hl

/-- **No side joins a vertex to itself** (Lemma 4.5(a)) -/
theorem Min.ends_ne (M : Min ν r S d k) (hx : x ∈ S.A) : S.org x ≠ S.dst x := by
  obtain ⟨ln, o, hP⟩ := M.ok
  have hg : S.Glued := hP.toGlued
  by_cases hl : S.Link x
  · exact fun e => M.two_lines hP hl (congrArg ln e)
  · -- the two other sides would be links with the same ends
    intro e
    obtain ⟨h1, h2⟩ := M.links_of_wall ⟨hx, hl⟩
    have h3 : S.Link (S.lk (S.pv x)) := Link.symm hg h2
    have e1 : S.org (S.lk (S.pv x)) = S.org x := (hg.ends (S.pv x) h2).trans (hg.dst_pv hx)
    have e2 : S.dst (S.lk (S.pv x)) = S.org (S.pv x) := hg.org_back h2
    have e3 : S.org (S.lk (S.pv x)) = S.org (S.nx x) := e1.trans e
    have e4 : S.dst (S.lk (S.pv x)) = S.dst (S.nx x) := e2
    have e5 : S.lk (S.pv x) = S.nx x := M.no_double h3 h1 e3 e4
    refine hP.lk_not_mem_tri' hx pv_mem_tri h2 ?_
    rw [e5]
    exact nx_mem_tri

/-- the three vertices of a triangle are different -/
theorem Min.corners (M : Min ν r S d k) (hx : x ∈ S.A) :
    S.org x ≠ S.dst x ∧ S.dst x ≠ S.org (S.pv x) ∧ S.org (S.pv x) ≠ S.org x := by
  have hg : S.Glued := M.glued
  have h1 : S.org (S.nx x) ≠ S.dst (S.nx x) := M.ends_ne (hg.nxA x hx)
  have h2 : S.org (S.pv x) ≠ S.dst (S.pv x) := M.ends_ne (hg.pvA hx)
  rw [hg.dst_pv hx] at h2
  exact ⟨M.ends_ne hx, h1, h2⟩

end NoDouble

end Reg
end Corners
