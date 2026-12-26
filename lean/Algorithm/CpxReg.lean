module

public import Algorithm.Cpx
public import Corners.Core.CapAlone
public import Corners.Core.SideDefs
public import Corners.Core.Sound
public import Corners.Dir.Cap

/-!
# The tables as a complex

Not needed to read the final theorem.  `S.reg g` is the complex (`Corners.Reg`) with the tables of `S` and the
angles `g`.  `Fresh K S d g`: at the start `S` is a complex in the plane, its names are numbers of corners in
the list `K`, and `d` is a dart of it.

The file shows that the functions of `Cpx.lean` do what the definitions in `Corners/Core` say:
* the tests are those of the core (`link_iff`, `leaf_iff`, …);
* the new complexes are those of the core, as equalities (`reg_ask`, `reg_flip`, `reg_mir`, …);
* the only question to the input (`left`) is the question `Dir.Ask`, also in the mirror image (`left_iff`);
* `S.Fine K g pt`: `S` is a complex with the angles `g`, and its directions fit.  The tests for "reflex",
  "flippable" and "convex" are right for such an `S`, and parts, flips and mirror images are again complexes
  with fitting directions.
-/

@[expose] public section

open Real

namespace Algorithm

open Corners Corners.Dir

namespace Cpx

/-- The row of a dart, if the table is written down with a function. -/
theorem row_range {A : List ℕ} {N : ℕ} {f : ℕ → Row} {o : Bool} {x : ℕ} (hx : x < N) :
    (⟨A, (List.range N).map f, o⟩ : Cpx).row x = f x := by
  unfold row
  rw [List.getD_eq_getElem _ _ (by simpa using hx)]
  simp

/-- **The complex**: the tables as functions, with the angles `g`. -/
noncomputable def reg (S : Cpx) (g : ℕ → ℝ) : Reg ℕ ℕ := ⟨S.A.toFinset, S.n, S.l, S.v, g, S.e, S.a⟩

end Cpx

/-- **What a complex is like at the start.**  `S` is a complex in the plane with the root `d`; the names of its
vertices are numbers of corners in `K`, and `g` are its angles. -/
structure Fresh (K : List Pt) (S : Cpx) (d : ℕ) (g : ℕ → ℝ) : Prop where
  root : d ∈ S.A
  nodup : S.A.Nodup
  o : S.o = false
  lt : ∀ z ∈ S.A, z < S.T.length
  dir : ∀ z ∈ S.A, S.u z = (S.v z, S.v (S.n z))
  pos : ∀ z ∈ S.A, 0 < ccw (K.getD (S.v z) (0, 0)) (K.getD (S.v (S.n z)) (0, 0))
    (K.getD (S.v (S.p z)) (0, 0))
  names : ∀ z ∈ S.A, S.v z < K.length
  am : ∀ z ∈ S.A, S.a z = 0
  ok : (S.reg g).OK
  exact : (S.reg g).Exact
  g : ∀ z ∈ S.A, g z = angl (K.getD (S.v z) (0, 0)) (K.getD (S.v (S.n z)) (0, 0))
    (K.getD (S.v (S.p z)) (0, 0)) / π

namespace Cpx

variable {S : Cpx} {g : ℕ → ℝ} {pt : ℕ → Pt} {K : List Pt} {z : List ℕ} {x y s d : ℕ} {B W V X : List ℕ}

/-! ### 1. Tables -/

/-- a dart outside the table -/
theorem row_out (h : S.T.length ≤ x) : S.row x = blank x := by
  unfold row
  exact List.getD_eq_default _ _ h

/-- a table that is written down with a function -/
theorem row_table {A : List ℕ} {N : ℕ} {f : ℕ → Row} {o : Bool} (h : ∀ x, N ≤ x → f x = blank x) :
    (⟨A, (List.range N).map f, o⟩ : Cpx).row = f := by
  funext x
  by_cases hx : x < N
  · exact row_range hx
  · rw [h x (by omega)]
    exact row_out (by simpa using hx)

/-- **The table of a new complex** is the function with which it is written down -/
theorem row_put {A : List ℕ} {f : ℕ → Row} (h : ∀ x, S.T.length ≤ x → f x = blank x) : (S.put A f).row = f :=
  row_table h

/-- a complex whose rows are given by a function -/
theorem reg_row {T : Cpx} {f : ℕ → Row} (h : T.row = f) : T.reg g = ⟨T.A.toFinset, fun x => (f x).1,
    fun x => (f x).2.1, fun x => (f x).2.2.1, g, fun x => (f x).2.2.2.2.1, fun x => (f x).2.2.2.2.2⟩ := by
  subst h; rfl

theorem u_row {T : Cpx} {f : ℕ → Row} (h : T.row = f) : T.u = fun x => (f x).2.2.2.1 := by
  subst h; rfl

/-- a list of darts in the table, without repetition -/
structure Tab (S : Cpx) : Prop where
  nodup : S.A.Nodup
  lt : ∀ x ∈ S.A, x < S.T.length

theorem n_out (h : S.T.length ≤ x) : S.n x = x := by unfold n; rw [row_out h]; rfl
theorem l_out (h : S.T.length ≤ x) : S.l x = x := by unfold l; rw [row_out h]; rfl
theorem v_out (h : S.T.length ≤ x) : S.v x = x := by unfold v; rw [row_out h]; rfl
theorem u_out (h : S.T.length ≤ x) : S.u x = (0, 0) := by unfold u; rw [row_out h]; rfl
theorem e_out (h : S.T.length ≤ x) : S.e x = 0 := by unfold e; rw [row_out h]; rfl
theorem a_out (h : S.T.length ≤ x) : S.a x = 0 := by unfold a; rw [row_out h]; rfl

/-! ### 2. The tests -/

@[simp] theorem mem_A : x ∈ (S.reg g).A ↔ x ∈ S.A := List.mem_toFinset
@[simp] theorem reg_nx : (S.reg g).nx x = S.n x := rfl
@[simp] theorem reg_lk : (S.reg g).lk x = S.l x := rfl
@[simp] theorem reg_org : (S.reg g).org x = S.v x := rfl
@[simp] theorem reg_ang : (S.reg g).ang x = g x := rfl
@[simp] theorem reg_dm : (S.reg g).dm x = S.e x := rfl
@[simp] theorem reg_am : (S.reg g).am x = S.a x := rfl
@[simp] theorem reg_pv : (S.reg g).pv x = S.p x := rfl
@[simp] theorem reg_dst : (S.reg g).dst x = S.w x := rfl

theorem mem_tri : y ∈ (S.reg g).tri x ↔ y ∈ S.tri x := by
  rw [Reg.mem_tri]
  simp only [tri, List.mem_cons, List.not_mem_nil, or_false, reg_nx, reg_pv]

theorem tri_fin : (S.tri x).toFinset = (S.reg g).tri x := by
  ext y
  rw [List.mem_toFinset, mem_tri]

theorem link_iff : S.link x = true ↔ (S.reg g).Link x := by
  simp only [link, decide_eq_true_eq, Reg.Link, mem_A, reg_lk]

theorem wall_iff : S.wall x = true ↔ (S.reg g).Wall x := by
  simp only [wall, decide_eq_true_eq, Reg.Wall, mem_A, link_iff (g := g)]

theorem leaf_iff : S.leaf x = true ↔ (S.reg g).Leaf x := by
  have e : ((S.tri x).filter fun y => S.link y).dedup.length =
      (((S.reg g).tri x).filter fun y => (S.reg g).Link y).card := by
    rw [← List.card_toFinset]
    congr 1
    ext y
    rw [List.mem_toFinset, List.mem_filter, Finset.mem_filter, mem_tri, link_iff (g := g)]
  unfold leaf Reg.Leaf
  rw [decide_eq_true_eq, mem_A, e]

theorem front_iff : S.front x = true ↔ (S.reg g).Front x := by
  simp only [front, decide_eq_true_eq, Reg.Front, mem_tri, reg_dm]

theorem jn_iff : S.jn x = true ↔ (S.reg g).Jn x := by
  simp only [jn, decide_eq_true_eq, Reg.Jn, mem_tri, link_iff (g := g)]

theorem wt_iff : S.wt x = true ↔ (S.reg g).WT x := by
  simp only [wt, decide_eq_true_eq, Reg.WT, Reg.Post, wall_iff (g := g), link_iff (g := g), reg_dm, reg_nx,
    reg_pv, and_assoc]

theorem hit_iff {G : List ℕ} : S.hit G x = true ↔ (S.reg g).Hit G.toFinset x := by
  simp only [hit, decide_eq_true_eq, Reg.Hit, mem_tri, reg_org, List.mem_toFinset]

theorem inn_iff {c : ℕ} : S.inn X c = true ↔ (S.reg g).Inn X.toFinset c := by
  simp only [inn, decide_eq_true_eq, Reg.Inn, List.mem_toFinset, wall_iff (g := g), reg_org, reg_dst]

theorem mem_out : x ∈ S.out B ↔ x ∈ S.A ∧ x ∉ B := by
  unfold out
  rw [List.mem_filter, decide_eq_true_eq]

theorem out_fin : (S.out B).toFinset = (S.reg g).A \ B.toFinset := by
  ext y
  rw [List.mem_toFinset, mem_out, Finset.mem_sdiff, mem_A, List.mem_toFinset]

theorem out_nodup (h : S.A.Nodup) : (S.out B).Nodup := h.filter _

theorem full_fin {c : ℕ} : (S.full c).toFinset = (S.reg g).full c := by
  ext y
  have e : y ∈ (S.reg g).full c ↔ y ∈ (S.reg g).A ∧ ∃ t ∈ (S.reg g).tri y, (S.reg g).org t = c ∧
      (((S.reg g).Wall ((S.reg g).nx t) ∧ (S.reg g).dm ((S.reg g).nx t) = 0) ∨ 0 < (S.reg g).dm t ∨
        0 < (S.reg g).dm ((S.reg g).pv t)) := by
    unfold Reg.full
    exact @Finset.mem_filter _ _ (_) _ _
  unfold full
  rw [e, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, mem_A]
  simp only [mem_tri, wall_iff (g := g), reg_org, reg_dm, reg_nx, reg_pv]

/-- `val` is `val6`, that is, `6 (w - 1)` for the weight `w` -/
theorem val_eq (h : S.A.Nodup) : S.val = (S.reg g).val6 := by
  have h1 : (S.reg g).A.card = S.A.length := List.toFinset_card_of_nodup h
  have h2 : (S.reg g).W.card = (S.A.filter fun x => S.wall x).length := by
    rw [← List.toFinset_card_of_nodup (h.filter _)]
    congr 1
    ext y
    rw [Reg.mem_W, List.mem_toFinset, List.mem_filter, wall_iff (g := g)]
    exact ⟨fun k => ⟨mem_A.1 k.1, k⟩, fun k => k.2⟩
  have h3 : ∑ x ∈ (S.reg g).A, (S.reg g).dm x = (S.A.map fun x => S.e x).sum := List.sum_toFinset _ h
  have h4 : ∑ x ∈ (S.reg g).A, (S.reg g).am x = (S.A.map fun x => S.a x).sum := List.sum_toFinset _ h
  unfold val Reg.val6
  rw [h1, h2, h3, h4]

theorem capE_fin : (S.capE x y).toFinset = (S.reg g).capE x y := by
  unfold capE Reg.capE
  rw [List.toFinset_append, List.toFinset_append, tri_fin (g := g), tri_fin (g := g)]
  by_cases hj : (S.reg g).Jn (S.l y)
  · rw [ite_eq_left (jn_iff.2 hj), tri_fin (g := g)]
    exact congrArg (fun t : Finset ℕ => (S.reg g).tri (S.l x) ∪ (S.reg g).tri (S.l y) ∪ t)
      (ite_eq_left hj).symm
  · rw [ite_eq_right fun k => hj (jn_iff.1 k)]
    exact congrArg (fun t : Finset ℕ => (S.reg g).tri (S.l x) ∪ (S.reg g).tri (S.l y) ∪ t)
      (ite_eq_right hj).symm

/-! ### 3. The new complexes -/

theorem reg_res : (S.res B).reg g = (S.reg g).res B.toFinset := rfl

theorem reg_ask (hW : ∀ x ∈ W, x < S.T.length) (hV : ∀ x ∈ V, x < S.T.length) :
    (S.ask B W V).reg g = ((S.reg g).res B.toFinset).more (fun x => W.count x) fun x => V.count x := by
  unfold ask
  rw [reg_row (row_put fun x hx => ?_)]
  · rfl
  · rw [n_out hx, l_out hx, v_out hx, u_out hx, e_out hx, a_out hx,
      List.count_eq_zero.2 fun k => by have := hW x k; omega,
      List.count_eq_zero.2 fun k => by have := hV x k; omega]
    rfl

/-- a dart that is not in use begins its own fan -/
theorem home_of_not_mem (h : x ∉ S.A) : S.home x = x := by
  unfold home
  refine Function.iterate_fixed ?_ _
  have e : ¬ S.link x = true := fun k => h (mem_A.1 (link_iff (g := fun _ => 0).1 k).1)
  exact ite_eq_right e

theorem reg_renew (h : S.Tab) : S.renew.reg g = (S.reg g).ren S.home := by
  unfold renew
  rw [reg_row (row_put fun x hx => ?_)]
  · rfl
  · rw [n_out hx, l_out hx, home_of_not_mem fun k => by have := h.lt x k; omega, u_out hx, e_out hx, a_out hx]
    rfl

theorem reg_unlink : (S.unlink s).reg g = (S.reg g).unlink s := by
  unfold unlink
  rw [reg_row (row_put fun x hx => ?_)]
  · rfl
  · rw [n_out hx, l_out hx, v_out hx, u_out hx, e_out hx, a_out hx, ite_self]
    rfl

theorem cyc_iff : S.cyc x = true ↔ S.n (S.n (S.n x)) = x := by
  unfold cyc
  rw [decide_eq_true_eq]

theorem row_mir : S.mir.row = fun x => (if S.cyc x then S.n (S.n x) else S.n x, S.l x,
    if S.cyc x then S.v (S.n x) else S.v x, rev (S.u x), S.e x, if S.cyc x then S.a (S.n x) else S.a x) := by
  refine row_table fun x hx => ?_
  rw [n_out hx, n_out hx, l_out hx, v_out hx, u_out hx, e_out hx, a_out hx]
  simp only [ite_self]
  rfl

theorem reg_mir : S.mir.reg (S.reg g).mir.ang = (S.reg g).mir := by
  rw [reg_row row_mir]
  refine Reg.ext rfl (funext fun x => ?_) rfl (funext fun x => ?_) rfl rfl (funext fun x => ?_)
  · exact if_congr cyc_iff rfl rfl
  · exact if_congr cyc_iff rfl rfl
  · exact if_congr cyc_iff rfl rfl

theorem u_mir : S.mir.u = fun x => rev (S.u x) := by
  funext x
  unfold u
  rw [row_mir]
  rfl

theorem reg_flip (h : S.Tab) (hG : (S.reg g).Glued) (hs : S.link s = true) {r : Rule ℕ}
    (hr : (S.reg g).swb r s = S.o) :
    (S.flip s).reg ((S.reg g).flip r s).ang = (S.reg g).flip r s ∧ (S.flip s).u = (S.reg g).turnU r S.u s := by
  have hl : (S.reg g).Link s := link_iff.1 hs
  have m0 := h.lt s (mem_A.1 hl.1)
  have m1 := h.lt _ (mem_A.1 (hG.nxA s hl.1))
  have m2 := h.lt _ (mem_A.1 (hG.pvA hl.1))
  have m3 := h.lt _ (mem_A.1 hl.2.1)
  have m4 := h.lt _ (mem_A.1 (hG.nxA _ hl.2.1))
  have m5 := h.lt _ (mem_A.1 (hG.pvA hl.2.1))
  simp only [reg_nx, reg_lk, reg_pv] at m0 m1 m2 m3 m4 m5
  have e1 : (S.reg g).s1 r s = S.s1 s := by unfold Reg.s1 s1; rw [hr]; rfl
  have e2 : (S.reg g).s2 r s = S.s2 s := by unfold Reg.s2 s2; rw [hr]; rfl
  have m6 : S.s1 s < S.T.length := by unfold s1; split_ifs <;> assumption
  have m7 : S.s2 s < S.T.length := by unfold s2; split_ifs <;> assumption
  have key := row_put (S := S) (A := S.A) (f := fun x =>
    (if x = S.n (S.l s) then S.s1 s else if x = S.s1 s then S.p s else if x = S.p s then S.n (S.l s) else
      if x = S.n s then S.s2 s else if x = S.s2 s then S.p (S.l s) else if x = S.p (S.l s) then S.n s else S.n x,
     S.l x,
     if x = S.s1 s then S.v (S.p (S.l s)) else if x = S.s2 s then S.v (S.p s) else S.v x,
     if x = S.s1 s then ((S.u (S.p (S.l s))).1, (S.u (S.p s)).1) else
      if x = S.s2 s then ((S.u (S.p s)).1, (S.u (S.p (S.l s))).1) else S.u x,
     S.e x, S.a x)) fun x hx => by
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega),
        n_out hx, l_out hx, v_out hx, u_out hx, e_out hx, a_out hx]
      rfl
  constructor
  · unfold flip
    rw [reg_row key]
    unfold Reg.flip
    rw [e1, e2]
    rfl
  · unfold flip
    rw [u_row key]
    unfold Reg.turnU
    rw [e1, e2]
    rfl

theorem reg_cap {I : Input} (h : S.Tab) (hx : x ∈ S.A) (hx' : S.n x ∈ S.A) (hy : y ∈ S.A) {α β γ : ℝ} :
    (S.cap I X x y).reg ((S.reg g).capReg X.toFinset x (S.n x) y α β γ).ang =
        (S.reg g).capReg X.toFinset x (S.n x) y α β γ ∧
      (S.cap I X x y).u = fun z => if z = S.n x then S.capDir I X x y else S.u z := by
  have m0 := h.lt _ hx
  have m1 := h.lt _ hx'
  have m2 := h.lt _ hy
  have key := row_put (S := S) (A := S.A.filter fun z => decide (z ∉ X ∨ z = x ∨ z = S.n x ∨ z = y))
    (f := fun z =>
    (if z = x then S.n x else if z = S.n x then y else if z = y then x else S.n z, S.l z, S.v z,
      if z = S.n x then S.capDir I X x y else S.u z,
      if z = S.n x then 1 else if z = x ∨ z = y then 0 else S.e z,
      if z = x ∨ z = S.n x ∨ z = y then 0 else S.a z)) fun z hz => by
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        n_out hz, l_out hz, v_out hz, u_out hz, e_out hz, a_out hz]
      rfl
  constructor
  · unfold cap
    rw [reg_row key]
    refine Reg.ext ?_ rfl rfl (funext fun z => ?_) rfl rfl rfl
    · ext z
      have e : z ∈ ((S.reg g).capReg X.toFinset x (S.n x) y α β γ).A ↔
          (z ∈ S.A ∧ z ∉ X) ∨ z = x ∨ z = S.n x ∨ z = y := by
        unfold Reg.capReg
        simp only [Finset.mem_union, Finset.mem_sdiff, mem_A, List.mem_toFinset, Finset.mem_insert,
          Finset.mem_singleton]
      rw [e]
      show z ∈ (S.A.filter _).toFinset ↔ _
      rw [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro ⟨k1, k2 | k2⟩
        · exact Or.inl ⟨k1, k2⟩
        · exact Or.inr k2
      · rintro (⟨k1, k2⟩ | rfl | rfl | rfl)
        · exact ⟨k1, Or.inl k2⟩
        · exact ⟨hx, Or.inr (Or.inl rfl)⟩
        · exact ⟨hx', Or.inr (Or.inr (Or.inl rfl))⟩
        · exact ⟨hy, Or.inr (Or.inr (Or.inr rfl))⟩
    · show S.v z = if z = S.n x then S.v (S.n x) else S.v z
      split_ifs with k
      · rw [k]
      · rfl
  · exact u_row key

/-! ### 4. Corners and rules, seen by `S` -/

/-- the table of the corners; for a mirror image the corners are mirrored, too -/
noncomputable def tb (S : Cpx) (K : List Pt) : ℕ → Pt :=
  if S.o then mirP ∘ fun c => K.getD c (0, 0) else fun c => K.getD c (0, 0)

/-- the rule for the flips: the angles in the plane, or their mirror image -/
noncomputable def rule (S : Cpx) (pt : ℕ → Pt) : Rule ℕ :=
  if S.o then (Room.trueRule (mirP ∘ pt)).mir else Room.trueRule pt

theorem tb_true (h : S.o = true) : S.tb K = mirP ∘ fun c => K.getD c (0, 0) := by unfold tb; exact ite_eq_left h
theorem tb_false (h : S.o = false) : S.tb K = fun c => K.getD c (0, 0) := by unfold tb; rw [h]; rfl
theorem rule_true (h : S.o = true) : S.rule pt = (Room.trueRule (mirP ∘ pt)).mir := by
  unfold rule; exact ite_eq_left h
theorem rule_false (h : S.o = false) : S.rule pt = Room.trueRule pt := by unfold rule; rw [h]; rfl

/-- **The only question to the input** is the question of `Corners.Dir` -/
theorem left_iff {q r : ℕ × ℕ} (hq : q.1 < K.length ∧ q.2 < K.length) (hr : r.1 < K.length ∧ r.2 < K.length) :
    S.left (inputOf z K) q r = true ↔ Ask (S.tb K) q r := by
  unfold left
  cases h : S.o
  · rw [tb_false h]
    exact tn_input hq.1 hq.2 hr.1 hr.2
  · rw [tb_true h, ask_mir]
    exact tn_input hr.1 hr.2 hq.1 hq.2

theorem tb_mir : S.mir.tb K = mirP ∘ S.tb K := by
  cases h : S.o
  · rw [tb_false h, tb_true (S := S.mir) (by show (!S.o) = true; rw [h]; rfl)]
  · rw [tb_true h, tb_false (S := S.mir) (by show (!S.o) = false; rw [h]; rfl), mirP_comp]

theorem rule_mir : S.mir.rule (mirP ∘ pt) = (S.rule pt).mir := by
  cases h : S.o
  · rw [rule_false h, rule_true (S := S.mir) (by show (!S.o) = true; rw [h]; rfl), mirP_comp]
  · rw [rule_true h, rule_false (S := S.mir) (by show (!S.o) = false; rw [h]; rfl), Rule.mir_mir]

theorem rule_fair : Fair (S.rule pt) pt := by
  cases h : S.o
  · exact Or.inl (rule_false h)
  · exact Or.inr (rule_true h)

theorem rule_comap (q : ℕ → ℕ) : (S.rule pt).comap q = S.rule (pt ∘ q) := by
  cases h : S.o
  · rw [rule_false h, rule_false h]; rfl
  · rw [rule_true h, rule_true h]; rfl

theorem swb_rule : (S.reg g).swb (S.rule pt) x = S.o := by
  cases h : S.o
  · rw [rule_false h]; rfl
  · rw [rule_true h]; rfl

/-! ### 5. A complex with fitting angles -/

/-- `S` is a complex, `g` its angles, `pt` the points of its names, and the directions fit -/
structure Fine (S : Cpx) (K : List Pt) (g : ℕ → ℝ) (pt : ℕ → Pt) : Prop extends S.Tab where
  low : ∀ x ∈ S.A, (S.u x).1 < K.length ∧ (S.u x).2 < K.length
  ok : (S.reg g).OK
  dirs : (S.reg g).HasDirs (S.tb K) pt S.u

theorem Fine.glued (h : S.Fine K g pt) : (S.reg g).Glued := h.ok.glued

theorem angle_iff (h : S.Fine K g pt) (hx : x ∈ S.A) (hy : y ∈ S.A) :
    S.angle (inputOf z K) x y = true ↔ Ask (S.tb K) (S.u x) (rev (S.u y)) :=
  left_iff (h.low x hx) (h.low y hy).symm

/-- reflex -/
theorem isMk_iff (h : S.Fine K g pt) : S.isMk (inputOf z K) x = true ↔ (S.reg g).Mk x := by
  unfold isMk
  rw [decide_eq_true_eq, h.dirs.mk_iff h.glued, link_iff (g := g)]
  refine and_congr_right fun hl => not_congr (angle_iff h ?_ ?_)
  · exact mem_A.1 (h.glued.nxA _ hl.2.1)
  · exact mem_A.1 (h.glued.pvA hl.1)

/-- flippable -/
theorem flp_iff (h : S.Fine K g pt) : S.flp (inputOf z K) x = true ↔ (S.reg g).Flp x := by
  unfold flp
  rw [decide_eq_true_eq, h.dirs.flp_iff h.glued, link_iff (g := g)]
  refine and_congr_right fun hl => and_congr (angle_iff h ?_ ?_) (angle_iff h ?_ ?_)
  · exact mem_A.1 (h.glued.nxA _ hl.2.1)
  · exact mem_A.1 (h.glued.pvA hl.1)
  · exact mem_A.1 (h.glued.nxA _ hl.1)
  · exact mem_A.1 (h.glued.pvA hl.2.1)

/-- flippable and allowed -/
theorem may_iff (h : S.Fine K g pt) :
    S.may (inputOf z K) d x = true ↔ (S.reg g).Flp x ∧ (S.reg g).Free d x := by
  unfold may
  rw [decide_eq_true_eq, flp_iff h]
  simp only [List.mem_cons, List.not_mem_nil, or_false, Reg.Free, mem_tri, front_iff (g := g),
    leaf_iff (g := g), reg_lk]

/-- a reflex pair -/
theorem dflag_iff (h : S.Fine K g pt) {c : ℕ} :
    S.dflag (inputOf z K) d c = true ↔ (S.reg g).DFlag d c := by
  unfold dflag
  rw [decide_eq_true_eq, wt_iff (g := g), isMk_iff h, isMk_iff h, jn_iff (g := g), jn_iff (g := g),
    ← mem_tri (g := g), ← mem_tri (g := g), ← mem_tri (g := g)]
  exact ⟨fun ⟨a, b, c, d, e, f, k⟩ => ⟨a, b, c, d, e, f, k⟩,
    fun k => ⟨k.wt, k.nd, k.m1, k.m2, k.jn, k.nj, k.free⟩⟩

/-- the first wall that starts at `c`, if there is one -/
theorem fst_spec {c : ℕ} (h : ∃ q, (S.reg g).Wall q ∧ S.v q = c) :
    (S.reg g).Wall (S.fst c) ∧ S.v (S.fst c) = c := by
  obtain ⟨q, h1, h2⟩ := h
  unfold fst
  cases hf : S.A.find? fun q => decide (S.wall q ∧ S.v q = c) with
  | none =>
    have k := List.find?_eq_none.1 hf q (mem_A.1 h1.1)
    exact absurd (decide_eq_true ⟨wall_iff.2 h1, h2⟩) k
  | some b =>
    have k0 := List.find?_some hf
    have k := of_decide_eq_true k0
    exact ⟨wall_iff.1 k.1, k.2⟩

/-- the first wall that ends at `c`, if there is one -/
theorem lst_spec {c : ℕ} (h : ∃ q, (S.reg g).Wall q ∧ S.w q = c) :
    (S.reg g).Wall (S.lst c) ∧ S.w (S.lst c) = c := by
  obtain ⟨q, h1, h2⟩ := h
  unfold lst
  cases hf : S.A.find? fun q => decide (S.wall q ∧ S.w q = c) with
  | none =>
    have k := List.find?_eq_none.1 hf q (mem_A.1 h1.1)
    exact absurd (decide_eq_true ⟨wall_iff.2 h1, h2⟩) k
  | some b =>
    have k0 := List.find?_some hf
    have k := of_decide_eq_true k0
    exact ⟨wall_iff.1 k.1, k.2⟩

/-- convex -/
theorem conv_iff (h : S.Fine K g pt) (hE : (S.reg g).Exact) (hv : ∃ x ∈ S.A, S.v x = y) :
    S.conv (inputOf z K) y = true ↔ (S.reg g).tot y < 1 := by
  obtain ⟨x, hx, rfl⟩ := hv
  obtain ⟨ln, o, hP⟩ := id h.ok
  obtain ⟨a, b, ha, ea, hb, eb⟩ := hP.exists_ends hE (mem_A.2 hx)
  obtain ⟨p1, p2⟩ := fst_spec (g := g) (c := S.v x) ⟨a, ha, ea⟩
  obtain ⟨q1, q2⟩ := lst_spec (g := g) (c := S.v x) ⟨b, hb, eb⟩
  rw [h.dirs.tot_lt hP hE p1 p2 q1 q2]
  exact angle_iff h (mem_A.1 p1.1) (mem_A.1 q1.1)

theorem ask_len : (S.ask B W V).T.length = S.T.length := by
  unfold ask put
  rw [List.length_map, List.length_range]

theorem u_ask : (S.ask B W V).u = S.u := by
  funext x
  by_cases hx : x < S.T.length
  · unfold ask put u
    rw [row_range hx]
  · rw [u_out (S := S) (by omega), u_out (by rw [ask_len]; omega)]

/-- a part, with more demands -/
theorem Fine.ask (h : S.Fine K g pt) (hn : B.Nodup) (hB : (S.reg g).TSet B.toFinset)
    (hc : ((S.reg g).res B.toFinset).Conn)
    (hW : ∀ x ∈ W, x ∈ B ∧ ¬ ((S.reg g).res B.toFinset).Link x)
    (hV : ∀ x ∈ V, x ∈ B ∧ ¬ ((S.reg g).res B.toFinset).Link x) : (S.ask B W V).Fine K g pt := by
  have hBA : ∀ x ∈ B, x ∈ S.A := fun x hx => mem_A.1 (hB.1 (List.mem_toFinset.2 hx))
  have lW : ∀ x ∈ W, x < S.T.length := fun x hx => h.lt x (hBA x (hW x hx).1)
  have lV : ∀ x ∈ V, x < S.T.length := fun x hx => h.lt x (hBA x (hV x hx).1)
  have e := reg_ask (S := S) (g := g) (B := B) lW lV
  refine { nodup := hn, lt := fun x hx => ?_, low := fun x hx => ?_, ok := ?_, dirs := ?_ }
  · rw [ask_len]
    exact h.lt x (hBA x hx)
  · rw [u_ask]
    exact h.low x (hBA x hx)
  · rw [e]
    exact Reg.part_ok h.ok hB hc (fun x _ k => (hW x (List.count_pos_iff.1 k)).2)
      fun x _ k => (hV x (List.count_pos_iff.1 k)).2
  · rw [e, u_ask]
    exact (h.dirs.res hB).more (h.ok.part hB hc).glued _ _

/-- an allowed flip -/
theorem Fine.flip (h : S.Fine K g pt) (hf : (S.reg g).Flp s) (hx : (S.reg g).Free d s) :
    (S.flip s).Fine K ((S.reg g).flip (S.rule pt) s).ang pt := by
  obtain ⟨e1, e2⟩ := reg_flip h.toTab h.glued (link_iff.2 hf.1) (r := S.rule pt) swb_rule
  have m1 := h.low _ (mem_A.1 (h.glued.pvA hf.1.1))
  have m2 := h.low _ (mem_A.1 (h.glued.pvA hf.1.2.1))
  refine { nodup := h.nodup, lt := fun x hx => ?_, low := fun x hx => ?_, ok := ?_, dirs := ?_ }
  · have := h.lt x hx
    simpa [Cpx.flip, put] using this
  · rw [e2]
    unfold Reg.turnU
    split_ifs
    · exact ⟨m2.1, m1.1⟩
    · exact ⟨m1.1, m2.1⟩
    · exact h.low x hx
  · rw [e1]
    exact h.ok.flip hf
  · rw [e1, e2]
    exact h.dirs.flip h.glued rule_fair hf hx

/-- the mirror image -/
theorem Fine.mir (h : S.Fine K g pt) (ha : ∀ x ∈ S.A, S.a x = 0) :
    S.mir.Fine K (S.reg g).mir.ang (mirP ∘ pt) := by
  refine { nodup := h.nodup, lt := fun x hx => ?_, low := fun x hx => ?_, ok := ?_, dirs := ?_ }
  · have := h.lt x hx
    simpa [Cpx.mir] using this
  · rw [u_mir]
    exact (h.low x hx).symm
  · rw [reg_mir]
    exact h.ok.mir fun x hx => ha x (mem_A.1 hx)
  · rw [reg_mir, u_mir, tb_mir]
    exact h.dirs.mir h.glued

end Cpx

end Algorithm
