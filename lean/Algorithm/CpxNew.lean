module

public import Algorithm.CpxComp
public import Corners.Core.Ans

/-!
# Questions, answers, and their sizes

Not needed to read the final theorem.  `Ok K M (S, d)`: the complex `S` with the root `d` is a question of the
recursion, and its numbers are at most `M`.  `Spec K (S, d) G`: the list `G` is a right answer to it.  `cost` is
the number that every step makes smaller.

`S.new` is the complex `S` with exact names and a weight that is 2 modulo 3 (`new_fine`), so it is a question
(`child`), and its answer is an answer for `S` (`child_right`).
-/

@[expose] public section

namespace Algorithm

open Corners Corners.Dir

namespace Cpx

variable {S : Cpx} {g : ℕ → ℝ} {pt : ℕ → Pt} {K : List Pt} {z : List ℕ} {x y s d M : ℕ} {B W V X : List ℕ}

/-! ### 1. What a question and an answer are -/

/-- All numbers in the table are at most `M`; the number of demands on a dart in use can still grow with every
step that makes `A` smaller. -/
structure Small (S : Cpx) (M : ℕ) : Prop where
  len : S.T.length ≤ M
  ent : ∀ x ≤ M, S.n x ≤ M ∧ S.l x ≤ M ∧ S.v x ≤ M ∧ (S.u x).1 ≤ M ∧ (S.u x).2 ≤ M ∧ S.e x ≤ M ∧ S.a x ≤ M
  dem : ∀ x ∈ S.A, S.e x + S.A.length ≤ M ∧ S.a x + S.A.length ≤ M

/-- **A question** `(S, d)`: a complex with the root `d`, exact names, and a weight that is 2 modulo 3 -/
structure Ok (K : List Pt) (M : ℕ) (q : Cpx × ℕ) : Prop where
  fine : ∃ g pt, q.1.Fine K g pt
  exact : (q.1.reg 0).Exact
  root : q.2 ∈ q.1.A
  mod : q.1.val % 18 = 6
  small : q.1.Small M

/-- **A right answer**: for ALL angles and points that fit -/
structure Spec (K : List Pt) (q : Cpx × ℕ) (G : List ℕ) : Prop where
  nodup : G.Nodup
  names : ∀ c ∈ G, ∃ x ∈ q.1.A, q.1.v x = c
  ans : ∀ g pt, q.1.Fine K g pt → (q.1.reg g).Ans (q.1.rule pt) q.2 G.toFinset

/-- **What every step makes smaller** -/
def cost (I : Input) (q : Cpx × ℕ) : ℕ := q.1.A.length ^ 3 + q.1.rank I q.2

/-- the root of a part lies in it -/
theorem root_mem (hB : B ≠ []) : root d B ∈ B := by
  unfold root
  split_ifs with h
  · exact h
  · obtain ⟨b, B, rfl⟩ := List.exists_cons_of_ne_nil hB
    exact List.mem_cons_self

/-- the number of demands in a list with one dart -/
theorem count_replicate (x m : ℕ) : (fun y => (List.replicate m x).count y) = Reg.wishAt x m := by
  funext y
  unfold Reg.wishAt
  rw [List.count_replicate]
  by_cases h : y = x
  · subst h; simp
  · have h' : ¬ x = y := fun e => h e.symm
    simp [h, h']

theorem count_one (x : ℕ) : (fun y => [x].count y) = Reg.wishAt x 1 := count_replicate x 1

/-- the angles are not needed for exact names -/
theorem exact_iff {g' : ℕ → ℝ} : (S.reg g).Exact ↔ (S.reg g').Exact := Iff.rfl

/-- the weight of a question is `3 k + 2` for the number `k` of the program; so `val6` is `18 k + 6` -/
theorem Ok.val6 (h : Ok K M (S, d)) (hf : S.Fine K g pt) : (S.reg g).val6 = 18 * S.k + 6 := by
  have h1 : S.val % 18 = 6 := h.mod
  rw [← val_eq hf.nodup]
  unfold k
  omega

/-! ### 2. Exact names and a weight that is 2 modulo 3 -/

/-- the row of a dart, if it lies in the table or not -/
theorem row_put_ite {A : List ℕ} {f : ℕ → Row} :
    (S.put A f).row x = if x < S.T.length then f x else blank x := by
  split_ifs with hx
  · exact row_range hx
  · exact row_out (by unfold put; rw [List.length_map, List.length_range]; omega)

theorem put_len {A : List ℕ} {f : ℕ → Row} : (S.put A f).T.length = S.T.length := by
  unfold put
  rw [List.length_map, List.length_range]

/-- **`fill`** adds at most two demands on one wall -/
theorem fill_eq (hw : ∃ x ∈ S.A, S.wall x = true) : ∃ m c, S.fill = S.ask S.A (List.replicate m c) [] ∧
    c ∈ S.A ∧ S.wall c = true ∧ m ≤ 2 ∧ (6 ∣ S.val → (S.val + 6 * m) % 18 = 6) := by
  obtain ⟨x, hx, h1⟩ := hw
  cases hf : S.A.find? fun x => S.wall x with
  | none => exact absurd h1 (List.find?_eq_none.1 hf x hx)
  | some c =>
    refine ⟨((S.val + 11) / 18 * 18 + 6 - S.val) / 6, c, ?_, List.mem_of_find?_eq_some hf, List.find?_some hf,
      by omega, by omega⟩
    unfold fill
    rw [hf]
    rfl

theorem sum_count {A : Finset ℕ} {m c : ℕ} (hc : c ∈ A) : ∑ x ∈ A, (List.replicate m c).count x = m := by
  rw [Finset.sum_eq_single c, List.count_replicate_self]
  · exact fun b _ hb => List.count_eq_zero.2 fun k => hb (List.eq_of_mem_replicate k)
  · exact fun k => absurd hc k

/-- **Exact names**: the vertex gets the number of the wall where its fan begins -/
theorem renew_fine (h : S.Fine K g pt) : S.renew.Fine K g (pt ∘ S.v) ∧ (S.renew.reg g).Exact := by
  have hR := reg_renew (g := g) h.toTab
  have hG := h.glued
  obtain ⟨ln, o, hP⟩ := id h.ok
  have h2 : ∀ x ∈ (S.reg g).A, (S.reg g).Run x (S.home x) := fun x hx => home_run h.ok (mem_A.1 hx)
  have hp : ∀ z, (S.reg g).Link z → S.home ((S.reg g).lk z) = S.home ((S.reg g).nx z) := by
    intro z hz
    have l2 : (S.reg g).Link ((S.reg g).lk z) := hz.symm hG
    have e : (S.reg g).back ((S.reg g).lk z) = (S.reg g).nx z := congrArg (S.reg g).nx (hG.lk2 z hz.1)
    have r2 := h2 _ (hG.nxA z hz.1)
    rw [← e] at r2
    have r3 := Reg.Run.of_back l2 r2
    rw [e] at r3
    exact (h2 _ l2.1).unique r3
  have hw : ∀ z, (S.reg g).Wall z → S.home z = z := fun z hz => (h2 z hz.1).unique (Reg.Run.wall hz)
  have hE : (S.renew.reg g).Exact := by
    rw [hR]
    intro a b ha hb hab
    exact (hw a ha).symm.trans (Eq.trans hab (hw b hb))
  have hu : S.renew.u = S.u := by
    funext x
    unfold renew u
    rw [row_put_ite]
    split_ifs with hx
    · rfl
    · exact (congrArg (fun r : Row => r.2.2.2.1) (row_out (S := S) (by omega))).symm
  refine ⟨{ nodup := h.nodup, lt := fun x hx => ?_, low := fun x hx => ?_, ok := ?_, dirs := ?_ }, hE⟩
  · unfold renew
    rw [put_len]
    exact h.lt x hx
  · rw [hu]
    exact h.low x hx
  · rw [hR]
    exact ⟨_, o, Reg.Piece.ren (q := S.v) hP (fun z _ => home_v hG) hp⟩
  · rw [hR, hu]
    exact h.dirs.ren hG fun x _ => congrArg pt (home_v hG)

/-- what `new` does, step by step -/
theorem new_spec (h : S.Fine K g pt) : ∃ m c, S.new = S.renew.ask S.A (List.replicate m c) [] ∧
    c ∈ S.A ∧ ¬ (S.reg g).Link c ∧ m ≤ 2 ∧ ((S.reg g).val6 + 6 * m) % 18 = 6 ∧
    S.new.reg g = (S.renew.reg g).more (fun x => (List.replicate m c).count x) fun _ => 0 := by
  obtain ⟨hT, -⟩ := renew_fine h
  obtain ⟨ln, o, hP⟩ := id hT.ok
  obtain ⟨x, hx⟩ := hP.conn.1
  obtain ⟨w, hw, -⟩ := hP.name_has_wall hx
  obtain ⟨m, c, h1, h2, h3, h4, h5⟩ := fill_eq (S := S.renew) ⟨w, mem_A.1 hw.1, wall_iff.2 hw⟩
  have hv : S.renew.val = (S.reg g).val6 := by
    rw [val_eq (g := g) hT.nodup, reg_renew h.toTab]
    exact Reg.ren_val6 _ _
  have lc : ∀ x ∈ List.replicate m c, x < S.renew.T.length := by
    intro x hx
    rw [List.eq_of_mem_replicate hx]
    exact hT.lt c h2
  refine ⟨m, c, h1, h2, ?_, h4, ?_, ?_⟩
  · have k := (wall_iff (g := g).1 h3).2
    rw [reg_renew h.toTab] at k
    exact k
  · rw [← hv]
    refine h5 ?_
    rw [hv]
    exact h.glued.six_dvd
  · unfold new
    rw [h1, reg_ask lc (fun x hx => absurd hx List.not_mem_nil)]
    exact Reg.ext rfl rfl rfl rfl rfl rfl (funext fun x => congrArg (S.renew.a x + ·) List.count_nil)

/-- **`new`**: exact names, and a weight that is 2 modulo 3 -/
theorem new_fine (h : S.Fine K g pt) : S.new.Fine K g (pt ∘ S.v) ∧ (S.new.reg 0).Exact ∧ S.new.val % 18 = 6 ∧
    S.new.A = S.A ∧ S.new.o = S.o := by
  obtain ⟨hT, hE⟩ := renew_fine h
  obtain ⟨m, c, h1, h2, h3, h4, h5, h6⟩ := new_spec h
  obtain ⟨ln, o, hP⟩ := id hT.ok
  have hF : S.new.Fine K g (pt ∘ S.v) := by
    rw [h1]
    refine hT.ask hT.nodup hT.glued.tset_A hP.conn (fun x hx => ?_) fun x hx => absurd hx List.not_mem_nil
    rw [List.eq_of_mem_replicate hx]
    refine ⟨h2, fun k => h3 ?_⟩
    have k' : (S.renew.reg g).Link c := k
    rw [reg_renew h.toTab] at k'
    exact k'
  refine ⟨hF, ?_, ?_, rfl, rfl⟩
  · have k : (S.new.reg g).Exact := by rw [h6]; exact hE
    exact k
  · have hs : ∑ x ∈ (S.renew.reg g).A, (List.replicate m c).count x = m :=
      sum_count (mem_A (S := S.renew) |>.2 h2)
    rw [val_eq (g := g) hF.nodup, h6, Reg.val6_more, Finset.sum_const_zero, hs, reg_renew h.toTab, Reg.ren_val6]
    omega

/-- **A question that is asked** -/
theorem child {T : Cpx} {e : ℕ} (h : T.Fine K g pt) (he : e ∈ T.A) (hs : T.new.Small M) :
    Ok K M (T.new, e) := by
  obtain ⟨h1, h2, h3, -, -⟩ := new_fine h
  exact ⟨⟨g, _, h1⟩, h2, he, h3, hs⟩

/-- the names of `T.new` are walls, and `T.v` leads back -/
theorem new_v (h : S.Fine K g pt) (x : ℕ) : S.v (S.new.v x) = S.v x := by
  obtain ⟨m, c, -, -, -, -, -, h6⟩ := new_spec h
  have e : S.new.v x = S.home x := by
    have k := congrFun (congrArg Reg.org h6) x
    rw [reg_renew h.toTab] at k
    exact k
  rw [e]
  exact home_v h.glued

/-- **Its answer, in the names of `T`** -/
theorem child_right {T : Cpx} {e : ℕ} {G : List ℕ} (h : T.Fine K g pt) (hG : Spec K (T.new, e) G) :
    (T.reg g).Ans (T.rule pt) e (G.map fun c => T.v c).toFinset ∧
      ∀ c ∈ G.map (fun c => T.v c), ∃ x ∈ T.A, T.v x = c := by
  constructor
  · obtain ⟨m, c, h1, h2, h3, h4, h5, h6⟩ := new_spec h
    have k : (T.new.reg g).Ans (T.rule (pt ∘ T.v)) e G.toFinset := hG.ans g _ (new_fine h).1
    rw [h6] at k
    have hs : ∑ x ∈ (T.renew.reg g).A, (List.replicate m c).count x = m :=
      sum_count (mem_A (S := T.renew) |>.2 h2)
    have hv : ((T.renew.reg g).more (fun x => (List.replicate m c).count x) fun _ => 0).val6 =
        18 * (((T.reg g).val6 + 6 * m) / 18) + 6 := by
      rw [Reg.val6_more, Finset.sum_const_zero, hs, reg_renew h.toTab, Reg.ren_val6]
      omega
    have k1 := Reg.Ans.less (hs.trans_le h4) hv k
    rw [← rule_comap] at k1
    have k2 := Reg.Ans.push k1
    have e1 : (T.renew.reg g).push T.v = T.reg g := by
      rw [reg_renew h.toTab]
      exact Reg.ext rfl rfl rfl (funext fun x => home_v h.glued) rfl rfl rfl
    have e2 : (G.map fun c => T.v c).toFinset = G.toFinset.image T.v := by
      ext a
      simp only [List.mem_toFinset, List.mem_map, Finset.mem_image]
    rw [e1] at k2
    rw [e2]
    exact k2
  · intro c hc
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hc
    obtain ⟨x, hx, rfl⟩ := hG.names b hb
    exact ⟨x, hx, (new_v h x).symm⟩

/-! ### 3. Sizes -/

/-- all numbers of a row are at most `M` -/
def RowLe (M : ℕ) (r : Row) : Prop :=
  r.1 ≤ M ∧ r.2.1 ≤ M ∧ r.2.2.1 ≤ M ∧ r.2.2.2.1.1 ≤ M ∧ r.2.2.2.1.2 ≤ M ∧ r.2.2.2.2.1 ≤ M ∧ r.2.2.2.2.2 ≤ M

theorem rowLe_blank (hx : x ≤ M) : RowLe M (blank x) :=
  ⟨hx, hx, hx, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩

theorem rowLe_put {A : List ℕ} {f : ℕ → Row} (hx : x ≤ M) (h : RowLe M (f x)) : RowLe M ((S.put A f).row x) := by
  rw [row_put_ite]
  split_ifs
  · exact h
  · exact rowLe_blank hx

theorem e_put {A : List ℕ} {f : ℕ → Row} (h : (f x).2.2.2.2.1 = S.e x) : (S.put A f).e x = S.e x := by
  unfold e at h ⊢
  rw [row_put_ite]
  split_ifs with hx
  · exact h
  · exact (congrArg (fun r : Row => r.2.2.2.2.1) (row_out (S := S) (by omega))).symm

theorem a_put {A : List ℕ} {f : ℕ → Row} (h : (f x).2.2.2.2.2 = S.a x) : (S.put A f).a x = S.a x := by
  unfold a at h ⊢
  rw [row_put_ite]
  split_ifs with hx
  · exact h
  · exact (congrArg (fun r : Row => r.2.2.2.2.2) (row_out (S := S) (by omega))).symm

theorem e_put_le {A : List ℕ} {f : ℕ → Row} {m : ℕ} (h : (f x).2.2.2.2.1 ≤ m) : (S.put A f).e x ≤ m := by
  unfold e
  rw [row_put_ite]
  split_ifs
  · exact h
  · exact Nat.zero_le _

theorem a_put_le {A : List ℕ} {f : ℕ → Row} {m : ℕ} (h : (f x).2.2.2.2.2 ≤ m) : (S.put A f).a x ≤ m := by
  unfold a
  rw [row_put_ite]
  split_ifs
  · exact h
  · exact Nat.zero_le _

theorem l_put {A : List ℕ} {f : ℕ → Row} (h : (f x).2.1 = S.l x) : (S.put A f).l x = S.l x := by
  unfold l at h ⊢
  rw [row_put_ite]
  split_ifs with hx
  · exact h
  · exact (congrArg (fun r : Row => r.2.1) (row_out (S := S) (by omega))).symm

theorem e_ask_le : (S.ask B W V).e x ≤ S.e x + W.count x := e_put_le le_rfl

theorem a_ask_le : (S.ask B W V).a x ≤ S.a x + V.count x := a_put_le le_rfl

/-- the tests for links and walls see the partners only -/
theorem wall_put {A : List ℕ} {f : ℕ → Row} (h : ∀ x, (f x).2.1 = S.l x) :
    (S.put A f).wall x = (S.res A).wall x := by
  unfold wall link
  rw [l_put (h x)]
  rfl

theorem home_le (h : ∀ x ≤ M, S.n x ≤ M ∧ S.l x ≤ M) (hx : x ≤ M) : S.home x ≤ M := by
  unfold home
  induction S.A.length with
  | zero => exact hx
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    split_ifs
    · exact (h _ (h _ ih).2).1
    · exact ih

/-- the complex with new names is small, too -/
theorem Small.new {T : Cpx} (hw : ∃ x ∈ T.A, T.wall x = true) (h1 : T.T.length ≤ M)
    (h2 : ∀ x ≤ M, T.n x ≤ M ∧ T.l x ≤ M ∧ T.v x ≤ M ∧ (T.u x).1 ≤ M ∧ (T.u x).2 ≤ M ∧ T.e x ≤ M ∧ T.a x ≤ M)
    (h3 : ∀ x ∈ T.A, T.e x + 2 + T.A.length ≤ M ∧ T.a x + T.A.length ≤ M) : T.new.Small M := by
  have hw' : ∃ x ∈ T.renew.A, T.renew.wall x = true := by
    obtain ⟨x, hx, k⟩ := hw
    refine ⟨x, hx, ?_⟩
    unfold renew
    rw [wall_put]
    · exact k
    · exact fun _ => rfl
  obtain ⟨m, c, e1, hc, -, hm, -⟩ := fill_eq hw'
  have hcA : c ∈ T.A := hc
  have ee : ∀ x, T.renew.e x = T.e x := fun x => e_put rfl
  have ea : ∀ x, T.renew.a x = T.a x := fun x => a_put rfl
  have hr : ∀ x ≤ M, RowLe M (T.renew.row x) := by
    intro x hx
    obtain ⟨p1, p2, p3, p4⟩ := h2 x hx
    exact rowLe_put hx ⟨p1, p2, home_le (fun y hy => ⟨(h2 y hy).1, (h2 y hy).2.1⟩) hx, p4⟩
  have hcount : ∀ x, (List.replicate m c).count x ≤ 2 := fun x =>
    (List.count_le_length).trans (by rw [List.length_replicate]; exact hm)
  have hcount0 : ∀ x, x ≠ c → (List.replicate m c).count x = 0 := fun x hx =>
    List.count_eq_zero.2 fun k => hx (List.eq_of_mem_replicate k)
  unfold Cpx.new
  rw [e1]
  refine ⟨?_, fun x hx => ?_, fun x hx => ?_⟩
  · rw [ask_len]
    unfold renew
    rw [put_len]
    exact h1
  · obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := hr x hx
    refine rowLe_put hx ⟨p1, p2, p3, p4, p5, ?_, ?_⟩
    · show T.renew.e x + (List.replicate m c).count x ≤ M
      by_cases k : x = c
      · have := h3 x (k ▸ hcA)
        have := hcount x
        rw [ee]
        omega
      · rw [hcount0 x k]
        exact p6
    · exact p7
  · have hxA : x ∈ T.A := hx
    have q1 := h3 x hxA
    have q2 := e_ask_le (S := T.renew) (B := T.renew.A) (W := List.replicate m c) (V := []) (x := x)
    have q3 := a_ask_le (S := T.renew) (B := T.renew.A) (W := List.replicate m c) (V := []) (x := x)
    have q4 := hcount x
    rw [ee] at q2
    rw [ea, List.count_nil] at q3
    show _ + T.A.length ≤ M ∧ _ + T.A.length ≤ M
    omega

/-- a part with more demands -/
theorem ask_new_small (h : S.Small M) (hw : ∃ x ∈ B, (S.res B).wall x = true) (hB : ∀ x ∈ B, x ∈ S.A)
    (hlt : B.length + 3 ≤ S.A.length) (hW : ∀ x, W.count x ≤ 1) (hV : ∀ x, V.count x ≤ 1)
    (hWB : ∀ x ∈ W, x ∈ B) (hVB : ∀ x ∈ V, x ∈ B) : (S.sub B W V).Small M := by
  unfold sub
  refine Small.new ?_ ?_ (fun x hx => ?_) fun x hx => ?_
  · obtain ⟨x, hx, k⟩ := hw
    refine ⟨x, hx, ?_⟩
    unfold ask
    rw [wall_put]
    · exact k
    · exact fun _ => rfl
  · rw [ask_len]
    exact h.len
  · obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := h.ent x hx
    refine rowLe_put hx ⟨p1, p2, p3, p4, p5, ?_, ?_⟩
    · show S.e x + W.count x ≤ M
      by_cases k : x ∈ W
      · have := h.dem x (hB x (hWB x k))
        have := hW x
        omega
      · rw [List.count_eq_zero.2 k]
        exact p6
    · show S.a x + V.count x ≤ M
      by_cases k : x ∈ V
      · have := h.dem x (hB x (hVB x k))
        have := hV x
        omega
      · rw [List.count_eq_zero.2 k]
        exact p7
  · have hxB : x ∈ B := hx
    have q1 := h.dem x (hB x hxB)
    have q2 := e_ask_le (S := S) (B := B) (W := W) (V := V) (x := x)
    have q3 := a_ask_le (S := S) (B := B) (W := W) (V := V) (x := x)
    have q4 := hW x
    have q5 := hV x
    show _ + 2 + B.length ≤ M ∧ _ + B.length ≤ M
    omega

/-- a flip moves the entries only -/
theorem flip_small (h : S.Small M) (hs : s ≤ M) : (S.flip s).Small M := by
  have m1 := (h.ent s hs).1
  have m2 : S.p s ≤ M := (h.ent _ m1).1
  have m3 := (h.ent s hs).2.1
  have m4 := (h.ent _ m3).1
  have m5 : S.p (S.l s) ≤ M := (h.ent _ m4).1
  have m6 : S.s1 s ≤ M := by unfold s1; split_ifs <;> assumption
  have m7 : S.s2 s ≤ M := by unfold s2; split_ifs <;> assumption
  refine ⟨?_, fun x hx => ?_, fun x hx => ?_⟩
  · unfold flip
    rw [put_len]
    exact h.len
  · obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := h.ent x hx
    obtain ⟨-, -, q3, q4, -⟩ := h.ent _ m2
    obtain ⟨-, -, r3, r4, -⟩ := h.ent _ m5
    refine rowLe_put hx ⟨?_, p2, ?_, ?_, ?_, p6, p7⟩
    · dsimp only
      split_ifs <;> assumption
    · dsimp only
      split_ifs <;> assumption
    · dsimp only
      split_ifs <;> assumption
    · dsimp only
      split_ifs <;> assumption
  · have q := h.dem x hx
    have q1 : (S.flip s).e x = S.e x := e_put rfl
    have q2 : (S.flip s).a x = S.a x := a_put rfl
    rw [q1, q2]
    exact q

/-- the mirror image moves the entries only -/
theorem mir_small (h : S.Small M) (hn : ∀ x ∈ S.A, S.n x ∈ S.A) : S.mir.Small M := by
  refine ⟨?_, fun x hx => ?_, fun x hx => ?_⟩
  · unfold mir
    rw [List.length_map, List.length_range]
    exact h.len
  · obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := h.ent x hx
    obtain ⟨q1, -, q3, -, -, -, q7⟩ := h.ent _ p1
    show RowLe M (S.mir.row x)
    rw [row_mir]
    refine ⟨?_, p2, ?_, p5, p4, p6, ?_⟩
    · dsimp only
      split_ifs <;> assumption
    · dsimp only
      split_ifs <;> assumption
    · dsimp only
      split_ifs <;> assumption
  · have hxA : x ∈ S.A := hx
    have q := h.dem x hxA
    have q' := h.dem _ (hn x hxA)
    have e1 : S.mir.e x = S.e x := by unfold e; rw [row_mir]; rfl
    have e2 : S.mir.a x = if S.cyc x then S.a (S.n x) else S.a x := by rw [a, row_mir]
    rw [e1, e2]
    refine ⟨q.1, ?_⟩
    show _ + S.A.length ≤ M
    split_ifs
    · exact q'.2
    · exact q.2

/-- every direction in the table is small, also outside -/
theorem Small.u_le (h : S.Small M) (x : ℕ) : (S.u x).1 ≤ M ∧ (S.u x).2 ≤ M := by
  by_cases hx : x ≤ M
  · exact ⟨(h.ent x hx).2.2.2.1, (h.ent x hx).2.2.2.2.1⟩
  · have := h.len
    rw [u_out (by omega)]
    exact ⟨Nat.zero_le _, Nat.zero_le _⟩

/-- the replacement of a fragment by one triangle -/
theorem cap_new_small {I : Input} (h : S.Small M) (ht : S.Tab) (hw : ∃ q, (S.cap I X x y).wall q = true)
    (hX : ∀ c ∈ X, c ∈ S.A) (nd : X.Nodup) (h6 : 6 ≤ X.length) (hx : x ∈ X) (hy : y ∈ X) (ho : S.n x ∈ X) :
    (S.cap I X x y).new.Small M := by
  have hc : (S.cap I X x y).A.length + 3 ≤ S.A.length := by
    have e1 : (S.cap I X x y).A.length = (S.cap I X x y).A.toFinset.card :=
      (List.toFinset_card_of_nodup (ht.nodup.filter _)).symm
    have e2 : (S.cap I X x y).A.toFinset ⊆ (S.A.toFinset \ X.toFinset) ∪ {x, S.n x, y} := by
      intro c hc
      have k : c ∈ S.A.filter fun z => decide (z ∉ X ∨ z = x ∨ z = S.n x ∨ z = y) := List.mem_toFinset.1 hc
      rw [List.mem_filter, decide_eq_true_eq] at k
      rw [Finset.mem_union, Finset.mem_sdiff, List.mem_toFinset, List.mem_toFinset, Finset.mem_insert,
        Finset.mem_insert, Finset.mem_singleton]
      exact k.2.imp (fun k2 => ⟨k.1, k2⟩) id
    have e3 := Finset.card_le_card e2
    have e4 := Finset.card_union_le (S.A.toFinset \ X.toFinset) {x, S.n x, y}
    have e5 : ({x, S.n x, y} : Finset ℕ).card ≤ 3 := Finset.card_le_three
    have e6 : (S.A.toFinset \ X.toFinset).card = S.A.toFinset.card - X.toFinset.card :=
      Finset.card_sdiff_of_subset fun c k => List.mem_toFinset.2 (hX c (List.mem_toFinset.1 k))
    rw [List.toFinset_card_of_nodup ht.nodup, List.toFinset_card_of_nodup nd] at e6
    have e7 : X.length ≤ S.A.length := (List.subperm_of_subset nd hX).length_le
    omega
  have hlen := h.len
  have hle : ∀ c ∈ X, c ≤ M := fun c k => by have := ht.lt c (hX c k); omega
  have dx := h.dem x (hX x hx)
  have hdir : (S.capDir I X x y).1 ≤ M ∧ (S.capDir I X x y).2 ≤ M := by
    unfold capDir
    split_ifs
    · exact h.u_le _
    · exact h.u_le _
    · exact ⟨(h.u_le _).2, (h.u_le _).1⟩
  have key : ∀ c, (S.cap I X x y).e c ≤ max 1 (S.e c) ∧ (S.cap I X x y).a c ≤ S.a c := by
    intro c
    unfold cap
    constructor
    · refine e_put_le ?_
      dsimp only
      split_ifs <;> omega
    · refine a_put_le ?_
      dsimp only
      split_ifs <;> omega
  refine Small.new ?_ ?_ (fun c hc' => ?_) fun c hc' => ?_
  · obtain ⟨q, hq⟩ := hw
    exact ⟨q, (wall_iff (g := 0).1 hq).1 |> mem_A.1, hq⟩
  · unfold cap
    rw [put_len]
    exact hlen
  · obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := h.ent c hc'
    have r1 := hle x hx
    have r2 := hle y hy
    have r3 := hle _ ho
    have r4 := hdir.1
    have r5 := hdir.2
    refine rowLe_put hc' ⟨?_, p2, p3, ?_, ?_, ?_, ?_⟩
    · dsimp only
      split_ifs <;> assumption
    · dsimp only
      split_ifs <;> assumption
    · dsimp only
      split_ifs <;> assumption
    · dsimp only
      split_ifs <;> omega
    · dsimp only
      split_ifs <;> omega
  · have k : c ∈ S.A := List.mem_of_mem_filter hc'
    have q := h.dem c k
    have q' := key c
    omega

theorem Ok.lt {q : Cpx × ℕ} (h : Ok K M q) : ∀ x ∈ q.1.A, x < q.1.T.length := by
  obtain ⟨g, pt, hf⟩ := h.fine
  exact hf.lt

theorem size_row {r : Row} (h : RowLe M r) : size r ≤ 7 * M + 13 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  simp only [size_prod, size_nat]
  omega

/-- **The size of a question** -/
theorem ok_size {q : Cpx × ℕ} (h : Ok K M q) : size q ≤ 10 * (M + 2) ^ 2 := by
  obtain ⟨S, d⟩ := q
  obtain ⟨g, pt, hf⟩ := h.fine
  have hf : S.Fine K g pt := hf
  have hs : S.Small M := h.small
  have hlen := hs.len
  have h1 : S.A.length ≤ M := by
    have k : S.A ⊆ List.range S.T.length := fun x hx => List.mem_range.2 (hf.lt x hx)
    have := (List.subperm_of_subset hf.nodup k).length_le
    rw [List.length_range] at this
    omega
  have h2 := size_nat_list_le (l := S.A) (M := M) (fun x hx => by have := hf.lt x hx; omega) h1
  have h3 := size_list_le' (l := S.T) (K := 7 * M + 13) (fun r hr => by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hr
    have e : S.T[i] = S.row i := (List.getD_eq_getElem _ _ hi).symm
    rw [e]
    exact size_row (hs.ent i (by omega))) hlen
  have h4 := size_bool_le S.o
  have h5 : d < S.T.length := hf.lt d h.root
  have e : size (S, d) = size S.A + (size S.T + size S.o + 1) + 1 + size d + 1 := rfl
  rw [e, size_nat]
  nlinarith

/-- **The size of an answer** -/
theorem spec_size {q : Cpx × ℕ} {G : List ℕ} (h : Ok K M q) (hG : Spec K q G) : size G ≤ 10 * (M + 2) ^ 2 := by
  have hle : ∀ c ∈ G, c ≤ M := by
    intro c hc
    obtain ⟨x, hx, rfl⟩ := hG.names c hc
    have := h.lt x hx
    have := h.small.len
    exact (h.small.ent x (by omega)).2.2.1
  have h1 : G.length ≤ M + 1 := by
    have k : G ⊆ List.range (M + 1) := fun x hx => List.mem_range.2 (Nat.lt_succ_of_le (hle x hx))
    have := (List.subperm_of_subset hG.nodup k).length_le
    rwa [List.length_range] at this
  have h2 := size_nat_list_le hle h1
  nlinarith

end Cpx

end Algorithm
