module

public import Algorithm.CpxNew
public import Algorithm.CpxComp
public import Algorithm.CpxCost
public import Corners.Core.Steps

/-!
# The step with one link and the step with a cut

Not needed to read the final theorem.  The first part shows that the tests `cutOK`, `cheap`, `cut`, `bridge`
are those of the core: if a reduction applies (`Reg.Red0`), the program finds one (`red_of`), and if it finds
none, none applies (`base`).  The second part follows the program through the two steps: `link_ends` (a link
between two parts) and `cut_ends` (some triangles are taken out).  The questions are complexes, they are
smaller, and right answers for them give a right answer.

`sub_ok` and `sub_right` are about any question for a part `B` with more demands.
-/

@[expose] public section

namespace Algorithm

open Corners Corners.Dir

/-- A relation between a list without repetition and another list, one by one, is given by a function. -/
theorem forall₂_fun {α β : Type*} [DecidableEq α] [Inhabited β] {R : α → β → Prop} {l : List α}
    {m : List β} (hl : l.Nodup) (h : List.Forall₂ R l m) : ∃ f : α → β, l.map f = m ∧ ∀ a ∈ l, R a (f a) := by
  induction h with
  | nil => exact ⟨fun _ => default, rfl, fun a ha => by simp at ha⟩
  | @cons a b l m hab _ ih =>
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 hl
    obtain ⟨f, hf, hR⟩ := ih h2
    have h3 : ∀ c ∈ l, Function.update f a b c = f c := fun c hc =>
      Function.update_of_ne (by rintro rfl; exact h1 hc) _ _
    refine ⟨Function.update f a b, ?_, fun c hc => ?_⟩
    · rw [List.map_cons, Function.update_self, List.map_congr_left h3, hf]
    · rcases List.mem_cons.1 hc with rfl | hc
      · rw [Function.update_self]; exact hab
      · rw [h3 c hc]; exact hR c hc

namespace Cpx

variable {S : Cpx} {g : ℕ → ℝ} {pt : ℕ → Pt} {K : List Pt} {z : List ℕ} {x y d e M : ℕ}
  {B W V Y Q G : List ℕ}

/-! ### 1. The tests of a cut -/

theorem sure_iff : S.sure d Q G y = true ↔ (S.reg g).Sure d Q.toFinset G.toFinset y := by
  have h1 : (S.res (S.out Q)).leaf y = true ↔ ((S.reg g).res ((S.reg g).A \ Q.toFinset)).Leaf y := by
    rw [leaf_iff (g := g), reg_res, out_fin (g := g)]
  unfold sure Reg.Sure
  rw [decide_eq_true_eq, h1, hit_iff (g := g), Finset.mem_sdiff, mem_A, List.mem_toFinset, mem_tri,
    and_assoc]

theorem cutOK_iff (h : S.Fine K g pt) :
    S.cutOK (inputOf z K) d Q G = true ↔ (S.reg g).CutOK d Q.toFinset G.toFinset := by
  unfold cutOK
  rw [decide_eq_true_eq]
  simp only [hit_iff (g := g), leaf_iff (g := g), flp_iff h, isMk_iff h, sure_iff (g := g), ← mem_tri (g := g)]
  constructor
  · intro k
    refine ⟨⟨fun x hx => ?_, fun x hx => ?_⟩, fun x hx => ?_, fun x hx h0 => ?_, fun x hx h0 => ?_⟩ <;>
      obtain ⟨k1, k2, k3, k4, k5⟩ := k x (List.mem_toFinset.1 hx)
    · exact mem_A.2 k1
    · exact List.mem_toFinset.2 k2
    · exact k3
    · exact (k4 h0).imp List.mem_toFinset.2 List.mem_toFinset.2
    · exact List.mem_toFinset.2 (k5 h0)
  · intro k x hx
    have hx' := List.mem_toFinset.2 hx
    exact ⟨mem_A.1 (k.ts.1 hx'), List.mem_toFinset.1 (k.ts.2 x hx'), k.hit x hx',
      fun h0 => (k.dm x hx' h0).imp List.mem_toFinset.1 List.mem_toFinset.1,
      fun h0 => List.mem_toFinset.1 (k.am x hx' h0)⟩

theorem mem_cops : x ∈ S.cops Y G ↔ x ∈ Y ∧ ((S.reg g).res Y.toFinset).Wall x ∧ S.v x ∈ G := by
  unfold cops
  rw [List.mem_filter, decide_eq_true_eq, wall_iff (g := g), reg_res]

theorem cops_nodup (hY : Y.Nodup) : (S.cops Y G).Nodup := hY.filter _

/-- the copies in the list are those that get a demand -/
theorem cops_count (hY : Y.Nodup) (x : ℕ) : (S.cops Y G).count x = (S.reg g).dem Y.toFinset G.toFinset x := by
  by_cases h : x ∈ S.cops Y G
  · obtain ⟨-, h1, h2⟩ := (mem_cops (g := g)).1 h
    rw [List.count_eq_one_of_mem (cops_nodup hY) h, Reg.dem_eq_one h1 (List.mem_toFinset.2 h2)]
  · rw [List.count_eq_zero_of_not_mem h]
    by_contra h1
    obtain ⟨h2, h3⟩ := Reg.dem_pos.1 (Nat.pos_of_ne_zero fun h0 => h1 h0.symm)
    exact h ((mem_cops (g := g)).2 ⟨List.mem_toFinset.1 h2.1, h2, List.mem_toFinset.1 h3⟩)

theorem cops_eq (hY : Y.Nodup) : (S.cops Y G).length = (S.reg g).cops Y.toFinset G.toFinset ∧
    ∀ x, (S.cops Y G).count x = (S.reg g).dem Y.toFinset G.toFinset x := by
  refine ⟨?_, cops_count hY⟩
  have h1 : (S.cops Y G).toFinset ⊆ Y.toFinset := fun x hx =>
    List.mem_toFinset.2 ((mem_cops (g := g)).1 (List.mem_toFinset.1 hx)).1
  unfold Reg.cops
  rw [← Finset.sum_congr rfl fun x _ => cops_count (g := g) hY x, ← Finset.sum_subset h1 fun x _ hx =>
    List.count_eq_zero_of_not_mem fun h => hx (List.mem_toFinset.2 h), List.sum_toFinset_count_eq_length]

theorem share_eq (hY : Y.Nodup) : S.share Y G = (S.reg g).share Y.toFinset G.toFinset := by
  unfold share Reg.share
  rw [(cops_eq (g := g) hY).1, val_eq (S := S.res Y) (g := g) hY, reg_res]

theorem cheap_iff (hG : (S.reg g).Glued) (hn : S.A.Nodup) (hQ : (S.reg g).TSet Q.toFinset) (hG' : G.Nodup) :
    S.cheap Q G = true ↔ (S.reg g).Cheap S.k Q.toFinset G.toFinset := by
  have tY : (S.reg g).TSet (S.out Q).toFinset := by rw [out_fin (g := g)]; exact hQ.compl hG
  unfold cheap Reg.Cheap
  rw [decide_eq_true_eq,
    comps_sum (f' := fun Y => S.share Y G) (f := fun C => (S.reg g).share C G.toFinset) hG (out_nodup hn) tY
      fun C hC => share_eq hC,
    comps_sum (f' := fun Y => (S.cops Y G).length) (f := fun C => (S.reg g).cops C G.toFinset) hG
      (out_nodup hn) tY fun C hC => (cops_eq hC).1,
    out_fin (g := g), List.toFinset_card_of_nodup hG']

/-! ### 2. Which cuts are tried -/

/-- the sets of names that are tried have no repetition, and they are names of `S` -/
theorem cuts_nodup (hn : ∀ x ∈ S.A, S.n x ∈ S.A) :
    ∀ q ∈ S.cuts, q.2.Nodup ∧ ∀ c ∈ q.2, ∃ x ∈ S.A, S.v x = c := by
  intro q hq
  unfold cuts at hq
  rcases List.mem_append.1 hq with hq | hq
  · unfold ones at hq
    obtain ⟨c, hc, hq⟩ := List.mem_flatMap.1 hq
    obtain ⟨G, hG, rfl⟩ := List.mem_map.1 hq
    refine ⟨List.nodup_dedup _, fun a ha => ?_⟩
    have h1 : a = S.v c ∨ a = S.w c ∨ a = S.v (S.p c) := by
      have ha' := List.mem_dedup.1 ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hG
      rcases hG with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha' <;> tauto
    rcases h1 with rfl | rfl | rfl
    · exact ⟨c, hc, rfl⟩
    · exact ⟨S.n c, hn c hc, rfl⟩
    · exact ⟨S.p c, hn _ (hn c hc), rfl⟩
  · obtain ⟨Q, -, hq⟩ := List.mem_flatMap.1 hq
    obtain ⟨G, hG, rfl⟩ := List.mem_map.1 hq
    unfold pairs at hG
    rcases List.mem_cons.1 hG with rfl | hG
    · exact ⟨List.nodup_nil, fun a ha => by simp at ha⟩
    · obtain ⟨x, hx, hG⟩ := List.mem_flatMap.1 hG
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hG
      refine ⟨List.nodup_dedup _, fun a ha => ?_⟩
      have ha' := List.mem_dedup.1 ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha'
      rcases ha' with rfl | rfl
      · exact ⟨x, hx, rfl⟩
      · exact ⟨y, hy, rfl⟩

/-- every set of vertices of one triangle is tried -/
theorem ones_of {A : Finset ℕ} {c : ℕ} (hc : c ∈ S.A) (h : ∀ a ∈ A, a = S.v c ∨ a = S.w c ∨ a = S.v (S.p c)) :
    ∃ G : List ℕ, (S.tri c, G) ∈ S.ones ∧ G.toFinset = A := by
  refine ⟨([S.v c, S.w c, S.v (S.p c)].filter fun a => decide (a ∈ A)).dedup, ?_, ?_⟩
  · unfold ones
    refine List.mem_flatMap.2 ⟨c, hc, List.mem_map.2 ⟨_, ?_, rfl⟩⟩
    by_cases h1 : S.v c ∈ A <;> by_cases h2 : S.w c ∈ A <;> by_cases h3 : S.v (S.p c) ∈ A <;>
      simp [List.filter_cons, h1, h2, h3]
  · ext a
    rw [List.mem_toFinset, List.mem_dedup, List.mem_filter, decide_eq_true_eq]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨fun h1 => h1.2, fun h1 => ⟨h a h1, h1⟩⟩

theorem tries_of {Q : Finset ℕ} (h : (S.reg g).Tries Q) : ∃ Q' ∈ S.tries, Q'.toFinset = Q ∧ Q' ≠ [] := by
  obtain ⟨hne, c, hc, h⟩ := h
  have key : ∃ Q' ∈ S.tries, Q'.toFinset = Q := by
    have hc' := mem_A.1 hc
    unfold tries
    rcases h with h | h | ⟨hl, h⟩
    · exact ⟨S.tri c, List.mem_flatMap.2 ⟨c, hc', List.mem_append_left _ (by simp)⟩, tri_fin.trans h.symm⟩
    · exact ⟨S.full (S.v c), List.mem_flatMap.2 ⟨c, hc', List.mem_append_left _ (by simp)⟩,
        full_fin.trans h.symm⟩
    · refine ⟨S.tri c ++ S.tri (S.l c) ++ S.full (S.v (S.p (S.l c))), List.mem_flatMap.2 ⟨c, hc',
        List.mem_append_right _ (by rw [ite_eq_left (link_iff.2 hl)]; exact List.mem_singleton_self _)⟩, ?_⟩
      rw [List.toFinset_append, List.toFinset_append, tri_fin (g := g), tri_fin (g := g), full_fin (g := g), h]
      rfl
  obtain ⟨Q', h1, h2⟩ := key
  refine ⟨Q', h1, h2, ?_⟩
  rintro rfl
  rw [← h2] at hne
  exact Finset.not_nonempty_empty hne

theorem pairs_of {A : Finset ℕ} (h2 : A.card ≤ 2) (h3 : ∀ a ∈ A, ∃ x ∈ (S.reg g).A, (S.reg g).org x = a) :
    ∃ G ∈ S.pairs, G.toFinset = A := by
  have key : ∀ x ∈ (S.reg g).A, ∀ y ∈ (S.reg g).A, [S.v x, S.v y].dedup ∈ S.pairs := fun x hx y hy =>
    List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨x, mem_A.1 hx, List.mem_map.2 ⟨y, mem_A.1 hy, rfl⟩⟩)
  rcases (by omega : A.card = 0 ∨ A.card = 1 ∨ A.card = 2) with h | h | h
  · exact ⟨[], List.mem_cons_self, by rw [Finset.card_eq_zero.1 h]; rfl⟩
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 h
    obtain ⟨x, hx, rfl⟩ := h3 a (Finset.mem_singleton_self a)
    refine ⟨_, key x hx x hx, ?_⟩
    ext b
    simp [reg]
  · obtain ⟨a, b, -, rfl⟩ := Finset.card_eq_two.1 h
    obtain ⟨x, hx, rfl⟩ := h3 a (by simp)
    obtain ⟨y, hy, rfl⟩ := h3 b (by simp)
    refine ⟨_, key x hx y hy, ?_⟩
    ext b
    simp [reg]

/-! ### 3. If a reduction applies, the program finds one -/

/-- a cut that is tried, right and cheap is found -/
theorem cut_isSome (hf : S.Fine K g pt) (h1 : (Q, G) ∈ S.cuts) (hne : Q ≠ []) (hG' : G.Nodup)
    (h2 : (S.reg g).CutOK d Q.toFinset G.toFinset) (h3 : (S.reg g).Cheap S.k Q.toFinset G.toFinset) :
    (S.cut (inputOf z K) d).isSome = true := by
  unfold cut
  refine List.find?_isSome.2 ⟨(Q, G), h1, decide_eq_true ⟨hne, (cutOK_iff hf).2 h2, ?_⟩⟩
  exact (cheap_iff hf.ok.glued hf.nodup h2.ts hG').2 h3

/-- a link that cuts off a part whose weight is not 1 modulo 3 is found -/
theorem bridge_isSome (hO : (S.reg g).OK) (hn : S.A.Nodup) {B : Finset ℕ} (tB : (S.reg g).TSet B)
    (hx : (S.reg g).exits B = {x}) (hv : ((S.reg g).res B).val6 % 18 ≠ 0) : S.bridge.isSome = true := by
  obtain ⟨hxB, hxl, hxo⟩ := Reg.mem_exits.1
    (show x ∈ (S.reg g).exits B from hx ▸ Finset.mem_singleton_self x)
  have hG := hO.glued
  obtain ⟨_, _, hP⟩ := id hO
  have hc := Reg.one_exit_conn hG hP.conn tB hx
  have e : (S.half x).toFinset = B := by
    have h1 := half_eq (B := B.toList) hG (by rwa [Finset.toList_toFinset]) (by rwa [Finset.toList_toFinset])
      (by rwa [Finset.toList_toFinset])
    rwa [Finset.toList_toFinset] at h1
  have hxA := mem_A.1 hxl.1
  unfold bridge
  refine List.find?_isSome.2 ⟨x, hxA, decide_eq_true ⟨link_iff.2 hxl, fun h1 => hxo ?_, ?_⟩⟩
  · rw [← e]
    exact List.mem_toFinset.2 h1
  · rw [val_eq (S := S.res (S.half x)) (g := g) (half_nodup hn hxA), reg_res, e]
    exact hv

/-- **If a reduction applies, the program finds one** -/
theorem red_of (h : Ok K M (S, d)) (hf : S.Fine K g pt) (hR : (S.reg g).Red0 d S.k) :
    S.red (inputOf z K) d = true := by
  have hG := hf.ok.glued
  have hv := h.val6 hf
  have hd : d ∈ (S.reg g).A := mem_A.2 h.root
  have hn : ∀ x ∈ S.A, S.n x ∈ S.A := fun x hx => mem_A.1 (hG.nxA x (mem_A.2 hx))
  unfold red
  rw [Bool.or_eq_true]
  rcases hR with hA | ⟨B, h1, h2, h3, h4⟩ | ⟨Q, A, h1, h2, h3, h4, h5⟩
  · refine Or.inr ?_
    obtain ⟨A, h1, h2, h3⟩ := Reg.one_cut hf.ok hd hA hv.le
    obtain ⟨G, h4, h5⟩ := ones_of (A := A) h.root fun a ha => by
      obtain ⟨x, hx, rfl⟩ := h1 a ha
      rw [← hA] at hx
      rcases Reg.mem_tri.1 hx with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    have h6 : (S.tri d, G) ∈ S.cuts := List.mem_append_left _ h4
    have e : (S.tri d).toFinset = (S.reg g).A := tri_fin.trans hA
    exact cut_isSome hf h6 (List.cons_ne_nil _ _) (cuts_nodup hn _ h6).1 (by rwa [e, h5]) (by rwa [e, h5])
  · refine Or.inl ?_
    obtain ⟨_, _, hP⟩ := id hf.ok
    have h0 := Finset.card_pos.2 (hP.conn.exit h1 h2 h3)
    obtain ⟨x, hx⟩ := Finset.card_eq_one.1 (show ((S.reg g).exits B).card = 1 by omega)
    rcases Reg.link_side hf.ok hv h1 hx with h5 | h5 | ⟨h5, h6⟩
    · exact bridge_isSome hf.ok hf.nodup h1 hx (by omega)
    · exact bridge_isSome hf.ok hf.nodup h1 hx (by omega)
    · exact bridge_isSome hf.ok hf.nodup (h1.compl hG) h5 (by omega)
  · refine Or.inr ?_
    obtain ⟨Q', k1, rfl, k2⟩ := tries_of h1
    obtain ⟨G, k3, rfl⟩ := pairs_of h2 h3
    have h6 : (Q', G) ∈ S.cuts :=
      List.mem_append_right _ (List.mem_flatMap.2 ⟨Q', k1, List.mem_map.2 ⟨G, k3, rfl⟩⟩)
    exact cut_isSome hf h6 k2 (cuts_nodup hn _ h6).1 h4 h5

/-- **If the program finds no reduction, none applies** -/
theorem base (h : Ok K M (S, d)) (hf : S.Fine K g pt) (hr : S.red (inputOf z K) d = false) :
    (S.reg g).Base d S.k where
  ok := hf.ok
  exact := h.exact
  hd := mem_A.2 h.root
  val := h.val6 hf
  not0 := fun h1 => by
    have h2 := red_of (z := z) h hf h1
    rw [hr] at h2
    exact Bool.false_ne_true h2

/-! ### 4. A part as a question -/

theorem root_eq (h : d ∈ B) : root d B = d := ite_eq_left h

/-- the root of the program is a root as the core wants it -/
theorem root_tri (h : d ∈ B.toFinset) : root d B ∈ (S.reg g).tri d := by
  rw [root_eq (List.mem_toFinset.1 h)]
  exact Reg.mem_tri_self

/-- **A question for the part `B`**, with one more demand on every wall in `W` and at every wall in `V` -/
theorem sub_ok (h : Ok K M (S, d)) (hf : S.Fine K g pt) (hn : B.Nodup) (tB : (S.reg g).TSet B.toFinset)
    (hc : ((S.reg g).res B.toFinset).Conn) (hlt : B.length + 3 ≤ S.A.length)
    (hW : ∀ x ∈ W, x ∈ B ∧ ¬ ((S.reg g).res B.toFinset).Link x)
    (hV : ∀ x ∈ V, x ∈ B ∧ ¬ ((S.reg g).res B.toFinset).Link x) (cW : ∀ x, W.count x ≤ 1)
    (cV : ∀ x, V.count x ≤ 1) (he : e ∈ B) : Ok K M (S.sub B W V, e) := by
  have hw : ∃ x ∈ B, (S.res B).wall x = true := by
    obtain ⟨_, _, hP⟩ := hf.ok.part tB hc
    obtain ⟨w, h1, -⟩ := hP.name_has_wall (x := e) (List.mem_toFinset.2 he)
    exact ⟨w, List.mem_toFinset.1 h1.1, (wall_iff (g := g)).2 h1⟩
  exact child (hf.ask hn tB hc hW hV) he (ask_new_small h.small hw
    (fun x hx => mem_A.1 (tB.1 (List.mem_toFinset.2 hx))) hlt cW cV (fun x hx => (hW x hx).1)
    fun x hx => (hV x hx).1)

/-- **Its answer, in the names of `S`** -/
theorem sub_right (hf : S.Fine K g pt) (hn : B.Nodup) (tB : (S.reg g).TSet B.toFinset)
    (hc : ((S.reg g).res B.toFinset).Conn) (hW : ∀ x ∈ W, x ∈ B ∧ ¬ ((S.reg g).res B.toFinset).Link x)
    (hV : ∀ x ∈ V, x ∈ B ∧ ¬ ((S.reg g).res B.toFinset).Link x) (hG : Spec K (S.sub B W V, e) G) :
    (((S.reg g).res B.toFinset).more (fun x => W.count x) fun x => V.count x).Ans (S.rule pt) e
        (G.map fun c => S.v c).toFinset ∧ ∀ c ∈ G.map (fun c => S.v c), ∃ x ∈ B, S.v x = c := by
  have hB : ∀ x ∈ B, x < S.T.length := fun x hx => hf.lt x (mem_A.1 (tB.1 (List.mem_toFinset.2 hx)))
  have e1 := reg_ask (S := S) (g := g) (B := B) (fun x hx => hB x (hW x hx).1) fun x hx => hB x (hV x hx).1
  have e2 : (S.ask B W V).v = S.v := congrArg Reg.org e1
  have h1 := child_right (T := S.ask B W V) (e := e) (hf.ask hn tB hc hW hV) hG
  rw [e1, e2] at h1
  exact h1

/-- the cost of a question for a part -/
theorem sub_cost {I : Input} (h3 : 3 ≤ B.length) : cost I (S.sub B W V, e) ≤ B.length ^ 3 + 3 * B.length :=
  cost_child (S := S.sub B W V) h3

/-- a part and the rest -/
theorem out_length (hn : S.A.Nodup) (hB : B.Nodup) (tB : (S.reg g).TSet B.toFinset) :
    B.length + (S.out B).length = S.A.length := by
  have h1 := Finset.card_sdiff_add_card_eq_card tB.1
  rw [← out_fin, List.toFinset_card_of_nodup (out_nodup hn), List.toFinset_card_of_nodup hB,
    show (S.reg g).A.card = S.A.length from List.toFinset_card_of_nodup hn] at h1
  omega

/-- a part with a dart has at least three darts -/
theorem three_le (hG : (S.reg g).Glued) (hB : B.Nodup) (tB : (S.reg g).TSet B.toFinset) (hx : x ∈ B) :
    3 ≤ B.length := by
  have hx' := List.mem_toFinset.2 hx
  have h1 := Finset.card_le_card (tB.tri_sub hx')
  rwa [hG.tri_card (tB.1 hx'), List.toFinset_card_of_nodup hB] at h1

/-! ### 5. The step with one link -/

/-- what `bridge` promises about the link `x` -/
structure LinkAt (S : Cpx) (g : ℕ → ℝ) (x : ℕ) : Prop where
  link : (S.reg g).Link x
  nd : (S.half x).Nodup
  ts : (S.reg g).TSet (S.half x).toFinset
  ex : (S.reg g).exits (S.half x).toFinset = {x}
  wt : ((S.reg g).res (S.half x).toFinset).val6 % 18 = 6 + 6 * S.linkM x
  le : S.linkM x ≤ 1

theorem bridge_spec (hG : (S.reg g).Glued) (hn : S.A.Nodup) (hb : S.bridge = some x) : S.LinkAt g x := by
  unfold bridge at hb
  have h1 := List.find?_some hb
  have hxA := List.mem_of_find?_eq_some hb
  rw [decide_eq_true_eq] at h1
  obtain ⟨h1, h2, h3⟩ := h1
  have hl : (S.reg g).Link x := link_iff.1 h1
  have hU := hG.unlink hl
  have e : (S.half x).toFinset = ((S.reg g).unlink x).cmp x := by
    have h4 : ((S.unlink x).reg g).Glued := by rw [reg_unlink]; exact hU
    unfold half
    rw [comp_fin h4 (show x ∈ (S.unlink x).A from hxA), reg_unlink]
  have hc : ((S.reg g).unlink x).Closed (S.half x).toFinset := by rw [e]; exact hU.cmp_closed
  have hxB : x ∈ (S.half x).toFinset := by
    rw [e]
    exact Reg.mem_cmp_self (S := (S.reg g).unlink x) hl.1
  have hxo : S.l x ∉ (S.half x).toFinset := fun h => h2 (List.mem_toFinset.1 h)
  have ts : (S.reg g).TSet (S.half x).toFinset := hc.1
  have nd := half_nodup hn hxA
  refine ⟨hl, nd, ts, ?_, ?_, ?_⟩
  · ext y
    rw [Reg.mem_exits, Finset.mem_singleton]
    constructor
    · rintro ⟨k1, k2, k3⟩
      by_contra k4
      have k5 : y ≠ (S.reg g).lk x := by rintro rfl; exact hxo k1
      have k6 := hc.2 y k1 ((hG.link_unlink hl).2 ⟨k2, k4, k5⟩)
      rw [Reg.unlink_lk_ne (by rintro (h | h); exacts [k4 h, k5 h])] at k6
      exact k3 k6
    · rintro rfl
      exact ⟨hxB, hl, hxo⟩
  · have h5 := (hG.res ts).six_dvd
    rw [val_eq (S := S.res (S.half x)) (g := g) nd, reg_res] at h3
    unfold linkM
    rw [val_eq (S := S.res (S.half x)) (g := g) nd, reg_res]
    split_ifs <;> omega
  · unfold linkM
    split_ifs <;> omega

section Link
variable (hf : S.Fine K g pt) (L : S.LinkAt g x)
include hf L

theorem LinkAt.conn : ((S.reg g).res (S.half x).toFinset).Conn := by
  obtain ⟨_, _, hP⟩ := hf.ok
  exact Reg.one_exit_conn hP.toGlued hP.conn L.ts L.ex

theorem LinkAt.ts' : (S.reg g).TSet (S.out (S.half x)).toFinset := by
  rw [out_fin (g := g)]
  exact L.ts.compl hf.ok.glued

theorem LinkAt.conn' : ((S.reg g).res (S.out (S.half x)).toFinset).Conn := by
  obtain ⟨_, _, hP⟩ := hf.ok
  have h1 := L.ts' hf
  rw [out_fin (g := g)] at h1 ⊢
  exact Reg.one_exit_conn hP.toGlued hP.conn h1 (Reg.one_exit_compl hP.toGlued L.ex)

omit hf in
theorem LinkAt.mem : x ∈ S.half x := by
  have h1 : x ∈ (S.reg g).exits (S.half x).toFinset := by rw [L.ex]; exact Finset.mem_singleton_self x
  exact List.mem_toFinset.1 (Reg.mem_exits.1 h1).1

theorem LinkAt.mem' : S.l x ∈ S.out (S.half x) := by
  have h1 : (S.reg g).lk x ∈ (S.reg g).exits ((S.reg g).A \ (S.half x).toFinset) := by
    rw [Reg.one_exit_compl hf.ok.glued L.ex]; exact Finset.mem_singleton_self _
  rw [← out_fin] at h1
  exact List.mem_toFinset.1 (Reg.mem_exits.1 h1).1

/-- the demands on the link stand on a wall -/
theorem LinkAt.wish (y : ℕ) (hy : y ∈ List.replicate (S.linkM x) (S.l x)) :
    y ∈ S.out (S.half x) ∧ ¬ ((S.reg g).res (S.out (S.half x)).toFinset).Link y := by
  obtain rfl := List.eq_of_mem_replicate hy
  refine ⟨L.mem' hf, fun hl => ?_⟩
  have h1 : (S.reg g).lk ((S.reg g).lk x) ∈ (S.out (S.half x)).toFinset := hl.2.1
  rw [hf.ok.glued.lk2 x L.link.1, List.mem_toFinset, mem_out] at h1
  exact h1.2 L.mem

/-- **The wall where the vertex begins that both answers have in common** -/
theorem LinkAt.wall (hG : (((S.reg g).res (S.out (S.half x)).toFinset).more (Reg.wishAt (S.l x) (S.linkM x))
      fun _ => 0).Ans (S.rule pt) e G.toFinset) :
    ((S.reg g).res (S.half x).toFinset).Wall (S.linkW x G) ∧ (0 < S.linkM x → S.v (S.linkW x G) ∈ G) := by
  have hg := hf.ok.glued
  have hO : ((S.res (S.half x)).reg g).OK := hf.ok.part L.ts (L.conn hf)
  have hx := L.mem
  have hx' : S.n x ∈ S.half x := List.mem_toFinset.1 (L.ts.2 x (List.mem_toFinset.2 hx))
  unfold linkW
  refine ⟨home_wall (S := S.res (S.half x)) hO (by split_ifs <;> assumption), fun h0 => ?_⟩
  have e1 := home_v (S := S.res (S.half x)) (x := if S.v x ∈ G then x else S.n x) hO.glued
  have e2 : S.v ((S.res (S.half x)).home (if S.v x ∈ G then x else S.n x)) =
      S.v (if S.v x ∈ G then x else S.n x) := e1
  rw [e2]
  split_ifs with h1
  · exact h1
  · rw [out_fin (g := g)] at hG
    have hm : S.l x ∈ (S.reg g).A \ (S.half x).toFinset := by
      rw [← out_fin]; exact List.mem_toFinset.2 (L.mem' hf)
    have h2 := hG.got.wish (Reg.link_ok hf.ok L.ts L.ex _) hm (by
      show 0 < S.e (S.l x) + Reg.wishAt (S.l x) (S.linkM x) (S.l x)
      rw [Reg.wishAt_self]
      omega)
    have h3 : (S.reg g).org ((S.reg g).lk x) ∈ G.toFinset ∨ (S.reg g).dst ((S.reg g).lk x) ∈ G.toFinset := h2
    rw [hg.org_lk L.link, show (S.reg g).dst ((S.reg g).lk x) = (S.reg g).org x from hg.org_back L.link,
      List.mem_toFinset, List.mem_toFinset] at h3
    exact h3.resolve_right h1

end Link

/-- **Both answers together** are an answer for `S` -/
theorem LinkAt.ans (hf : S.Fine K g pt) (L : S.LinkAt g x) (h : Ok K M (S, d)) {e₁ e₂ : ℕ} {G₁ G₂ : List ℕ}
    (he₁ : e₁ = root d (S.half x)) (he₂ : e₂ = root d (S.out (S.half x)))
    (h2 : Spec K (S.sub (S.out (S.half x)) (List.replicate (S.linkM x) (S.l x)) [], e₂) G₂)
    (h1 : Spec K (S.sub (S.half x) [] (List.replicate (S.linkM x) (S.linkW x (G₂.map fun c => S.v c))), e₁)
      G₁) :
    (S.reg g).Ans (S.rule pt) d
      ((G₂.map fun c => S.v c) ++ G₁.map fun c => S.v c).dedup.toFinset := by
  have a2 := (sub_right hf (out_nodup hf.nodup) (L.ts' hf) (L.conn' hf) (L.wish hf) (fun y hy => by simp at hy)
    h2).1
  rw [count_replicate] at a2
  have hw := L.wall hf a2
  have hV : ∀ y ∈ List.replicate (S.linkM x) (S.linkW x (G₂.map fun c => S.v c)),
      y ∈ S.half x ∧ ¬ ((S.reg g).res (S.half x).toFinset).Link y := by
    intro y hy
    rw [List.eq_of_mem_replicate hy]
    exact ⟨List.mem_toFinset.1 hw.1.1, hw.1.2⟩
  have a1 := (sub_right hf L.nd L.ts (L.conn hf) (fun y hy => by simp at hy) hV h1).1
  rw [count_replicate] at a1
  rw [out_fin (g := g)] at a2
  have m1 : e₁ ∈ (S.half x).toFinset := by
    rw [he₁]; exact List.mem_toFinset.2 (root_mem (List.ne_nil_of_mem L.mem))
  have m2 : e₂ ∈ (S.reg g).A \ (S.half x).toFinset := by
    rw [he₂, ← out_fin]; exact List.mem_toFinset.2 (root_mem (List.ne_nil_of_mem (L.mem' hf)))
  have a3 := Reg.link_right hf.ok h.exact (mem_A.2 h.root) (h.val6 hf) L.ts L.ex L.le L.wt m2
    (fun hd => by rw [he₂]; rw [← out_fin] at hd; exact root_tri hd) a2 hw.1
    (fun h0 => List.mem_toFinset.2 (hw.2 h0)) m1 (fun hd => by rw [he₁]; exact root_tri hd) a1
  rwa [List.toFinset_dedup, List.toFinset_append, Finset.union_comm]

/-- **The step with one link ends well** -/
theorem link_ends (h : Ok K M (S, d)) (hb : S.bridge = some x) :
    Ends (step (inputOf z K)) (Ok K M) (Spec K) (cost (inputOf z K)) (S, d)
      (cost (inputOf z K) (S, d) - 1) [] := by
  have hst : ∀ as, step (inputOf z K) (S, d) as = S.linkStep d x as := fun as => by simp only [step, hb]
  obtain ⟨g, pt, hf⟩ : ∃ g pt, S.Fine K g pt := h.fine
  have L := bridge_spec hf.ok.glued hf.nodup hb
  have b3 := three_le hf.ok.glued L.nd L.ts L.mem
  have c3 := three_le hf.ok.glued (out_nodup hf.nodup) (L.ts' hf) (L.mem' hf)
  have hl := out_length hf.nodup L.nd L.ts
  have hc := cost_link b3 c3
  rw [hl] at hc
  have cr : ∀ q : ℕ, ∀ y, (List.replicate (S.linkM x) q).count y ≤ 1 := fun q y => by
    rw [List.count_replicate]
    have := L.le
    split_ifs <;> omega
  have cn : ∀ y : ℕ, ([] : List ℕ).count y ≤ 1 := fun y => by simp
  have hn : ∀ y ∈ ([] : List ℕ), ∀ {p : Prop}, p := fun y hy => by simp at hy
  -- the first question
  refine .ask _ ((S.half x).length ^ 3 + 3 * (S.half x).length) (by rw [hst]; rfl)
    (sub_ok h hf (out_nodup hf.nodup) (L.ts' hf) (L.conn' hf) (by omega) (L.wish hf) (fun y hy => hn y hy) (cr _)
      cn (root_mem (List.ne_nil_of_mem (L.mem' hf)))) ?_ fun G₂ h2 => ?_
  · have h1 := sub_cost (S := S) (I := inputOf z K) (e := root d (S.out (S.half x)))
      (W := List.replicate (S.linkM x) (S.l x)) (V := []) c3
    have h4 : S.A.length ^ 3 ≤ cost (inputOf z K) (S, d) := Nat.le_add_right _ _
    omega
  have a2 := sub_right hf (out_nodup hf.nodup) (L.ts' hf) (L.conn' hf) (L.wish hf) (fun y hy => hn y hy) h2
  have hw : ((S.reg g).res (S.half x).toFinset).Wall (S.linkW x (G₂.map fun c => S.v c)) := by
    have a3 := a2.1
    rw [count_replicate] at a3
    exact (L.wall hf a3).1
  have hV : ∀ y ∈ List.replicate (S.linkM x) (S.linkW x (G₂.map fun c => S.v c)),
      y ∈ S.half x ∧ ¬ ((S.reg g).res (S.half x).toFinset).Link y := by
    intro y hy
    rw [List.eq_of_mem_replicate hy]
    exact ⟨List.mem_toFinset.1 hw.1, hw.2⟩
  -- the second question
  refine .ask (S.sub (S.half x) [] (List.replicate (S.linkM x) (S.linkW x (G₂.map fun c => S.v c))),
    root d (S.half x)) 0 (by rw [hst]; rfl)
    (sub_ok h hf L.nd L.ts (L.conn hf) (by omega) (fun y hy => hn y hy) hV cn (cr _)
      (root_mem (List.ne_nil_of_mem L.mem))) (sub_cost b3) fun G₁ h1 => ?_
  have a1 := sub_right hf L.nd L.ts (L.conn hf) (fun y hy => hn y hy) hV h1
  -- the end
  refine .done (s := ((G₂.map fun c => S.v c) ++ G₁.map fun c => S.v c).dedup) (by rw [hst]; rfl)
    ⟨List.nodup_dedup _, fun c hc => ?_, fun g' pt' hf' => ?_⟩
  · rcases List.mem_append.1 (List.mem_dedup.1 hc) with hc | hc
    · obtain ⟨y, hy, e⟩ := a2.2 c hc
      exact ⟨y, (mem_out.1 hy).1, e⟩
    · obtain ⟨y, hy, e⟩ := a1.2 c hc
      exact ⟨y, mem_A.1 (L.ts.1 (List.mem_toFinset.2 hy)), e⟩
  · exact (bridge_spec hf'.ok.glued hf'.nodup hb).ans hf' h rfl rfl h2 h1

/-! ### 6. The step with a cut -/

section Cut
variable (hf : S.Fine K g pt) (hQ : (S.reg g).TSet Q.toFinset)
include hf hQ

theorem rest_tset : (S.reg g).TSet (S.out Q).toFinset := by
  rw [out_fin (g := g)]
  exact hQ.compl hf.ok.glued

/-- a component of the rest as a part of `S`; the copies of the vertices of `G` stand on walls -/
theorem comp_part {C : List ℕ} (hC : C ∈ (S.res (S.out Q)).comps) :
    C.Nodup ∧ C ≠ [] ∧ C.toFinset ∈ (S.reg g).comps ((S.reg g).A \ Q.toFinset) ∧ (S.reg g).TSet C.toFinset ∧
      ((S.reg g).res C.toFinset).Conn ∧
      ∀ x ∈ S.cops C G, x ∈ C ∧ ¬ ((S.reg g).res C.toFinset).Link x := by
  have hG := hf.ok.glued
  have tY := rest_tset hf hQ
  obtain ⟨-, h2, h3⟩ := comps_fin hG (out_nodup hf.nodup) tY
  have h4 : C.toFinset ∈ (S.reg g).comps (S.out Q).toFinset := by
    rw [← h2]
    exact List.mem_toFinset.2 (List.mem_map_of_mem hC)
  refine ⟨(h3 C hC).1, (h3 C hC).2, by rwa [out_fin (g := g)] at h4, Reg.comp_tset hG tY h4,
    Reg.comp_conn hG tY h4, fun x hx => ?_⟩
  obtain ⟨k1, k2, -⟩ := (mem_cops (g := g)).1 hx
  exact ⟨k1, k2.2⟩

/-- all components together have at least three darts less than `S` -/
theorem comps_length (hne : Q ≠ []) :
    ((S.res (S.out Q)).comps.map List.length).sum + 3 ≤ S.A.length := by
  have hG := hf.ok.glued
  have tY := rest_tset hf hQ
  rw [comps_sum (f' := List.length) (f := Finset.card) hG (out_nodup hf.nodup) tY fun C hC =>
    (List.toFinset_card_of_nodup hC).symm]
  have h1 := Reg.sum_comps hG tY fun _ => 1
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at h1
  rw [h1, out_fin (g := g)]
  have h2 := Finset.card_sdiff_add_card_eq_card hQ.1
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne
  have h3 := Finset.card_le_card (hQ.tri_sub (List.mem_toFinset.2 hx))
  rw [hG.tri_card (hQ.1 (List.mem_toFinset.2 hx))] at h3
  have h4 : (S.reg g).A.card = S.A.length := List.toFinset_card_of_nodup hf.nodup
  omega

end Cut

/-- **The answers for all components together** are an answer for `S` -/
theorem cut_ans (h : Ok K M (S, d)) (hf : S.Fine K g pt) (hQ : (S.reg g).CutOK d Q.toFinset G.toFinset)
    (hc : (S.reg g).Cheap S.k Q.toFinset G.toFinset) {as : List (List ℕ)}
    (has : List.Forall₂ (Spec K)
      ((S.res (S.out Q)).comps.map fun Y => (S.sub Y [] (S.cops Y G), root d Y)) as) :
    (S.reg g).Ans (S.rule pt) d (G ++ as.flatten.map fun c => S.v c).dedup.toFinset ∧
      ∀ c ∈ as.flatten.map (fun c => S.v c), ∃ x ∈ S.A, S.v x = c := by
  have hG := hf.ok.glued
  have tY := rest_tset hf hQ.ts
  obtain ⟨n1, n2, -⟩ := comps_fin hG (out_nodup hf.nodup) tY
  rw [out_fin (g := g)] at n2
  obtain ⟨f, rfl, hF⟩ := forall₂_fun (List.nodup_dedup _) (List.forall₂_map_left_iff.1 has)
  -- the answers in the names of `S`
  have key : ∀ C ∈ (S.res (S.out Q)).comps, ((S.reg g).quest C.toFinset G.toFinset).Ans (S.rule pt) (root d C)
      ((f C).map fun c => S.v c).toFinset ∧ ∀ c ∈ (f C).map (fun c => S.v c), ∃ x ∈ C, S.v x = c := by
    intro C hC
    obtain ⟨k1, -, -, k2, k3, k4⟩ := comp_part (G := G) hf hQ.ts hC
    have h1 := sub_right hf k1 k2 k3 (fun y hy => by simp at hy) k4 (hF C hC)
    have e : (fun x => (S.cops C G).count x) = (S.reg g).dem C.toFinset G.toFinset := funext (cops_count k1)
    rw [e] at h1
    exact h1
  -- every component as a list
  have hY : ∀ C, ∃ Y, C ∈ (S.reg g).comps ((S.reg g).A \ Q.toFinset) →
      Y ∈ (S.res (S.out Q)).comps ∧ Y.toFinset = C := by
    intro C
    by_cases hC : C ∈ (S.reg g).comps ((S.reg g).A \ Q.toFinset)
    · rw [← n2] at hC
      obtain ⟨Y, h1, h2⟩ := List.mem_map.1 (List.mem_toFinset.1 hC)
      exact ⟨Y, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨[], fun h1 => absurd h1 hC⟩
  choose Y hY using hY
  have hA := Reg.Ans.cut (r := S.rule pt) (e := fun C => root d (Y C))
    (g := fun C => ((f (Y C)).map fun c => S.v c).toFinset) hf.ok h.exact (mem_A.2 h.root) (h.val6 hf) hQ hc
    (fun C hC => by
      obtain ⟨h1, h2⟩ := hY C hC
      have h3 := (comp_part (G := G) hf hQ.ts h1).2.1
      refine ⟨?_, fun hd => ?_⟩
      · rw [← h2]
        exact List.mem_toFinset.2 (by rw [h2]; exact root_mem h3)
      · rw [← h2] at hd
        exact root_tri hd)
    fun C hC => by
      obtain ⟨h1, h2⟩ := hY C hC
      have h3 := (key (Y C) h1).1
      rwa [h2] at h3
  refine ⟨?_, fun c hc => ?_⟩
  · convert hA using 1
    ext c
    rw [List.toFinset_dedup, List.toFinset_append, Finset.mem_union, Finset.mem_union, Finset.mem_biUnion]
    refine or_congr Iff.rfl ?_
    rw [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨s, hs, ha⟩ := List.mem_flatten.1 ha
      obtain ⟨C, hC, rfl⟩ := List.mem_map.1 hs
      have h1 := (comp_part (G := G) hf hQ.ts hC).2.2.1
      obtain ⟨h2, h3⟩ := hY _ h1
      have h4 : Y C.toFinset = C := List.inj_on_of_nodup_map n1 h2 hC h3
      refine ⟨_, h1, ?_⟩
      rw [h4]
      exact List.mem_toFinset.2 (List.mem_map_of_mem ha)
    · rintro ⟨C, hC, hc⟩
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hc)
      exact ⟨a, List.mem_flatten.2 ⟨_, List.mem_map_of_mem (hY C hC).1, ha⟩, rfl⟩
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hc
    obtain ⟨s, hs, ha⟩ := List.mem_flatten.1 ha
    obtain ⟨C, hC, rfl⟩ := List.mem_map.1 hs
    obtain ⟨x, hx, e⟩ := (key C hC).2 _ (List.mem_map_of_mem ha)
    have h1 := (comp_part (G := G) hf hQ.ts hC).2.2.2.1.1 (List.mem_toFinset.2 hx)
    exact ⟨x, mem_A.1 h1, e⟩

/-- **The step with a cut ends well** -/
theorem cut_ends (h : Ok K M (S, d)) (hb : S.bridge = none) (hc : S.cut (inputOf z K) d = some (Q, G)) :
    Ends (step (inputOf z K)) (Ok K M) (Spec K) (cost (inputOf z K)) (S, d)
      (cost (inputOf z K) (S, d) - 1) [] := by
  have hst : ∀ as, step (inputOf z K) (S, d) as = S.cutStep d Q G as := fun as => by simp only [step, hb, hc]
  obtain ⟨g, pt, hf⟩ : ∃ g pt, S.Fine K g pt := h.fine
  have hG := hf.ok.glued
  unfold cut at hc
  have h1 := List.find?_some hc
  rw [decide_eq_true_eq] at h1
  obtain ⟨hne, h1, h2⟩ := h1
  obtain ⟨nG, hN⟩ := cuts_nodup (fun x hx => mem_A.1 (hG.nxA x (mem_A.2 hx))) _ (List.mem_of_find?_eq_some hc)
  have both : ∀ {g pt}, S.Fine K g pt →
      (S.reg g).CutOK d Q.toFinset G.toFinset ∧ (S.reg g).Cheap S.k Q.toFinset G.toFinset := by
    intro g pt hf
    have h3 := (cutOK_iff hf).1 h1
    exact ⟨h3, (cheap_iff hf.ok.glued hf.nodup h3.ts nG).1 h2⟩
  have hQ := (both hf).1.ts
  have hlen := comps_length hf hQ hne
  have part_le : ∀ C ∈ (S.res (S.out Q)).comps, C.length + 3 ≤ S.A.length := fun C hC =>
    (Nat.add_le_add_right (List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hC)) 3).trans
      hlen
  refine .asks ((S.res (S.out Q)).comps.map fun Y => (S.sub Y [] (S.cops Y G), root d Y)) 0
    (fun as' _ => by rw [hst]; rfl) (fun j hj => ?_) ?_ fun as' has => ?_
  · obtain ⟨C, hC, rfl⟩ := List.mem_map.1 hj
    obtain ⟨k1, k0, -, k2, k3, k4⟩ := comp_part (G := G) hf hQ hC
    exact sub_ok h hf k1 k2 k3 (part_le C hC) (fun y hy => by simp at hy) k4 (fun y => by simp)
      (fun y => List.nodup_iff_count_le_one.1 (cops_nodup k1) y) (root_mem k0)
  · have h3 := cost_cut _ hlen
    rw [List.map_map] at h3
    have h4 : (((S.res (S.out Q)).comps.map fun Y => (S.sub Y [] (S.cops Y G), root d Y)).map
        (cost (inputOf z K))).sum ≤ ((S.res (S.out Q)).comps.map
          ((fun y => y ^ 3 + 3 * y) ∘ List.length)).sum := by
      rw [List.map_map]
      refine List.sum_le_sum fun C hC => ?_
      obtain ⟨k1, k0, -, k2, -, -⟩ := comp_part (G := G) hf hQ hC
      obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ k0
      exact sub_cost (three_le hG k1 k2 hy)
    have h5 : S.A.length ^ 3 ≤ cost (inputOf z K) (S, d) := Nat.le_add_right _ _
    omega
  · rw [List.nil_append]
    refine .done (s := (G ++ as'.flatten.map fun c => S.v c).dedup) ?_
      ⟨List.nodup_dedup _, fun c hc => ?_, fun g' pt' hf' => ?_⟩
    · rw [hst]
      unfold cutStep go
      rw [List.getElem?_eq_none has.length_eq.le]
    · rcases List.mem_append.1 (List.mem_dedup.1 hc) with hc | hc
      · exact hN c hc
      · exact (cut_ans h hf (both hf).1 (both hf).2 has).2 c hc
    · exact (cut_ans h hf' (both hf').1 (both hf').2 has).1

end Cpx

end Algorithm
