module

public import Algorithm.CpxNew
public import Algorithm.CpxComp
public import Corners.Core.Steps

/-!
# The replacement on the tables

Not needed to read the final theorem.  A fragment (`Reg.Side`) is a part `X` of a complex with exactly two
links `x`, `y` to the rest.
* `mem_sides`: the list `sides` of the program contains exactly the fragments.
* `rigid_iff`, `mem_swaps`, `swaps_ne`: the list `swaps` contains exactly the fragments that can be replaced by
  one triangle (`Reg.Swap`).
* `cap_fine`: the new complex `cap` is a complex with fitting directions.
* Section 5: the questions of the step `swapStep` are questions (`swap_ok_x`, …), and smaller (`swap_card`).
* Section 6: their answers together are an answer (`swap_end_x`, `swap_end_y`, `swap_end_p`).
-/

@[expose] public section

namespace Algorithm

open Corners Corners.Dir

namespace Cpx

variable {S : Cpx} {g : ℕ → ℝ} {pt : ℕ → Pt} {K : List Pt} {z : List ℕ} {x y d : ℕ} {X : List ℕ} {ν k : ℕ}
  {r : Rule ℕ}

/-! ### 1. The kinds of a fragment -/

/-- the kind of a fragment that belongs to a pair of numbers -/
def gate (j : ℕ × ℕ) : Gate ℕ := if j.1 = 0 then .wall else if j.1 = 1 then .jout j.2 else .jin j.2

theorem gate_jins {j : ℕ × ℕ} (hj : j.1 ≤ 2) : (gate j).jins = if j.1 = 2 then 1 else 0 := by
  unfold gate
  split_ifs <;> first | rfl | omega

theorem behind_iff (h : S.Fine K g pt) (ha : ∀ x ∈ S.A, S.a x = 0) {j : ℕ × ℕ} :
    S.behind (inputOf z K) d X y j = true ↔ (S.reg g).Behind d X.toFinset y (gate j) := by
  unfold behind gate
  split_ifs with h0 h1
  · exact wt_iff
  · rw [decide_eq_true_eq, dflag_iff h]
    change _ ↔ (S.reg g).DFlag d j.2 ∧ j.2 ∉ X.toFinset ∧ y = S.l (S.p (S.l (S.p j.2)))
    rw [List.mem_toFinset]
  · rw [decide_eq_true_eq, dflag_iff (h.mir ha), reg_mir]
    change _ ↔ (S.reg g).mir.DFlag d j.2 ∧ j.2 ∈ X.toFinset ∧ y = S.n (S.l (S.n j.2))
    rw [List.mem_toFinset]

theorem isSide_iff (h : S.Fine K g pt) (ha : ∀ x ∈ S.A, S.a x = 0) (hX : X.Nodup) {j : ℕ × ℕ} (hj : j.1 ≤ 2) :
    S.isSide (inputOf z K) d X x y j = true ↔ (S.reg g).Side d X.toFinset x y (gate j) := by
  have hw : (S.res X).val = ((S.reg g).res X.toFinset).val6 := val_eq (S := S.res X) hX
  have hi : S.inn X (S.v x) = true ↔ (S.reg g).Inn X.toFinset (S.v x) := inn_iff
  have hg := gate_jins hj
  unfold isSide
  rw [decide_eq_true_eq, hw, behind_iff h ha]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    have hx := h3 x (List.mem_cons_self ..)
    have hy := h3 y (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    refine ⟨⟨fun q hq => mem_A.2 (h1 q (List.mem_toFinset.1 hq)).1, fun q hq =>
      List.mem_toFinset.2 (h1 q (List.mem_toFinset.1 hq)).2⟩, fun hd => h2 (List.mem_toFinset.1 hd), ?_, h5, h6,
      fun q hq hp => h7 q (List.mem_toFinset.1 hq) ⟨wall_iff.2 hp.1, hp.2⟩, wt_iff.1 h8, h9, fun k => ?_,
      fun k => ?_⟩
    · ext q
      rw [Reg.mem_exits, Finset.mem_insert, Finset.mem_singleton, List.mem_toFinset]
      constructor
      · rintro ⟨k1, k2, k3⟩
        exact (h4 q k1 (link_iff.2 k2)).resolve_left fun k4 => k3 (List.mem_toFinset.2 k4)
      · rintro (rfl | rfl)
        · exact ⟨hx.1, link_iff.1 hx.2.1, fun k => hx.2.2 (List.mem_toFinset.1 k)⟩
        · exact ⟨hy.1, link_iff.1 hy.2.1, fun k => hy.2.2 (List.mem_toFinset.1 k)⟩
    · rw [ite_eq_left (hi.2 k)] at h10
      rw [h10, hg]
      split_ifs <;> rfl
    · rw [ite_eq_right fun k' => k (hi.1 k')] at h10
      rw [h10, hg]
      split_ifs <;> rfl
  · intro H
    have hx := H.x_mem
    have hy := H.y_mem
    refine ⟨fun q hq => ⟨mem_A.1 (H.ts.1 (List.mem_toFinset.2 hq)), List.mem_toFinset.1
      (H.ts.2 q (List.mem_toFinset.2 hq))⟩, fun hd => H.nd (List.mem_toFinset.2 hd), ?_, fun q hq hl => ?_, H.ne,
      H.at_p, fun q hq hp => H.quiet q (List.mem_toFinset.2 hq) ⟨wall_iff.1 hp.1, hp.2⟩, wt_iff.2 H.gx, H.gy, ?_⟩
    · intro q hq
      rcases List.mem_cons.1 hq with rfl | hq
      · exact ⟨List.mem_toFinset.1 hx.1, link_iff.2 hx.2.1, fun k => hx.2.2 (List.mem_toFinset.2 k)⟩
      · obtain rfl := List.mem_singleton.1 hq
        exact ⟨List.mem_toFinset.1 hy.1, link_iff.2 hy.2.1, fun k => hy.2.2 (List.mem_toFinset.2 k)⟩
    · by_cases k : S.l q ∈ X
      · exact Or.inl k
      · exact Or.inr (H.exit_cases (List.mem_toFinset.2 hq) (link_iff.1 hl)
          fun k' => k (List.mem_toFinset.1 k'))
    · by_cases k : S.inn X (S.v x) = true
      · rw [ite_eq_left k, H.vi (hi.1 k), hg]
        split_ifs <;> rfl
      · rw [ite_eq_right k, H.vo (fun k' => k (hi.2 k')), hg]
        split_ifs <;> rfl

/-! ### 2. The list of all fragments -/

/-- an entry of the list -/
theorem mem_sides_iff {I : Input} {q : List ℕ × ℕ × ℕ × ℕ × ℕ} : q ∈ S.sides I d ↔
    q.2.1 ∈ S.A ∧ q.2.2.1 ∈ S.A ∧ q.2.2.2 ∈ S.kinds ∧ q.1 = S.part q.2.1 q.2.2.1 ∧
      S.isSide I d q.1 q.2.1 q.2.2.1 q.2.2.2 = true := by
  obtain ⟨X, x, y, j⟩ := q
  unfold sides
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, Prod.mk.injEq]
  constructor
  · rintro ⟨x', hx, y', hy, j', ⟨hj, hs⟩, rfl, rfl, rfl, rfl⟩
    exact ⟨hx, hy, hj, rfl, hs⟩
  · rintro ⟨hx, hy, hj, rfl, hs⟩
    exact ⟨x, hx, y, hy, j, ⟨hj, hs⟩, rfl, rfl, rfl, rfl⟩

theorem mem_kinds {j : ℕ × ℕ} : j ∈ S.kinds ↔ j = (0, 0) ∨ (j.2 ∈ S.A ∧ (j.1 = 1 ∨ j.1 = 2)) := by
  obtain ⟨i, c⟩ := j
  unfold kinds
  simp only [List.mem_cons, List.mem_flatMap, List.not_mem_nil, or_false, Prod.mk.injEq]
  constructor
  · rintro (h | ⟨c', hc, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · exact Or.inl h
    · exact Or.inr ⟨hc, Or.inl rfl⟩
    · exact Or.inr ⟨hc, Or.inr rfl⟩
  · rintro (h | ⟨hc, rfl | rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨c, hc, Or.inl ⟨rfl, rfl⟩⟩
    · exact Or.inr ⟨c, hc, Or.inr ⟨rfl, rfl⟩⟩

/-- every entry of the list is a fragment -/
theorem sides_sound (h : S.Fine K g pt) (ha : ∀ x ∈ S.A, S.a x = 0) {q : List ℕ × ℕ × ℕ × ℕ × ℕ}
    (hq : q ∈ S.sides (inputOf z K) d) :
    q.1.Nodup ∧ q.2.2.2.1 ≤ 2 ∧ (S.reg g).Side d q.1.toFinset q.2.1 q.2.2.1 (gate q.2.2.2) := by
  obtain ⟨hx, -, hj, e, hs⟩ := mem_sides_iff.1 hq
  have hn : q.1.Nodup := e ▸ part_nodup h.nodup hx
  have hj' : q.2.2.2.1 ≤ 2 := by
    rcases mem_kinds.1 hj with e | ⟨-, e | e⟩
    · rw [e]; exact Nat.zero_le 2
    · omega
    · omega
  exact ⟨hn, hj', (isSide_iff h ha hn hj').1 hs⟩

/-- every fragment is in the list -/
theorem sides_all (hB : (S.reg g).Base d k) (h : S.Fine K g pt) {X' : Finset ℕ} {κ : Gate ℕ}
    (H : (S.reg g).Side d X' x y κ) :
    ∃ X j, (X, x, y, j) ∈ S.sides (inputOf z K) d ∧ X.toFinset = X' ∧ gate j = κ := by
  have ha : ∀ x ∈ S.A, S.a x = 0 := fun x hx => hB.no_am x (mem_A.2 hx)
  have hxA := mem_A.1 (H.ts.1 H.x_mem.1)
  have hyA := mem_A.1 (H.ts.1 H.y_mem.1)
  have hc : ((S.reg g).res X').Conn := hB.conn_of_exits H.ts ⟨x, H.x_mem.1⟩ (by rw [H.card_exits]; omega)
  have hp : (S.part x y).toFinset = X' := by
    have k := part_eq (S := S) (g := g) (x := x) (y := y) (X := X'.toList) hB.glued
      (by rw [Finset.toList_toFinset]; exact H.ts) (by rw [Finset.toList_toFinset]; exact hc)
      (by rw [Finset.toList_toFinset]; exact H.ex) fun e => H.x_mem.2.2 (by
        change S.l x ∈ X'
        rw [e]; exact H.y_mem.1)
    rwa [Finset.toList_toFinset] at k
  have hj : ∃ j ∈ S.kinds, gate j = κ := by
    cases κ with
    | wall => exact ⟨(0, 0), mem_kinds.2 (Or.inl rfl), rfl⟩
    | jout c => exact ⟨(1, c), mem_kinds.2 (Or.inr ⟨List.mem_toFinset.1 H.gy.1.wt.1.1.1, Or.inl rfl⟩), rfl⟩
    | jin c => exact ⟨(2, c), mem_kinds.2 (Or.inr ⟨List.mem_toFinset.1 H.gy.1.wt.1.1.1, Or.inr rfl⟩), rfl⟩
  obtain ⟨j, hj, rfl⟩ := hj
  have hj' : j.1 ≤ 2 := by
    rcases mem_kinds.1 hj with e | ⟨-, e | e⟩
    · rw [e]; exact Nat.zero_le 2
    · omega
    · omega
  refine ⟨S.part x y, j, mem_sides_iff.2 ⟨hxA, hyA, hj, rfl, ?_⟩, hp, rfl⟩
  exact (isSide_iff h ha (part_nodup h.nodup hxA) hj').2 (by rw [hp]; exact H)

/-- **The list contains exactly the fragments** -/
theorem mem_sides (hB : (S.reg g).Base d k) (h : S.Fine K g pt) {X' : Finset ℕ} :
    (∃ x y κ, (S.reg g).Side d X' x y κ) ↔
      ∃ q ∈ S.sides (inputOf z K) d, q.1.Nodup ∧ q.1.toFinset = X' := by
  have ha : ∀ x ∈ S.A, S.a x = 0 := fun x hx => hB.no_am x (mem_A.2 hx)
  constructor
  · rintro ⟨x, y, κ, H⟩
    obtain ⟨X, j, h1, h2, -⟩ := sides_all (z := z) hB h H
    exact ⟨_, h1, (sides_sound h ha h1).1, h2⟩
  · rintro ⟨q, hq, -, rfl⟩
    exact ⟨_, _, _, (sides_sound h ha hq).2.2⟩

/-! ### 3. Rigid -/

/-- the part `X` is a complex with fitting angles -/
theorem Fine.res (h : S.Fine K g pt) (hn : X.Nodup) (hX : (S.reg g).TSet X.toFinset)
    (hc : ((S.reg g).res X.toFinset).Conn) : (S.res X).Fine K g pt where
  nodup := hn
  lt x hx := h.lt x (mem_A.1 (hX.1 (List.mem_toFinset.2 hx)))
  low x hx := h.low x (mem_A.1 (hX.1 (List.mem_toFinset.2 hx)))
  ok := h.ok.part hX hc
  dirs := h.dirs.res hX

theorem mem_convs (h : S.Fine K g pt) (hn : X.Nodup) (hX : (S.reg g).TSet X.toFinset)
    (hc : ((S.reg g).res X.toFinset).Conn) (hE : ((S.reg g).res X.toFinset).Exact) {c : ℕ} :
    c ∈ S.convs (inputOf z K) X ↔ c ∈ (S.reg g).nms X.toFinset ∧ ((S.reg g).res X.toFinset).tot c < 1 := by
  unfold convs
  rw [List.mem_filter, List.mem_dedup, List.mem_map, Reg.mem_nms]
  have k : (∃ a ∈ X, S.v a = c) ↔ ∃ z ∈ X.toFinset, (S.reg g).org z = c :=
    exists_congr fun a => and_congr_left' List.mem_toFinset.symm
  rw [k]
  refine and_congr_right fun hq => ?_
  exact conv_iff (S := S.res X) (h.res hn hX hc) hE (k.2 hq)

theorem convs_nodup {I : Input} : (S.convs I X).Nodup := (List.nodup_dedup _).filter _

theorem rigid_iff (h : S.Fine K g pt) (hE : (S.reg g).Exact) (hn : X.Nodup)
    (hc : ((S.reg g).res X.toFinset).Conn) (hEX : ((S.reg g).res X.toFinset).Exact) {κ : Gate ℕ}
    (H : (S.reg g).Side d X.toFinset x y κ) (n3 : (S.reg g).dst x ≠ (S.reg g).org y) :
    S.rigid (inputOf z K) X x y = true ↔ ∃ c₁ c₂, (S.reg g).Rigid X.toFinset ((S.reg g).org x) c₁ c₂ := by
  obtain ⟨ln, i₀, hP⟩ := h.ok
  have hG := hP.toGlued
  have hx := H.x_mem
  have hy := H.y_mem
  have hxA := mem_A.1 hx.2.1.1
  have hnA : S.n x ∈ S.A := mem_A.1 (hG.nxA x hx.2.1.1)
  have hpA : S.p y ∈ S.A := mem_A.1 (hG.pvA hy.2.1.1)
  have mC : ∀ {c : ℕ}, c ∈ S.convs (inputOf z K) X ↔
      c ∈ (S.reg g).nms X.toFinset ∧ ((S.reg g).res X.toFinset).tot c < 1 := mem_convs h hn H.ts hc hEX
  have nC := S.convs_nodup (I := inputOf z K) (X := X)
  -- the two walls
  have hb := lst_spec (S := S) (g := g) (c := S.w x) (by
    obtain ⟨-, b, -, -, hb, eb⟩ := hP.exists_ends hE (mem_A.2 hnA)
    exact ⟨b, hb, eb⟩)
  have ha := fst_spec (S := S) (g := g) (c := S.v y) (by
    obtain ⟨a, -, ha, ea, -⟩ := hP.exists_ends hE hy.2.1.1
    exact ⟨a, ha, ea⟩)
  have gt := fun c₁ c₂ => h.dirs.gate_iff (c₁ := c₁) (c₂ := c₂) hP hE H.ts H.ex H.at_p n3 ha.1 ha.2 hb.1 hb.2
  have k1 : S.angle (inputOf z K) (S.n x) (S.lst (S.w x)) = true ↔ _ := angle_iff h hnA (mem_A.1 hb.1.1)
  have k2 : S.angle (inputOf z K) (S.fst (S.v y)) (S.p y) = true ↔ _ := angle_iff h (mem_A.1 ha.1.1) hpA
  have n1 : S.v x ≠ S.w x := h.dirs.ends_ne hG hx.2.1
  have n2 : S.v x ≠ S.v y := fun e => h.dirs.ends_ne hG hy.2.1 (e.symm.trans H.at_p.symm)
  unfold rigid
  rw [decide_eq_true_eq, k1, k2]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have e1 : ((S.convs (inputOf z K) X).erase (S.v x)).length = 2 := by
      rw [List.length_erase_of_mem h2, h1]
    obtain ⟨c₁, c₂, e⟩ := List.length_eq_two.1 e1
    have m : ∀ c, c ∈ S.convs (inputOf z K) X ∧ c ≠ S.v x ↔ c = c₁ ∨ c = c₂ := by
      intro c
      have k := nC.mem_erase_iff (a := c) (b := S.v x)
      rw [e, List.mem_cons, List.mem_singleton] at k
      rw [k, and_comm]
    have m1 := (m c₁).2 (Or.inl rfl)
    have m2 := (m c₂).2 (Or.inr rfl)
    have n12 : c₁ ≠ c₂ := by
      have k := nC.erase (S.v x)
      rw [e] at k
      simpa using k
    refine ⟨c₁, c₂, (mC.1 h2).1, (mC.1 m1.1).1, (mC.1 m2.1).1, n12, m1.2, m2.2, fun c hc => ?_,
      (gt c₁ c₂).2 ⟨?_, ?_⟩⟩
    · constructor
      · intro k
        by_cases e' : c = S.v x
        · exact Or.inl e'
        · exact Or.inr ((m c).1 ⟨mC.2 ⟨hc, k⟩, e'⟩)
      · rintro (e' | k)
        · rw [e']; exact (mC.1 h2).2
        · exact (mC.1 ((m c).2 k).1).2
    · rcases h3 with h3 | h3
      · rcases (m (S.w x)).1 ⟨h3, n1.symm⟩ with k | k
        · exact Or.inl k
        · exact Or.inr (Or.inl k)
      · exact Or.inr (Or.inr h3)
    · rcases h4 with h4 | h4
      · rcases (m (S.v y)).1 ⟨h4, n2.symm⟩ with k | k
        · exact Or.inl k
        · exact Or.inr (Or.inl k)
      · exact Or.inr (Or.inr h4)
  · rintro ⟨c₁, c₂, R⟩
    have m : ∀ c, c ∈ S.convs (inputOf z K) X ↔ c = S.v x ∨ c = c₁ ∨ c = c₂ := by
      intro c
      rw [mC]
      constructor
      · exact fun k => (R.conv c k.1).1 k.2
      · intro k
        have hm : c ∈ (S.reg g).nms X.toFinset := by
          rcases k with k | k | k
          · rw [k]; exact R.pm
          · rw [k]; exact R.m1
          · rw [k]; exact R.m2
        exact ⟨hm, (R.conv c hm).2 k⟩
    have nd3 : [S.v x, c₁, c₂].Nodup := by
      have a1 : S.v x ≠ c₁ := R.n1.symm
      have a2 : S.v x ≠ c₂ := R.n2.symm
      simp [a1, a2, R.ne]
    have hperm : List.Perm (S.convs (inputOf z K) X) [S.v x, c₁, c₂] := by
      rw [List.perm_ext_iff_of_nodup nC nd3]
      intro c
      rw [m]
      simp
    obtain ⟨g1, g2⟩ := (gt c₁ c₂).1 R.gate
    refine ⟨hperm.length_eq, (m _).2 (Or.inl rfl), ?_, ?_⟩
    · rcases g1 with k | k | k
      · exact Or.inl ((m _).2 (Or.inr (Or.inl k)))
      · exact Or.inl ((m _).2 (Or.inr (Or.inr k)))
      · exact Or.inr k
    · rcases g2 with k | k | k
      · exact Or.inl ((m _).2 (Or.inr (Or.inl k)))
      · exact Or.inl ((m _).2 (Or.inr (Or.inr k)))
      · exact Or.inr k

/-- an entry of `swaps` -/
theorem mem_swaps_iff {I : Input} {t : List ℕ × ℕ × ℕ × ℕ × ℕ} : t ∈ S.swaps I d ↔
    t ∈ S.sides I d ∧ t.1.length ≠ 3 ∧ t.2.2.2.1 ≠ 2 ∧ S.inn t.1 (S.v t.2.1) = true ∧
      S.rigid I t.1 t.2.1 t.2.2.1 = true := by
  unfold swaps
  rw [List.mem_filter, decide_eq_true_eq]

/-- **Every entry of `swaps` is a replacement** -/
theorem mem_swaps (M : Reg.Min ν r (S.reg g) d k) (h : S.Fine K g pt) {t : List ℕ × ℕ × ℕ × ℕ × ℕ}
    (ht : t ∈ S.swaps (inputOf z K) d) :
    (S.reg g).Swap d t.1.toFinset t.2.1 t.2.2.1 ∧ t.1.Nodup := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := mem_swaps_iff.1 ht
  obtain ⟨hn, hj, H⟩ := sides_sound h (fun x hx => M.no_am x (mem_A.2 hx)) h1
  have hi : (S.reg g).Inn t.1.toFinset (S.v t.2.1) := inn_iff.1 h4
  have M0 := M.mono (Nat.zero_le ν)
  obtain ⟨c₁, c₂, R⟩ := (rigid_iff h M.exact hn (H.connX M0) (H.exact M0 hi) H (H.ends M0)).1 h5
  refine ⟨⟨_, c₁, c₂, H, ?_, ?_, hi, R⟩, hn⟩
  · rw [gate_jins hj, ite_eq_right h3]
  · rwa [List.toFinset_card_of_nodup hn]

/-- if there is a replacement, `swaps` is not empty -/
theorem swaps_ne (M : Reg.Min ν r (S.reg g) d k) (h : S.Fine K g pt) {X' : Finset ℕ}
    (hs : (S.reg g).Swap d X' x y) : S.swaps (inputOf z K) d ≠ [] := by
  obtain ⟨κ, c₁, c₂, H, hκ, hb, hi, R⟩ := hs
  obtain ⟨X, j, h1, rfl, rfl⟩ := sides_all (z := z) M.toBase h H
  obtain ⟨hn, hj, -⟩ := sides_sound h (fun x hx => M.no_am x (mem_A.2 hx)) h1
  have M0 := M.mono (Nat.zero_le ν)
  refine List.ne_nil_of_mem (mem_swaps_iff.2 ⟨h1, ?_, ?_, inn_iff.2 hi, ?_⟩)
  · rwa [List.toFinset_card_of_nodup hn] at hb
  · intro e
    rw [gate_jins hj, ite_eq_left e] at hκ
    exact one_ne_zero hκ
  · exact (rigid_iff h M.exact hn (H.connX M0) (H.exact M0 hi) H (H.ends M0)).2 ⟨c₁, c₂, R⟩

/-! ### 4. The new complex -/

/-- the direction of the new wall is that of `Corners.Dir` -/
theorem capDir_iff (h : S.Fine K g pt) {q q' : ℕ} (hq : (S.res X).fst (S.w x) = q)
    (hq' : (S.res X).lst (S.v y) = q') (hx : x ∈ S.A) (hy : y ∈ S.A) (mq : q ∈ S.A) (mq' : q' ∈ S.A) :
    Reg.CapDir (S.tb K) S.u x y q q' (S.capDir (inputOf z K) X x y) := by
  subst hq hq'
  have k1 := angle_iff (z := z) h mq hx
  have k2 := angle_iff (z := z) h hy mq'
  unfold capDir Reg.CapDir
  rw [← k1, ← k2]
  split_ifs with h1 h2
  · exact Or.inl ⟨h1, rfl⟩
  · exact Or.inr (Or.inl ⟨h1, h2, rfl⟩)
  · exact Or.inr (Or.inr ⟨h1, h2, rfl⟩)

/-- **The new complex is a complex with fitting directions** -/
theorem cap_fine (M : Reg.Min 0 r (S.reg g) d k) (h : S.Fine K g pt) (hs : (S.reg g).Swap d X.toFinset x y)
    (hX : X.Nodup) :
    ∃ κ c₁ c₂ α β γ, Reg.CapOf r (S.reg g) d k X.toFinset x y κ c₁ c₂ (S.n x) α β γ ∧
      (S.cap (inputOf z K) X x y).reg ((S.reg g).capReg X.toFinset x (S.n x) y α β γ).ang =
        (S.reg g).capReg X.toFinset x (S.n x) y α β γ ∧
      (S.cap (inputOf z K) X x y).Fine K ((S.reg g).capReg X.toFinset x (S.n x) y α β γ).ang pt := by
  obtain ⟨κ, c₁, c₂, H, hj, hi, hr, -, hQ⟩ := hs.cap M
  have hG := M.glued
  have P := hG.capG H.ts H.ex H.ne H.at_p (H.three_names M).2.2
  obtain ⟨ln, i₀, hP⟩ := M.ok.part H.ts (H.connX M)
  have hE := H.exact M hi
  have hxA := mem_A.1 (H.ts.1 H.x_mem.1)
  have hyA := mem_A.1 (H.ts.1 H.y_mem.1)
  have hnA := mem_A.1 (H.ts.1 (H.ts.2 x H.x_mem.1))
  -- the two walls of `X`
  have ha := fst_spec (S := S.res X) (g := g) (c := S.w x) (by
    obtain ⟨q, -, h1, h2, -⟩ := hP.exists_ends hE (H.ts.2 x H.x_mem.1)
    exact ⟨q, h1, h2⟩)
  have hb := lst_spec (S := S.res X) (g := g) (c := S.v y) (by
    obtain ⟨-, q, -, -, h1, h2⟩ := hP.exists_ends hE H.y_mem.1
    exact ⟨q, h1, h2⟩)
  have hf := capDir_iff (z := z) h (X := X) (x := x) (y := y) rfl rfl hxA hyA (mem_A.1 (H.ts.1 ha.1.1))
    (mem_A.1 (H.ts.1 hb.1.1))
  obtain ⟨hA, hD⟩ := h.dirs.cap P hP hE hr ha.1 ha.2 hb.1 hb.2 hf
  have Q := hQ _ _ _ hA
  obtain ⟨e1, e2⟩ := reg_cap (I := inputOf z K) (g := g) (X := X) h.toTab hxA hnA hyA (α := _) (β := _) (γ := _)
  refine ⟨κ, c₁, c₂, _, _, _, Q, e1, ⟨⟨h.nodup.filter _, fun q hq => ?_⟩, fun q hq => ?_, ?_, ?_⟩⟩
  · have k := h.lt q (List.mem_of_mem_filter hq)
    simpa [cap, put] using k
  · have hqA : q ∈ S.A := List.mem_of_mem_filter hq
    rw [e2]
    beta_reduce
    split_ifs with k
    · unfold capDir
      split_ifs with k1 k2
      · exact h.low _ (mem_A.1 (H.ts.1 ha.1.1))
      · exact h.low _ (mem_A.1 (H.ts.1 hb.1.1))
      · exact ⟨(h.low x hxA).2, (h.low y hyA).1⟩
    · exact h.low q hqA
  · rw [e1]; exact Q.ok
  · rw [e1, e2]; exact hD

/-! ### 5. The questions of the step -/

theorem rest_fin : (S.out (X ++ S.capE x y)).toFinset = (S.reg g).A \ (X.toFinset ∪ (S.reg g).capE x y) := by
  rw [out_fin (g := g), List.toFinset_append, capE_fin (g := g)]

/-- the numbers of darts: `X`, what is left without `X` and its neighbors, the new complex -/
theorem swap_card (M : Reg.Min 0 r (S.reg g) d k) (h : S.Fine K g pt)
    (hs : (S.reg g).Swap d X.toFinset x y) (hX : X.Nodup) :
    6 ≤ X.length ∧ X.length + 3 ≤ S.A.length ∧
      (S.out (X ++ S.capE x y)).length + X.length + 3 ≤ S.A.length ∧
      (S.cap (inputOf z K) X x y).A.length + X.length = S.A.length + 3 := by
  obtain ⟨κ, c₁, c₂, α, β, γ, Q, e, F⟩ := cap_fine (z := z) M h hs hX
  have H := Q.H
  have hG := M.glued
  have cA : S.A.length = (S.reg g).A.card := (List.toFinset_card_of_nodup h.nodup).symm
  have cX : X.length = X.toFinset.card := (List.toFinset_card_of_nodup hX).symm
  have cC : (S.cap (inputOf z K) X x y).A.length =
      ((S.reg g).capReg X.toFinset x (S.n x) y α β γ).A.card := by
    rw [← e]
    exact (List.toFinset_card_of_nodup F.nodup).symm
  have cR : (S.out (X ++ S.capE x y)).length = ((S.reg g).A \ (X.toFinset ∪ (S.reg g).capE x y)).card := by
    rw [← rest_fin]
    exact (List.toFinset_card_of_nodup (out_nodup h.nodup)).symm
  have P := H.pcut M Q.hj
  have b := Q.big
  have d3 := H.ts.three_dvd hG
  have p3 : 0 < X.toFinset.card := Finset.card_pos.2 ⟨x, H.x_mem.1⟩
  have dE := P.cut.ts.three_dvd hG
  have pE : 0 < ((S.reg g).capE x y).card := by
    refine Finset.card_pos.2 ⟨S.l x, ?_⟩
    unfold Reg.capE
    exact Finset.mem_union_left _ (Finset.mem_union_left _ Reg.mem_tri_self)
  have k1 := Finset.card_union_of_disjoint P.dis
  have k2 := Finset.card_sdiff_add_card_eq_card (H.ts.union P.cut.ts).1
  have k3 := Q.capG.card (α := α) (β := β) (γ := γ)
  omega

section Ask
variable {M : ℕ} (h : Ok K M (S, d))
  (hm : ∀ g pt, S.Fine K g pt → Reg.Min 0 (S.rule pt) (S.reg g) d S.k) {t : List ℕ × ℕ × ℕ × ℕ × ℕ}
  (ht : t ∈ S.swaps (inputOf z K) d)

/-- an exit of `X` is a wall of `X` -/
theorem exit_wall {q : ℕ} (hq : q ∈ (S.reg g).exits X.toFinset) :
    q ∈ X ∧ ¬ ((S.reg g).res X.toFinset).Link q := by
  obtain ⟨h1, -, h3⟩ := Reg.mem_exits.1 hq
  exact ⟨List.mem_toFinset.1 h1, fun h4 => h3 h4.2.1⟩

/-- `X` with one more demand on one of the two links -/
theorem ask_fine (m : Reg.Min 0 r (S.reg g) d k) (hf : S.Fine K g pt) {κ : Gate ℕ}
    (H : (S.reg g).Side d X.toFinset x y κ) (hX : X.Nodup) {q : ℕ} (hq : q ∈ (S.reg g).exits X.toFinset) :
    (S.ask X [q] []).Fine K g pt ∧
      (S.ask X [q] []).reg g = ((S.reg g).res X.toFinset).more (Reg.wishAt q 1) fun _ => 0 := by
  have hw := exit_wall hq
  refine ⟨hf.ask hX H.ts (H.connX m) (fun q' h' => ?_) fun q' h' => absurd h' List.not_mem_nil, ?_⟩
  · rw [List.mem_singleton.1 h']; exact hw
  · rw [reg_ask (fun q' h' => ?_) fun q' h' => absurd h' List.not_mem_nil, count_one]
    · rfl
    · rw [List.mem_singleton.1 h']
      exact hf.lt q (mem_A.1 (H.ts.1 (List.mem_toFinset.2 hw.1)))

/-- what is left without `X` and its neighbors -/
theorem rest_fine (m : Reg.Min 0 r (S.reg g) d k) (hf : S.Fine K g pt) (hs : (S.reg g).Swap d X.toFinset x y)
    (hne : S.out (X ++ S.capE x y) ≠ []) :
    (S.ask (S.out (X ++ S.capE x y)) [] []).Fine K g pt ∧
      (S.ask (S.out (X ++ S.capE x y)) [] []).reg g =
        (S.reg g).res ((S.reg g).A \ (X.toFinset ∪ (S.reg g).capE x y)) := by
  have hO := (hs.rest_ok m).resolve_left fun e => hne (by
    rw [← rest_fin, List.toFinset_eq_empty_iff] at e
    exact e)
  have tR : (S.reg g).TSet (S.out (X ++ S.capE x y)).toFinset := by
    obtain ⟨κ, c₁, c₂, H, hj, -⟩ := hs
    rw [rest_fin]
    exact (H.ts.union (H.pcut m hj).cut.ts).compl m.glued
  refine ⟨hf.ask (out_nodup hf.nodup) tR ?_ (fun q' h' => absurd h' List.not_mem_nil)
    fun q' h' => absurd h' List.not_mem_nil, ?_⟩
  · obtain ⟨ln, i₀, hP⟩ := hO.1
    rw [rest_fin (g := g)]
    exact hP.conn
  · rw [reg_ask (fun q' h' => absurd h' List.not_mem_nil) fun q' h' => absurd h' List.not_mem_nil, rest_fin]
    rfl

theorem ask_v (hW : ∀ q ∈ X, q < S.T.length) {B : List ℕ} : (S.ask B X []).v = S.v :=
  congrArg Reg.org (reg_ask (S := S) (g := fun _ => 0) (B := B) (V := []) hW
    fun q' h' => absurd h' List.not_mem_nil)

theorem cap_v {I : Input} (h : S.Tab) (hx : x ∈ S.A) (hn : S.n x ∈ S.A) (hy : y ∈ S.A) :
    (S.cap I X x y).v = S.v := by
  have e := congrArg Reg.org (reg_cap (S := S) (I := I) (g := fun _ => 0) (X := X) h hx hn hy (α := 0) (β := 0)
    (γ := 0)).1
  change (S.cap I X x y).v = fun q => if q = S.n x then S.v (S.n x) else S.v q at e
  rw [e]
  funext q
  split_ifs with k
  · rw [k]
  · rfl

include h hm ht

/-- everything that is known about an entry of `swaps` -/
theorem swap_all : ∃ g pt, S.Fine K g pt ∧ Reg.Min 0 (S.rule pt) (S.reg g) d S.k ∧
    (S.reg g).Swap d t.1.toFinset t.2.1 t.2.2.1 ∧ t.1.Nodup ∧ t.2.1 ∈ t.1 ∧ t.2.2.1 ∈ t.1 := by
  obtain ⟨g, pt, hf⟩ := h.fine
  have m := hm g pt hf
  obtain ⟨hs, hn⟩ := mem_swaps m hf ht
  have hs' := hs
  obtain ⟨κ, c₁, c₂, H, -⟩ := hs'
  exact ⟨g, pt, hf, m, hs, hn, List.mem_toFinset.1 H.x_mem.1, List.mem_toFinset.1 H.y_mem.1⟩

theorem swap_ok_q {q e : ℕ} (hq : q = t.2.1 ∨ q = t.2.2.1) (he : e ∈ t.1) : Ok K M (S.sub t.1 [q] [], e) := by
  obtain ⟨g, pt, hf, m, hs, hn, hx, hy⟩ := swap_all h hm ht
  have hc := swap_card (z := z) m hf hs hn
  obtain ⟨κ, c₁, c₂, H, -⟩ := hs
  have hq' : q ∈ (S.reg g).exits t.1.toFinset := by
    rw [H.ex, Finset.mem_insert, Finset.mem_singleton]; exact hq
  have hw := exit_wall hq'
  refine child (ask_fine m hf H hn hq').1 he (ask_new_small h.small ⟨q, hw.1, ?_⟩
    (fun q' h' => mem_A.1 (H.ts.1 (List.mem_toFinset.2 h'))) hc.2.1 (fun q' => ?_) (fun q' => Nat.zero_le 1)
    (fun q' h' => ?_) fun q' h' => absurd h' List.not_mem_nil)
  · exact wall_iff.2 ⟨List.mem_toFinset.2 hw.1, hw.2⟩
  · rw [List.count_singleton]; split_ifs <;> omega
  · rw [List.mem_singleton.1 h']; exact hw.1

/-- the question for `X` with a demand on `x` -/
theorem swap_ok_x : Ok K M (S.sub t.1 [t.2.1] [], t.2.2.1) := by
  obtain ⟨g, pt, hf, m, hs, hn, hx, hy⟩ := swap_all h hm ht
  exact swap_ok_q h hm ht (Or.inl rfl) hy

/-- the question for `X` with a demand on `y` -/
theorem swap_ok_y : Ok K M (S.sub t.1 [t.2.2.1] [], t.2.1) := by
  obtain ⟨g, pt, hf, m, hs, hn, hx, hy⟩ := swap_all h hm ht
  exact swap_ok_q h hm ht (Or.inr rfl) hx

/-- the question for the new complex -/
theorem swap_ok_cap : Ok K M ((S.cap (inputOf z K) t.1 t.2.1 t.2.2.1).new, d) := by
  obtain ⟨g, pt, hf, m, hs, hn, hx, hy⟩ := swap_all h hm ht
  have hc := swap_card (z := z) m hf hs hn
  obtain ⟨κ, c₁, c₂, α, β, γ, Q, e, F⟩ := cap_fine (z := z) m hf hs hn
  refine child F ?_ (cap_new_small h.small hf.toTab ⟨S.n t.2.1, ?_⟩
    (fun q' h' => mem_A.1 (Q.H.ts.1 (List.mem_toFinset.2 h'))) hn hc.1 hx hy (List.mem_toFinset.1 Q.oX))
  · have k := Q.d_mem
    rw [← e] at k
    exact mem_A.1 k
  · have k := Q.capG.wall_o (α := α) (β := β) (γ := γ)
    rw [← e] at k
    exact wall_iff.2 k

/-- the question for the rest -/
theorem swap_ok_rest : ∀ q ∈ S.rests d t.1 t.2.1 t.2.2.1, Ok K M q := by
  intro q hq
  obtain ⟨g, pt, hf, m, hs, hn, hx, hy⟩ := swap_all h hm ht
  have hc := swap_card (z := z) m hf hs hn
  unfold rests at hq
  split_ifs at hq with h0
  · exact absurd hq List.not_mem_nil
  · rw [List.mem_singleton.1 hq]
    have F := rest_fine m hf hs h0
    refine child F.1 ?_ (ask_new_small h.small ?_ (fun q' h' => (mem_out.1 h').1) (by omega)
      (fun q' => Nat.zero_le 1) (fun q' => Nat.zero_le 1) (fun q' h' => absurd h' List.not_mem_nil)
      fun q' h' => absurd h' List.not_mem_nil)
    · change root d (S.out (t.1 ++ S.capE t.2.1 t.2.2.1)) ∈ S.out (t.1 ++ S.capE t.2.1 t.2.2.1)
      exact root_mem h0
    · obtain ⟨q', hq'⟩ := List.exists_mem_of_ne_nil _ h0
      obtain ⟨ln, i₀, hP⟩ := F.1.ok
      obtain ⟨w, hw, -⟩ := hP.name_has_wall (List.mem_toFinset.2 hq')
      rw [F.2, ← rest_fin] at hw
      exact ⟨w, List.mem_toFinset.1 hw.1, (wall_iff (S := S.res _) (g := g)).2 hw⟩

end Ask

/-! ### 6. The answers of the step -/

theorem ask_answer (m : Reg.Min 0 r (S.reg g) d k) (hf : S.Fine K g pt) {κ : Gate ℕ}
    (H : (S.reg g).Side d X.toFinset x y κ) (hX : X.Nodup) {q e : ℕ} (hq : q ∈ (S.reg g).exits X.toFinset)
    {G : List ℕ} (hG : Spec K (S.sub X [q] [], e) G) :
    (((S.reg g).res X.toFinset).more (Reg.wishAt q 1) fun _ => 0).Ans (S.rule pt) e
        (G.map fun i => S.v i).toFinset ∧ ∀ i ∈ G.map (fun i => S.v i), ∃ x ∈ S.A, S.v x = i := by
  obtain ⟨F, e1⟩ := ask_fine m hf H hX hq
  have hw := exit_wall hq
  have hqA : ∀ q' ∈ [q], q' < S.T.length := fun q' h' => by
    rw [List.mem_singleton.1 h']
    exact hf.lt q (mem_A.1 (H.ts.1 (List.mem_toFinset.2 hw.1)))
  obtain ⟨k1, k2⟩ := child_right F hG
  rw [ask_v hqA] at k1 k2
  rw [e1] at k1
  refine ⟨k1, fun i hi => ?_⟩
  obtain ⟨x', hx', e'⟩ := k2 i hi
  exact ⟨x', mem_A.1 (H.ts.1 (List.mem_toFinset.2 hx')), e'⟩

theorem rest_answer (m : Reg.Min 0 r (S.reg g) d k) (hf : S.Fine K g pt)
    (hs : (S.reg g).Swap d X.toFinset x y) (hne : S.out (X ++ S.capE x y) ≠ []) {e : ℕ}
    {G : List ℕ} (hG : Spec K (S.sub (S.out (X ++ S.capE x y)) [] [], e) G) :
    ((S.reg g).res ((S.reg g).A \ (X.toFinset ∪ (S.reg g).capE x y))).Ans (S.rule pt) e
        (G.map fun i => S.v i).toFinset ∧ ∀ i ∈ G.map (fun i => S.v i), ∃ x ∈ S.A, S.v x = i := by
  obtain ⟨F, e1⟩ := rest_fine m hf hs hne
  obtain ⟨k1, k2⟩ := child_right F hG
  rw [ask_v fun q' h' => absurd h' List.not_mem_nil] at k1 k2
  rw [e1] at k1
  refine ⟨k1, fun i hi => ?_⟩
  obtain ⟨x', hx', e'⟩ := k2 i hi
  exact ⟨x', (mem_out.1 hx').1, e'⟩

theorem cap_answer (m : Reg.Min 0 r (S.reg g) d k) (hf : S.Fine K g pt)
    (hs : (S.reg g).Swap d X.toFinset x y) (hX : X.Nodup) {G : List ℕ}
    (hG : Spec K ((S.cap (inputOf z K) X x y).new, d) G) :
    ∃ κ c₁ c₂ α β γ, Reg.CapOf r (S.reg g) d k X.toFinset x y κ c₁ c₂ (S.n x) α β γ ∧
      ((S.reg g).capReg X.toFinset x (S.n x) y α β γ).Ans (S.rule pt) d (G.map fun i => S.v i).toFinset ∧
      ∀ i ∈ G.map (fun i => S.v i), ∃ x ∈ S.A, S.v x = i := by
  obtain ⟨κ, c₁, c₂, α, β, γ, Q, e, F⟩ := cap_fine (z := z) m hf hs hX
  obtain ⟨k1, k2⟩ := child_right F hG
  have hv := cap_v (I := inputOf z K) (X := X) hf.toTab (mem_A.1 (Q.H.ts.1 Q.H.x_mem.1))
    (mem_A.1 (Q.H.ts.1 Q.oX)) (mem_A.1 (Q.H.ts.1 Q.H.y_mem.1))
  rw [hv] at k1 k2
  rw [e] at k1
  refine ⟨κ, c₁, c₂, α, β, γ, Q, k1, fun i hi => ?_⟩
  obtain ⟨x', hx', e'⟩ := k2 i hi
  exact ⟨x', List.mem_of_mem_filter hx', e'⟩

/-- two lists together -/
theorem union_fin {b c G : List ℕ} (hG : ∀ i, i ∈ G ↔ i ∈ b ∨ i ∈ c) :
    G.dedup.toFinset = b.toFinset ∪ c.toFinset := by
  ext i
  rw [List.mem_toFinset, List.mem_dedup, hG, Finset.mem_union, List.mem_toFinset, List.mem_toFinset]

section Ends
variable {M : ℕ} (h : Ok K M (S, d))
  (hm : ∀ g pt, S.Fine K g pt → Reg.Min 0 (S.rule pt) (S.reg g) d S.k) {t : List ℕ × ℕ × ℕ × ℕ × ℕ}
  (ht : t ∈ S.swaps (inputOf z K) d)
include h hm ht

/-- **An answer for the new complex contains one of the two ends of the new wall** -/
theorem swap_xy {c : List ℕ} (hc : Spec K ((S.cap (inputOf z K) t.1 t.2.1 t.2.2.1).new, d) c) :
    S.w t.2.1 ∈ c.map (fun i => S.v i) ∨ S.v t.2.2.1 ∈ c.map fun i => S.v i := by
  obtain ⟨g, pt, hf, m, hs, hn, -⟩ := swap_all h hm ht
  obtain ⟨κ, c₁, c₂, α, β, γ, Q, k1, -⟩ := cap_answer m hf hs hn hc
  exact (Q.ends k1.got).imp List.mem_toFinset.1 List.mem_toFinset.1

/-- **The answer with the replacement**, if `x'` is a guard in the new complex -/
theorem swap_end_x {b c G : List ℕ} (hb : Spec K (S.sub t.1 [t.2.1] [], t.2.2.1) b)
    (hp : S.v t.2.1 ∉ b.map fun i => S.v i)
    (hc : Spec K ((S.cap (inputOf z K) t.1 t.2.1 t.2.2.1).new, d) c) (hx : S.w t.2.1 ∈ c.map fun i => S.v i)
    (hG : ∀ i, i ∈ G ↔ i ∈ b.map (fun i => S.v i) ∨ i ∈ c.map fun i => S.v i) : Spec K (S, d) G.dedup := by
  have key : ∀ g pt, S.Fine K g pt → (S.reg g).Ans (S.rule pt) d G.dedup.toFinset ∧
      ∀ i ∈ G, ∃ x ∈ S.A, S.v x = i := by
    intro g pt hf
    have m := hm g pt hf
    obtain ⟨hs, hn⟩ := mem_swaps m hf ht
    obtain ⟨κ, c₁, c₂, α, β, γ, Q, k1, k2⟩ := cap_answer m hf hs hn hc
    have hq : t.2.1 ∈ (S.reg g).exits t.1.toFinset := by
      rw [Q.H.ex]; exact Finset.mem_insert_self _ _
    obtain ⟨k3, k4⟩ := ask_answer m hf Q.H hn hq hb
    refine ⟨?_, fun i hi => ((hG i).1 hi).elim (k4 i) (k2 i)⟩
    rw [union_fin hG, Finset.union_comm]
    exact Q.sound_x k1 (List.mem_toFinset.2 hx) k3 fun e => hp (List.mem_toFinset.1 e)
  obtain ⟨g, pt, hf⟩ := h.fine
  exact ⟨List.nodup_dedup _, fun i hi => (key g pt hf).2 i (List.mem_dedup.1 hi),
    fun g pt hf => (key g pt hf).1⟩

/-- **The answer with the replacement**, if `y'` is a guard in the new complex -/
theorem swap_end_y {b c G : List ℕ} (hb : Spec K (S.sub t.1 [t.2.2.1] [], t.2.1) b)
    (hp : S.v t.2.1 ∉ b.map fun i => S.v i)
    (hc : Spec K ((S.cap (inputOf z K) t.1 t.2.1 t.2.2.1).new, d) c) (hy : S.v t.2.2.1 ∈ c.map fun i => S.v i)
    (hG : ∀ i, i ∈ G ↔ i ∈ b.map (fun i => S.v i) ∨ i ∈ c.map fun i => S.v i) : Spec K (S, d) G.dedup := by
  have key : ∀ g pt, S.Fine K g pt → (S.reg g).Ans (S.rule pt) d G.dedup.toFinset ∧
      ∀ i ∈ G, ∃ x ∈ S.A, S.v x = i := by
    intro g pt hf
    have m := hm g pt hf
    obtain ⟨hs, hn⟩ := mem_swaps m hf ht
    obtain ⟨κ, c₁, c₂, α, β, γ, Q, k1, k2⟩ := cap_answer m hf hs hn hc
    have hq : t.2.2.1 ∈ (S.reg g).exits t.1.toFinset := by
      rw [Q.H.ex]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    obtain ⟨k3, k4⟩ := ask_answer m hf Q.H hn hq hb
    refine ⟨?_, fun i hi => ((hG i).1 hi).elim (k4 i) (k2 i)⟩
    rw [union_fin hG, Finset.union_comm]
    exact Q.sound_y k1 (List.mem_toFinset.2 hy) k3 fun e => hp (List.mem_toFinset.1 e)
  obtain ⟨g, pt, hf⟩ := h.fine
  exact ⟨List.nodup_dedup _, fun i hi => (key g pt hf).2 i (List.mem_dedup.1 hi),
    fun g pt hf => (key g pt hf).1⟩

/-- **The answer without the replacement**: `p` is a guard in the answer `b` for `X`; `c` is the answer for the
rest (`[]`, if there is no rest) -/
theorem swap_end_p {q e : ℕ} (hq : q = t.2.1 ∧ e = t.2.2.1 ∨ q = t.2.2.1 ∧ e = t.2.1) {b c G : List ℕ}
    (hb : Spec K (S.sub t.1 [q] [], e) b) (hp : S.v t.2.1 ∈ b.map fun i => S.v i)
    (hc : (S.rests d t.1 t.2.1 t.2.2.1 = [] ∧ c = []) ∨
      ∃ j, S.rests d t.1 t.2.1 t.2.2.1 = [j] ∧ Spec K j c)
    (hG : ∀ i, i ∈ G ↔ i ∈ b.map (fun i => S.v i) ∨ i ∈ c.map fun i => S.v i) : Spec K (S, d) G.dedup := by
  have key : ∀ g pt, S.Fine K g pt → (S.reg g).Ans (S.rule pt) d G.dedup.toFinset ∧
      ∀ i ∈ G, ∃ x ∈ S.A, S.v x = i := by
    intro g pt hf
    have m := hm g pt hf
    obtain ⟨hs, hn⟩ := mem_swaps m hf ht
    have hs' := hs
    obtain ⟨κ, c₁, c₂, H, hj, -, hi, -⟩ := hs'
    have hq' : q ∈ (S.reg g).exits t.1.toFinset := by
      rw [H.ex, Finset.mem_insert, Finset.mem_singleton]; exact hq.imp And.left And.left
    have he : e ∈ t.1.toFinset := by
      rcases hq with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact H.y_mem.1
      · exact H.x_mem.1
    obtain ⟨k3, k4⟩ := ask_answer m hf H hn hq' hb
    rw [union_fin hG]
    have hp' : (S.reg g).org t.2.1 ∈ (b.map fun i => S.v i).toFinset := List.mem_toFinset.2 hp
    unfold rests at hc
    split_ifs at hc with h0
    · rcases hc with ⟨-, rfl⟩ | ⟨j, h1, -⟩
      · refine ⟨H.sound_p (z := d) m hj hi hq' he k3 hp' (Or.inl ⟨?_, rfl⟩), fun i hi =>
          ((hG i).1 hi).elim (k4 i) fun h' => absurd h' List.not_mem_nil⟩
        rw [← rest_fin, h0]; rfl
      · exact h1.elim
    · rcases hc with ⟨h1, -⟩ | ⟨j, h1, hc⟩
      · exact h1.elim
      · obtain rfl := List.singleton_injective h1
        obtain ⟨k1, k2⟩ := rest_answer m hf hs h0 hc
        refine ⟨H.sound_p m hj hi hq' he k3 hp' (Or.inr ⟨?_, fun hd => ?_, k1⟩), fun i hi =>
          ((hG i).1 hi).elim (k4 i) (k2 i)⟩
        · rw [← rest_fin]
          exact List.mem_toFinset.2 (root_mem h0)
        · rw [← rest_fin] at hd
          unfold root
          rw [ite_eq_left (List.mem_toFinset.1 hd)]
          exact Reg.mem_tri_self
  obtain ⟨g, pt, hf⟩ := h.fine
  exact ⟨List.nodup_dedup _, fun i hi => (key g pt hf).2 i (List.mem_dedup.1 hi),
    fun g pt hf => (key g pt hf).1⟩

end Ends

end Cpx

end Algorithm
