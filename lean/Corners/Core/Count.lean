module

public import Corners.Core.Lobes
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Intervals

/-! # The count for a cut step

In Section 5 all triangles `Q` that count for a vertex `z` are taken out, and `z` becomes a guard. The rest falls into
components. `S.Count d k Q z N U` says that this step is right and that `Q` weighs as much as `N` plain triangles
(`val`), and that at most `2 N + 1` links lead out of `Q` (`links`). No reduction applies to `S`, so the step is
not cheap, and we obtain:

* there are exactly `N` components (`Count.card`);
* with a demand at every copy of `z`, the weight of each component is divisible by 3 (`Count.dvd`);
* no component has more than three links to `Q` (`Count.three`), and the links of `Q` lead out of `Q`, up to the known
  ones in `U` (`Count.out`);
* a vertex other than `z` lies in only one component (`Count.one_comp`): otherwise this vertex is a second guard, and the
  step with these two guards is cheap;
* if a triangle of `Q` has a wall that starts or ends at `z`, then `N = 1` (`Count.end_one`).

`runs_total` is the count of the copies of `z` in the rest: the places of `Q` in the fan of `z` cut the fan into
stretches, and each of them is one copy. -/

@[expose] public section

noncomputable section

namespace Corners

open Finset

/-! ## Stretches in a row -/

/-- the first places of the stretches of `J`-free places, and the places of `J` after a free place -/
theorem runs_first (J : Finset ℕ) (n : ℕ) :
    ∑ l ∈ range (n + 1), (if l ∉ J ∧ (l = 0 ∨ l - 1 ∈ J) then 1 else 0) =
      ∑ l ∈ range (n + 1), (if l ∈ J ∧ 0 < l ∧ l - 1 ∉ J then 1 else 0) + if n ∉ J then 1 else 0 := by
  induction n with
  | zero =>
    rw [sum_range_one, sum_range_one]
    by_cases h : 0 ∈ J <;> simp [h]
  | succ n ih =>
    rw [sum_range_succ, ih, sum_range_succ _ (n + 1)]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, false_or, Nat.add_sub_cancel, Nat.succ_pos, true_and]
    by_cases h1 : n ∈ J <;> by_cases h2 : n + 1 ∈ J <;> simp [h1, h2]

/-- the first places of the stretches, and the places of `J` before a free place -/
theorem runs_last (J : Finset ℕ) (n : ℕ) :
    ∑ l ∈ range (n + 1), (if l ∉ J ∧ (l = 0 ∨ l - 1 ∈ J) then 1 else 0) =
      ∑ l ∈ range (n + 1), (if l ∈ J ∧ l + 1 < n + 1 ∧ l + 1 ∉ J then 1 else 0) + if 0 ∉ J then 1 else 0 := by
  rw [sum_range_succ', sum_range_succ]
  have h1 : (if n ∈ J ∧ n + 1 < n + 1 ∧ n + 1 ∉ J then 1 else 0) = 0 := ite_eq_right fun h => absurd h.2.1 (lt_irrefl _)
  rw [h1, add_zero]
  congr 1
  · refine sum_congr rfl fun l hl => ?_
    have := mem_range.1 hl
    refine if_congr ?_ rfl rfl
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h2.resolve_left (Nat.succ_ne_zero l), by omega, h1⟩
    · rintro ⟨h1, -, h2⟩
      exact ⟨h2, Or.inr h1⟩
  · simp

/-- **The count of the stretches.** For the places `J` among `m` places in a row: the free places with a place of `J` or
nothing before them -/
theorem runs_total {J : Finset ℕ} {m : ℕ} (hJ : ∀ l ∈ J, l < m) (hm : 0 < m) :
    ∑ l ∈ J, ((if l = 0 then 1 else 0) + (if l = m - 1 then 1 else 0) - (if 0 < l ∧ l - 1 ∉ J then 1 else 0) -
      (if l + 1 < m ∧ l + 1 ∉ J then 1 else 0) : ℤ) =
      2 - 2 * ((range m).filter fun l => l ∉ J ∧ (l = 0 ∨ l - 1 ∈ J)).card := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hs : J ⊆ range (n + 1) := fun l hl => mem_range.2 (hJ l hl)
  have key : ∀ p : ℕ → Prop, [DecidablePred p] → ∑ l ∈ J, (if p l then 1 else 0 : ℤ) =
      ((∑ l ∈ range (n + 1), if l ∈ J ∧ p l then 1 else 0 : ℕ) : ℤ) := by
    intro p _
    rw [Nat.cast_sum, ← sum_subset hs]
    · exact sum_congr rfl fun l hl => by simp [hl]
    · intro l _ hl
      simp [hl]
  have h1 := runs_first J n
  have h2 := runs_last J n
  have e0 : ∑ l ∈ J, (if l = 0 then 1 else 0 : ℤ) = if 0 ∈ J then 1 else 0 := sum_ite_eq' J 0 fun _ => 1
  have e1 : ∑ l ∈ J, (if l = n + 1 - 1 then 1 else 0 : ℤ) = if n ∈ J then 1 else 0 := sum_ite_eq' J n fun _ => 1
  rw [sum_sub_distrib, sum_sub_distrib, sum_add_distrib, e0, e1, key fun l => 0 < l ∧ l - 1 ∉ J,
    key fun l => l + 1 < n + 1 ∧ l + 1 ∉ J, card_filter]
  by_cases c1 : 0 ∈ J <;> by_cases c2 : n ∈ J <;>
    simp only [c1, c2, not_true_eq_false, not_false_eq_true, ite_true, ite_false] at h1 h2 ⊢ <;> omega

namespace Reg

variable {D V : Type} [DecidableEq D] {S : Reg D V} {r : Rule V} {d : D} {k N ν : ℕ} {x y a : D}
  {z q : V} {m : ℕ} {ρ : ℕ → D} {I J : Finset ℕ} {t Q U C C' : Finset D} {A A' : Finset V} {i j l : ℕ}

/-! ## The step with the guard `z` -/

/-- the triangles `Q` are taken out, `z` becomes a guard, and `Q` weighs as much as `N` plain triangles. The links in
`U` lead to triangles of `Q` -/
structure Count (S : Reg D V) (d : D) (k : ℕ) (Q : Finset D) (z : V) (N : ℕ) (U : Finset D) : Prop where
  tries : S.Tries Q
  ok : S.CutOK d Q {z}
  zm : ∃ x ∈ S.A, S.org x = z
  val : (S.res (S.A \ Q)).val6 + 6 * N = 18 * k + 6 * S.cops (S.A \ Q) {z}
  links : ((Q.filter fun x => S.Link x) \ U).card ≤ 2 * N + 1
  pairs : ∀ x ∈ U, S.lk x ∈ Q

/-- more guards do no harm -/
theorem CutOK.mono (h : S.CutOK d Q A) (hA : A ⊆ A') : S.CutOK d Q A' := by
  have hit : ∀ {y}, S.Hit A y → S.Hit A' y := fun h => h.mono hA
  have sure : ∀ {y}, S.Sure d Q A y → S.Sure d Q A' y := fun h => h.imp (fun h => ⟨h.1, hit h.2⟩) id
  refine ⟨h.ts, fun x hx => (h.hit x hx).imp hit fun ⟨h1, h2, h3⟩ => ⟨h1, h2, ?_⟩,
    fun x hx h0 => (h.dm x hx h0).imp (fun h => hA h) fun h => hA h, fun x hx h0 => hA (h.am x hx h0)⟩
  exact h3.imp (fun ⟨y, a1, a2, a3⟩ => ⟨y, a1, a2, sure a3⟩)
    fun ⟨y, a1, a2, a3, a4, a5⟩ => ⟨y, a1, a2, a3, sure a4, sure a5⟩

namespace Count
variable (M : S.Base d k) (B : S.Count d k Q z N U)
include M B

theorem tset_rest : S.TSet (S.A \ Q) := B.ok.ts.compl M.glued

/-- the links that lead out of `Q` -/
theorem exits_le : (S.exits Q).card ≤ 2 * N + 1 := by
  refine (card_le_card fun x hx => ?_).trans B.links
  obtain ⟨h1, h2, h3⟩ := mem_exits.1 hx
  exact mem_sdiff.2 ⟨mem_filter.2 ⟨h1, h2⟩, fun h4 => h3 (B.pairs x h4)⟩

theorem sum_exits : ∑ C ∈ S.comps (S.A \ Q), (S.exits C).card = (S.exits Q).card := by
  have h := M.glued
  have tY := B.tset_rest M
  rw [← h.exits_compl B.ok.ts]
  have h1 : (S.exits (S.A \ Q)).card = ∑ x ∈ S.A \ Q, if x ∈ S.exits (S.A \ Q) then 1 else 0 := by
    rw [← card_filter]
    congr 1
    ext x
    rw [mem_filter]
    exact ⟨fun hx => ⟨(mem_exits.1 hx).1, hx⟩, fun hx => hx.2⟩
  rw [h1, ← sum_comps h tY]
  refine sum_congr rfl fun C hC => ?_
  rw [← card_filter]
  congr 1
  ext x
  rw [mem_filter, exits_comp h tY hC]

/-- every component has at least two links to `Q` -/
theorem two (hC : C ∈ S.comps (S.A \ Q)) : 2 ≤ (S.exits C).card := by
  have h := M.glued
  have tY := B.tset_rest M
  refine M.two_exits (comp_tset h tY hC) (comp_conn h tY hC).1 fun e => ?_
  obtain ⟨x, hx⟩ := B.tries.1
  have h1 : x ∈ C := e ▸ B.ok.ts.1 hx
  exact (mem_sdiff.1 (comp_sub h tY hC h1)).2 hx

theorem card_le : 2 * (S.comps (S.A \ Q)).card ≤ (S.exits Q).card := by
  rw [← B.sum_exits M, mul_comm, ← smul_eq_mul]
  exact card_nsmul_le_sum _ _ _ fun C hC => B.two M hC

/-- the step is not cheap -/
theorem not_cheap : k + ∑ C ∈ S.comps (S.A \ Q), S.cops C {z} ≤ ∑ C ∈ S.comps (S.A \ Q), S.share C {z} := by
  have h := M.no_cut B.tries (A := {z}) (by simp) (fun a ha => mem_singleton.1 ha ▸ B.zm) B.ok
  unfold Cheap at h
  rw [card_singleton] at h
  omega

/-- the sum of all weights, with a demand at every copy of `z` -/
theorem total : ∑ C ∈ S.comps (S.A \ Q), ((S.res C).val6 + 12 * S.cops C {z} + 6) + 6 * N =
    18 * (k + ∑ C ∈ S.comps (S.A \ Q), S.cops C {z}) + 6 * (S.comps (S.A \ Q)).card := by
  have h := M.glued
  have tY := B.tset_rest M
  have h1 := B.val
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_val6 h tY, sum_cops h tY, sum_const, smul_eq_mul]
  omega

/-- **There are exactly `N` components** -/
theorem card : (S.comps (S.A \ Q)).card = N := by
  have h1 := B.card_le M
  have h2 := B.exits_le M
  have h3 := B.not_cheap M
  have h4 := B.total M
  have h5 : 18 * ∑ C ∈ S.comps (S.A \ Q), S.share C {z} ≤
      ∑ C ∈ S.comps (S.A \ Q), ((S.res C).val6 + 12 * S.cops C {z} + 6) := by
    rw [mul_sum]
    exact sum_le_sum fun C _ => Nat.mul_div_le _ 18
  omega

/-- **With a demand at every copy of `z`, the weight of every component is divisible by 3** -/
theorem dvd (hC : C ∈ S.comps (S.A \ Q)) : (S.res C).val6 + 12 * S.cops C {z} + 6 = 18 * S.share C {z} := by
  have h1 := B.card M
  have h3 := B.not_cheap M
  have h4 := B.total M
  have h5 : ∀ C ∈ S.comps (S.A \ Q), 18 * S.share C {z} ≤ (S.res C).val6 + 12 * S.cops C {z} + 6 :=
    fun C _ => Nat.mul_div_le _ 18
  have h6 := sum_le_sum h5
  rw [← mul_sum] at h6
  refine ((sum_eq_sum_iff_of_le h5).1 ?_ C hC).symm
  rw [← mul_sum]
  omega

theorem exits_ge : 2 * N ≤ (S.exits Q).card := B.card M ▸ B.card_le M

/-- **No component has more than three links to `Q`** -/
theorem three (hC : C ∈ S.comps (S.A \ Q)) : (S.exits C).card ≤ 3 := by
  have h1 := B.sum_exits M
  have h2 := B.exits_le M
  have h3 : ((S.comps (S.A \ Q)).erase C).card • 2 ≤ ∑ C ∈ (S.comps (S.A \ Q)).erase C, (S.exits C).card :=
    card_nsmul_le_sum _ _ _ fun C' hC' => B.two M (mem_of_mem_erase hC')
  rw [card_erase_of_mem hC, B.card M, smul_eq_mul] at h3
  rw [← add_sum_erase _ _ hC] at h1
  have h4 : 0 < N := B.card M ▸ card_pos.2 ⟨C, hC⟩
  omega

/-- **The links of `Q` lead out of `Q`**, up to those in `U` -/
theorem out (hx : x ∈ Q) (hl : S.Link x) (h1 : x ∉ U) (h2 : S.lk x ∉ U) : S.lk x ∉ Q := by
  intro h3
  have h := M.glued
  have h4 : (S.exits Q) ⊆ (((Q.filter fun x => S.Link x) \ U).erase x).erase (S.lk x) := by
    intro y hy
    obtain ⟨a1, a2, a3⟩ := mem_exits.1 hy
    refine mem_erase.2 ⟨fun e => a3 ?_, mem_erase.2 ⟨fun e => a3 (e ▸ h3),
      mem_sdiff.2 ⟨mem_filter.2 ⟨a1, a2⟩, fun h4 => a3 (B.pairs y h4)⟩⟩⟩
    rw [e, h.lk2 x hl.1]
    exact hx
  have h5 := card_le_card h4
  have h6 : x ∈ (Q.filter fun x => S.Link x) \ U := mem_sdiff.2 ⟨mem_filter.2 ⟨hx, hl⟩, h1⟩
  have h7 : S.lk x ∈ ((Q.filter fun x => S.Link x) \ U).erase x :=
    mem_erase.2 ⟨hl.2.2, mem_sdiff.2 ⟨mem_filter.2 ⟨h3, hl.symm h⟩, h2⟩⟩
  rw [card_erase_of_mem h7, card_erase_of_mem h6] at h5
  have h8 := B.links
  have h9 := B.exits_ge M
  have h10 : 0 < N := by
    by_contra h0
    have h11 := h7
    have h12 := card_le_card (singleton_subset_iff.2 h11)
    rw [card_erase_of_mem h6, card_singleton] at h12
    omega
  omega

/-- **A vertex other than `z` lies in only one component**: otherwise the step with the guards `z` and `q` is cheap -/
theorem one_comp (hq : q ≠ z) (hC : C ∈ S.comps (S.A \ Q)) (hC' : C' ∈ S.comps (S.A \ Q)) (hx : x ∈ C)
    (hy : y ∈ C') (ex : S.org x = q) (ey : S.org y = q) : C = C' := by
  classical
  by_contra hne
  have h := M.glued
  have tY := B.tset_rest M
  have h1 := M.no_cut B.tries (A := {z, q}) card_le_two (fun a ha => ?_) (B.ok.mono (by simp))
  rotate_left
  · rcases mem_insert.1 ha with rfl | ha
    · exact B.zm
    · exact ⟨x, tY.1 (comp_sub h tY hC hx), ex.trans (mem_singleton.1 ha).symm⟩
  refine h1 ?_
  unfold Cheap
  rw [card_pair hq.symm]
  have pos : ∀ {C x}, C ∈ S.comps (S.A \ Q) → x ∈ C → S.org x = q → 0 < S.cops C {q} := fun hC hx e =>
    cops_pos M.ok (comp_tset h tY hC) (comp_conn h tY hC) hx (mem_singleton.2 e)
  have p1 := pos hC hx ex
  have p2 := pos hC' hy ey
  have h2 : ∀ C ∈ S.comps (S.A \ Q), S.share C {z, q} + (if 0 < S.cops C {q} then 1 else 0) ≤
      S.share C {z} + S.cops C {q} := by
    intro C hC
    have h3 := B.dvd M hC
    have h4 : S.share C {z, q} = ((S.res C).val6 + 12 * S.cops C {z, q} + 6) / 18 := rfl
    rw [cops_pair hq.symm] at h4
    split_ifs <;> omega
  have h3 := sum_le_sum h2
  have h4 : 2 ≤ ∑ C ∈ S.comps (S.A \ Q), (if 0 < S.cops C {q} then 1 else 0) := by
    rw [← card_filter]
    refine one_lt_card.2 ⟨C, mem_filter.2 ⟨hC, p1⟩, C', mem_filter.2 ⟨hC', p2⟩, hne⟩
  rw [sum_add_distrib, sum_add_distrib] at h3
  have h5 := B.total M
  have h6 : ∑ C ∈ S.comps (S.A \ Q), ((S.res C).val6 + 12 * S.cops C {z} + 6) =
      18 * ∑ C ∈ S.comps (S.A \ Q), S.share C {z} := by
    rw [mul_sum]
    exact sum_congr rfl fun C hC => B.dvd M hC
  have h7 := B.card M
  have h8 : ∑ C ∈ S.comps (S.A \ Q), S.cops C {z, q} =
      ∑ C ∈ S.comps (S.A \ Q), S.cops C {z} + ∑ C ∈ S.comps (S.A \ Q), S.cops C {q} := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun C _ => cops_pair hq.symm C
  omega

/-- **A triangle of `Q` with a wall at `z`**: let `a` be the wall, and let the vertex opposite `a` not be `z`. If both
links lead out of `Q`, then `Q` weighs as much as one plain triangle. Both links lead to the only component with the
vertex opposite `a`, so this component and the triangle of `a` have at most one link to the rest -/
theorem end_one (haQ : a ∈ Q) (hw : S.Wall a) (h1 : S.lk (S.nx a) ∉ Q) (h2 : S.lk (S.pv a) ∉ Q)
    (hz : S.org (S.pv a) ≠ z) : N = 1 := by
  classical
  have h := M.glued
  have tY := B.tset_rest M
  obtain ⟨l1, l2⟩ := M.links_of_wall hw
  have haA := hw.1
  obtain ⟨C, hC, c1⟩ := comp_cover h tY (mem_sdiff.2 ⟨l1.2.1, h1⟩)
  obtain ⟨C', hC', c2⟩ := comp_cover h tY (mem_sdiff.2 ⟨l2.2.1, h2⟩)
  have tC := comp_tset h tY hC
  have e : C = C' := B.one_comp M (q := S.org (S.pv a)) hz hC hC' c1 ((comp_tset h tY hC').2 _ c2)
    ((h.org_lk l1).trans rfl) (h.dst_lk l2)
  subst e
  have offQ : ∀ {x}, x ∈ C → x ∉ Q := fun hx => (mem_sdiff.1 (comp_sub h tY hC hx)).2
  have ta : S.tri a ⊆ Q := B.ok.ts.tri_sub haQ
  have tB : S.TSet (C ∪ S.tri a) := tC.union (h.tset_tri haA)
  have e1 : S.lk (S.lk (S.nx a)) = S.nx a := h.lk2 _ l1.1
  have e2 : S.lk (S.lk (S.pv a)) = S.pv a := h.lk2 _ l2.1
  have x1 : S.lk (S.nx a) ∈ S.exits C := mem_exits.2 ⟨c1, l1.symm h, by
    rw [e1]
    exact fun h3 => offQ h3 (ta nx_mem_tri)⟩
  have x2 : S.lk (S.pv a) ∈ S.exits C := mem_exits.2 ⟨c2, l2.symm h, by
    rw [e2]
    exact fun h3 => offQ h3 (ta pv_mem_tri)⟩
  have ne : S.lk (S.nx a) ≠ S.lk (S.pv a) := fun e => h.nx_ne_pv haA (h.lk_inj l1.1 l2.1 e)
  have h3 : S.exits (C ∪ S.tri a) ⊆ ((S.exits C).erase (S.lk (S.nx a))).erase (S.lk (S.pv a)) := by
    intro x hx
    obtain ⟨a1, a2, a3⟩ := mem_exits.1 hx
    rw [mem_union, not_or] at a3
    rcases mem_union.1 a1 with a1 | a1
    · refine mem_erase.2 ⟨fun e => a3.2 ?_, mem_erase.2 ⟨fun e => a3.2 ?_, mem_exits.2 ⟨a1, a2, a3.1⟩⟩⟩
      · rw [e, e2]
        exact pv_mem_tri
      · rw [e, e1]
        exact nx_mem_tri
    · exfalso
      rcases mem_tri.1 a1 with e | e | e
      · exact hw.2 (e ▸ a2)
      · exact a3.1 (e ▸ c1)
      · exact a3.1 (e ▸ c2)
  have h4 := card_le_card h3
  rw [card_erase_of_mem (mem_erase.2 ⟨ne.symm, x2⟩), card_erase_of_mem x1] at h4
  have h5 := B.three M hC
  have h6 : C ∪ S.tri a = S.A := by
    by_contra h6
    have := M.two_exits tB ⟨a, mem_union_right _ mem_tri_self⟩ h6
    omega
  rw [← B.card M, card_eq_one]
  refine ⟨C, Finset.eq_singleton_iff_unique_mem.2 ⟨hC, fun C'' h7 => ?_⟩⟩
  obtain ⟨x, hx⟩ := (comp_conn h tY h7).1
  have h8 := mem_sdiff.1 (comp_sub h tY h7 hx)
  rw [← h6] at h8
  exact comp_same h tY h7 hC hx ((mem_union.1 h8.1).resolve_right fun h9 => h8.2 (ta h9))

end Count
end Reg
end Corners
