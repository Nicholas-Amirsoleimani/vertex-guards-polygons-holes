module

public import Corners.Core.Count

/-! # The count in the fan of a vertex

The triangles at the places `J` of the fan of `z` are taken out, and a set `t` of further triangles (`taken`, `FanCut`).

* `FanCut.cops_eq`: the copies of `z` in what is left, or in one component of it: the free places with a place of `J` or
  nothing before them.
* `FanCut.val`: the weight of what is left. A place of `J` with a plain triangle, or with a loaded wall that ends at
  `z`, counts like a plain triangle (`Row.heavy_six`).
* `FanCut.ends`: if a loaded wall ends at `z`, nothing else can be taken out.
* `Min.windows`: otherwise the components are as described in `Windows`. -/

@[expose] public section

noncomputable section

namespace Corners
namespace Reg

open Finset

variable {D V : Type} [DecidableEq D] {S : Reg D V} {r : Rule V} {d : D} {k N ν : ℕ} {x y a : D}
  {z : V} {m : ℕ} {ρ : ℕ → D} {I J : Finset ℕ} {t Q U C : Finset D} {i j l : ℕ}

/-! ## The weight of what is left -/

/-- what the side `x` of `Q` contributes to the weight that is taken out with `Q` -/
def gain (S : Reg D V) (Q : Finset D) (x : D) : ℤ :=
  1 + 3 * (if S.Link x then 0 else 1) + 6 * S.dm x - 3 * (if S.Link x ∧ S.lk x ∉ Q then 1 else 0)

theorem Min.val_out (M : Min ν r S d k) (tQ : S.TSet Q) :
    ((S.res (S.A \ Q)).val6 : ℤ) + ∑ x ∈ Q, S.gain Q x = 18 * k + 6 := by
  have h := M.glued
  have h1 := h.val6_split tQ
  have h2 : (S.res Q).val6 = Q.card + 3 * ((S.W ∩ Q).card + (S.exits Q).card) +
      6 * (∑ x ∈ Q, S.dm x) + 12 * (∑ x ∈ Q, S.am x) := val6_res tQ.1
  rw [sum_eq_zero fun x hx => M.no_am x (tQ.1 hx), M.val] at *
  have h3 : (S.W ∩ Q).card = ∑ x ∈ Q, if S.Link x then 0 else 1 := by
    have e : S.W ∩ Q = Q.filter fun x => ¬ S.Link x := by
      ext x
      rw [mem_inter, mem_filter, mem_W]
      exact ⟨fun h1 => ⟨h1.2, h1.1.2⟩, fun h1 => ⟨⟨tQ.1 h1.1, h1.2⟩, h1.1⟩⟩
    rw [e, card_filter]
    exact sum_congr rfl fun x _ => by split_ifs <;> simp_all
  have h4 : (S.exits Q).card = ∑ x ∈ Q, if S.Link x ∧ S.lk x ∉ Q then 1 else 0 := by
    rw [exits, card_filter]
  have h5 : ∑ x ∈ Q, S.gain Q x = Q.card + 3 * (S.W ∩ Q).card + 6 * ∑ x ∈ Q, S.dm x - 3 * (S.exits Q).card := by
    unfold gain
    rw [h3, h4, sum_sub_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
    push_cast
    simp
  rw [h5]
  have h1' := congrArg (Nat.cast : ℕ → ℤ) h1
  have h2' := congrArg (Nat.cast : ℕ → ℤ) h2
  push_cast at h1' h2' ⊢
  linarith

/-! ## The places that are taken out -/

/-- the triangles at the places `J`, and `t` -/
def taken (S : Reg D V) (ρ : ℕ → D) (J : Finset ℕ) (t : Finset D) : Finset D :=
  J.biUnion (fun i => S.tri (ρ i)) ∪ t

theorem mem_taken : x ∈ S.taken ρ J t ↔ (∃ i ∈ J, x ∈ S.tri (ρ i)) ∨ x ∈ t := by
  simp only [taken, mem_union, mem_biUnion]

theorem wind_eq : S.wind ρ J t = S.A \ S.taken ρ J t := rfl

/-- `J` is a set of places in the fan of `z`, and `t` a set of triangles outside the fan -/
structure FanCut (S : Reg D V) (z : V) (m : ℕ) (ρ : ℕ → D) (J : Finset ℕ) (t : Finset D) : Prop where
  row : S.Row z m ρ
  sub : ∀ i ∈ J, i < m
  ts : S.TSet t
  dis : ∀ x ∈ t, x ∉ S.band m ρ

theorem Cut.fan (C : S.Cut z m ρ I t) : S.FanCut z m ρ I t := ⟨C.row, C.sub, C.ts, C.dis⟩

namespace FanCut
variable (M : Min ν r S d k) (F : S.FanCut z m ρ J t)
include M F

theorem tset : S.TSet (S.taken ρ J t) := by
  have h := M.glued
  refine TSet.union ⟨fun x hx => ?_, fun x hx => ?_⟩ F.ts
  · obtain ⟨i, hi, hxi⟩ := mem_biUnion.1 hx
    exact h.tri_sub (F.row.memA (F.sub i hi)) hxi
  · obtain ⟨i, hi, hxi⟩ := mem_biUnion.1 hx
    exact mem_biUnion.2 ⟨i, hi, (h.tset_tri (F.row.memA (F.sub i hi))).2 x hxi⟩

/-- a triangle of the fan is taken out if its place is in `J` -/
theorem mem_iff (hl : l < m) (hx : x ∈ S.tri (ρ l)) : x ∈ S.taken ρ J t ↔ l ∈ J := by
  rw [mem_taken]
  constructor
  · rintro (⟨i, hi, h1⟩ | h1)
    · rwa [(F.row.run M).uniq M.glued hl (F.sub i hi) hx h1]
    · exact absurd (Reg.mem_band.2 ⟨l, hl, hx⟩) (F.dis x h1)
  · exact fun h1 => Or.inl ⟨l, h1, hx⟩

/-- **The copies of `z`** in what is left, or in a component of it: the free places with a place of `J` or nothing
before them -/
theorem cops_eq (hC : C ⊆ S.wind ρ J t) (hw : ∀ x ∈ C, (S.res C).Wall x ↔ (S.res (S.wind ρ J t)).Wall x) :
    S.cops C {z} = ((range m).filter fun l => (l ∉ J ∧ (l = 0 ∨ l - 1 ∈ J)) ∧ ρ l ∈ C).card := by
  classical
  have h := M.glued
  have R := F.row.run M
  have h1 : S.cops C {z} = (C.filter fun x => (S.res C).Wall x ∧ S.org x = z).card := by
    rw [card_filter]
    refine sum_congr rfl fun x _ => ?_
    unfold dem
    simp only [mem_singleton]
  rw [h1, ← card_image_of_injOn (s := (range m).filter fun l => (l ∉ J ∧ (l = 0 ∨ l - 1 ∈ J)) ∧ ρ l ∈ C) (f := ρ)
    fun i hi j hj e => F.row.index_inj (mem_range.1 (mem_filter.1 (mem_coe.1 hi)).1)
      (mem_range.1 (mem_filter.1 (mem_coe.1 hj)).1) e]
  congr 1
  have key : ∀ l < m, ρ l ∈ C → ((S.res C).Wall (ρ l) ↔ (l ∉ J ∧ (l = 0 ∨ l - 1 ∈ J))) := by
    intro l hl hlC
    have h2 : l ∉ J := fun h3 => (mem_sdiff.1 (hC hlC)).2 ((F.mem_iff M hl mem_tri_self).2 h3)
    have hB : S.wind ρ J t ⊆ S.A := sdiff_subset
    rw [hw _ hlC]
    have h3 : (S.res (S.wind ρ J t)).Wall (ρ l) ↔ ¬ (S.res (S.wind ρ J t)).Link (ρ l) :=
      ⟨fun h => h.2, fun h => ⟨hC hlC, h⟩⟩
    rw [h3, link_res hB]
    rcases Nat.eq_zero_or_pos l with rfl | h0
    · have : ¬ S.Link (ρ 0) := F.row.first.2
      tauto
    · obtain ⟨i, rfl⟩ : ∃ i, l = i + 1 := ⟨l - 1, by omega⟩
      have h4 := R.link_succ h hl
      have h5 : S.lk (ρ (i + 1)) ∈ S.wind ρ J t ↔ i ∉ J := by
        rw [R.lk_succ h hl, wind_eq, mem_sdiff, F.mem_iff M (by omega : i < m) pv_mem_tri]
        exact ⟨fun h => h.2, fun h6 => ⟨h.pvA (F.row.memA (by omega)), h6⟩⟩
      rw [h5]
      have h6 := hC hlC
      simp only [Nat.add_sub_cancel, Nat.add_eq_zero_iff, one_ne_zero, and_false, false_or]
      tauto
  ext x
  rw [mem_filter, mem_image]
  constructor
  · rintro ⟨h2, h3, h4⟩
    obtain ⟨l, hl, rfl⟩ := F.row.index ((sdiff_subset : S.wind ρ J t ⊆ S.A) (hC h2)) h4
    exact ⟨l, mem_filter.2 ⟨mem_range.2 hl, (key l hl h2).1 h3, h2⟩, rfl⟩
  · rintro ⟨l, h2, rfl⟩
    obtain ⟨h3, h4, h5⟩ := mem_filter.1 h2
    exact ⟨h5, (key l (mem_range.1 h3) h5).2 h4, F.row.org_eq (mem_range.1 h3)⟩

theorem sum_taken (g : D → ℤ) : ∑ x ∈ S.taken ρ J t, g x =
    ∑ l ∈ J, (g (ρ l) + g (S.nx (ρ l)) + g (S.pv (ρ l))) + ∑ x ∈ t, g x := by
  have h := M.glued
  rw [taken, sum_union, sum_biUnion]
  · congr 1
    exact sum_congr rfl fun l hl => Eul.sum_tri h (F.row.memA (F.sub l hl)) g
  · intro i hi j hj hij
    refine disjoint_left.2 fun x h1 h2 => hij ?_
    exact (F.row.run M).uniq h (F.sub i (mem_coe.1 hi)) (F.sub j (mem_coe.1 hj)) h1 h2
  · refine disjoint_left.2 fun x h1 h2 => ?_
    obtain ⟨l, hl, h3⟩ := mem_biUnion.1 h1
    exact F.dis x h2 (Reg.mem_band.2 ⟨l, F.sub l hl, h3⟩)

/-- **The weight of what is left.** `hs` says that the places of `J` and `t` count together like `N` plain
triangles. -/
theorem val (hs : ∑ l ∈ J, (2 + 6 * (S.dm (ρ l) + S.dm (S.pv (ρ l)) : ℤ) + S.gain (S.taken ρ J t) (S.nx (ρ l))) +
      ∑ x ∈ t, S.gain (S.taken ρ J t) x = 6 * N) :
    (S.res (S.wind ρ J t)).val6 + 6 * N = 18 * k + 6 * S.cops (S.wind ρ J t) {z} := by
  have h := M.glued
  have R := F.row.run M
  have h1 := M.val_out (F.tset M)
  rw [F.sum_taken M] at h1
  have h2 : S.cops (S.wind ρ J t) {z} = ((range m).filter fun l => l ∉ J ∧ (l = 0 ∨ l - 1 ∈ J)).card := by
    rw [F.cops_eq M (Subset.refl _) fun _ _ => Iff.rfl]
    congr 1
    refine filter_congr fun l hl => ⟨fun h3 => h3.1, fun h3 => ⟨h3, ?_⟩⟩
    refine mem_sdiff.2 ⟨F.row.memA (mem_range.1 hl), fun h4 => h3.1 ?_⟩
    exact (F.mem_iff M (mem_range.1 hl) mem_tri_self).1 h4
  have h3 := runs_total F.sub F.row.pos
  rw [← h2] at h3
  have h4 : ∀ l ∈ J, S.gain (S.taken ρ J t) (ρ l) + S.gain (S.taken ρ J t) (S.pv (ρ l)) =
      2 + 6 * (S.dm (ρ l) + S.dm (S.pv (ρ l)) : ℤ) + 3 * ((if l = 0 then 1 else 0) + (if l = m - 1 then 1 else 0) -
        (if 0 < l ∧ l - 1 ∉ J then 1 else 0) - (if l + 1 < m ∧ l + 1 ∉ J then 1 else 0)) := by
    intro l hl
    have hlm := F.sub l hl
    have e1 : (if S.Link (ρ l) then 0 else 1 : ℤ) = if l = 0 then 1 else 0 := by
      rw [if_congr (R.link_iff h hlm) rfl rfl]
      split_ifs <;> first | rfl | omega
    have e2 : (if S.Link (S.pv (ρ l)) then 0 else 1 : ℤ) = if l = m - 1 then 1 else 0 := by
      rw [if_congr (R.link_pv hlm) rfl rfl]
      split_ifs <;> first | rfl | omega
    have e3 : (if S.Link (ρ l) ∧ S.lk (ρ l) ∉ S.taken ρ J t then 1 else 0 : ℤ) =
        if 0 < l ∧ l - 1 ∉ J then 1 else 0 := by
      refine if_congr ?_ rfl rfl
      rw [R.link_iff h hlm]
      refine and_congr_right fun h0 => not_congr ?_
      obtain ⟨i, rfl⟩ : ∃ i, l = i + 1 := ⟨l - 1, by omega⟩
      rw [R.lk_succ h hlm, F.mem_iff M (by omega : i < m) pv_mem_tri, Nat.add_sub_cancel]
    have e4 : (if S.Link (S.pv (ρ l)) ∧ S.lk (S.pv (ρ l)) ∉ S.taken ρ J t then 1 else 0 : ℤ) =
        if l + 1 < m ∧ l + 1 ∉ J then 1 else 0 := by
      refine if_congr ?_ rfl rfl
      rw [R.link_pv hlm]
      refine and_congr_right fun h0 => not_congr ?_
      rw [R.lk_pv h0, F.mem_iff M h0 mem_tri_self]
    unfold gain
    rw [e1, e2, e3, e4]
    ring
  have h5 : ∑ l ∈ J, (S.gain (S.taken ρ J t) (ρ l) + S.gain (S.taken ρ J t) (S.nx (ρ l)) +
      S.gain (S.taken ρ J t) (S.pv (ρ l))) =
      ∑ l ∈ J, (2 + 6 * (S.dm (ρ l) + S.dm (S.pv (ρ l)) : ℤ) + S.gain (S.taken ρ J t) (S.nx (ρ l))) +
        3 * (2 - 2 * (S.cops (S.wind ρ J t) {z} : ℤ)) := by
    rw [← h3, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun l hl => ?_
    linarith [h4 l hl]
  rw [h5] at h1
  have h6 : ((S.res (S.A \ S.taken ρ J t)).val6 : ℤ) = (S.res (S.wind ρ J t)).val6 := rfl
  rw [h6] at h1
  have h7 : ((S.res (S.wind ρ J t)).val6 : ℤ) + 6 * N = 18 * k + 6 * S.cops (S.wind ρ J t) {z} := by linarith
  exact_mod_cast h7

/-- the triangle behind the side opposite `z` is not taken out, if it isn't in `t`: it does not lie in the fan -/
theorem opp_out (hl : l < m) (h1 : S.Link (S.nx (ρ l))) (h2 : S.lk (S.nx (ρ l)) ∉ t) :
    S.lk (S.nx (ρ l)) ∉ S.taken ρ J t := by
  rw [mem_taken, not_or]
  refine ⟨fun ⟨i, hi, h3⟩ => F.row.opp_band M hl h1 (Reg.mem_band.2 ⟨i, F.sub i hi, h3⟩), h2⟩

/-- **If a loaded wall ends at `z`**, or any other wall at `z` belongs to a triangle that is taken out, then nothing
else is taken out -/
theorem ends (B : S.Count d k (S.taken ρ J t) z N U) (hU : ∀ l < m, ρ l ∉ U ∧ S.pv (ρ l) ∉ U)
    (ht : ∀ l ∈ J, l = 0 ∨ l = m - 1 → S.Link (S.nx (ρ l)) → S.lk (S.nx (ρ l)) ∉ t) (h0 : 0 ∈ J ∨ m - 1 ∈ J) :
    N = 1 := by
  have h := M.glued
  have R := F.row.run M
  have hm := F.row.pos
  have hQ : ∀ {l x}, l ∈ J → x ∈ S.tri (ρ l) → x ∈ S.taken ρ J t := fun h1 h2 => mem_taken.2 (Or.inl ⟨_, h1, h2⟩)
  rcases h0 with h0 | h0
  · obtain ⟨l1, l2⟩ := M.links_of_wall F.row.first
    have h1 := (R.link_pv hm).1 l2
    refine B.end_one M.toBase (hQ h0 mem_tri_self) F.row.first (F.opp_out M hm l1 (ht 0 h0 (Or.inl rfl) l1)) ?_
      (F.row.pv_ne M hm)
    refine B.out M.toBase (hQ h0 pv_mem_tri) l2 (hU 0 hm).2 ?_
    rw [R.lk_pv h1]
    exact (hU 1 h1).1
  · have hl : m - 1 < m := by omega
    have hA := F.row.memA hl
    have l1 := M.links_of_wall F.row.last
    rw [h.nx_pv hA, h.pv_pv hA] at l1
    obtain ⟨l1, l2⟩ := l1
    have h1 := (R.link_iff h hl).1 l1
    obtain ⟨n, hn⟩ : ∃ n, m - 1 = n + 1 := ⟨m - 2, by omega⟩
    refine B.end_one M.toBase (a := S.pv (ρ (m - 1))) (hQ h0 pv_mem_tri) F.row.last ?_ ?_ ?_
    · rw [h.nx_pv hA]
      refine B.out M.toBase (hQ h0 mem_tri_self) l1 (hU _ hl).1 ?_
      rw [hn, R.lk_succ h (by omega)]
      exact (hU n (by omega)).2
    · rw [h.pv_pv hA]
      exact F.opp_out M hl l2 (ht _ h0 (Or.inr rfl) l2)
    · rw [h.pv_pv hA]
      exact F.row.nx_ne M hl

end FanCut

/-! ## The places that count for `z` -/

open Classical in
/-- the places of the triangles that count for `z`: plain with the apex `z`, or with a loaded wall that starts or ends
at `z` -/
def heavy (S : Reg D V) (m : ℕ) (ρ : ℕ → D) : Finset ℕ :=
  (range m).filter fun l => S.Post (S.nx (ρ l)) ∨ 0 < S.dm (ρ l) ∨ 0 < S.dm (S.pv (ρ l))

theorem mem_heavy : l ∈ S.heavy m ρ ↔
    l < m ∧ (S.Post (S.nx (ρ l)) ∨ 0 < S.dm (ρ l) ∨ 0 < S.dm (S.pv (ρ l))) := by
  simp only [heavy, mem_filter, mem_range]

section heavy
variable (M : Min ν r S d k) (R : S.Row z m ρ)
include M R

/-- these triangles are the set `full z` -/
theorem Row.heavy_full : (S.heavy m ρ).biUnion (fun l => S.tri (ρ l)) = S.full z := by
  classical
  have h := M.glued
  ext x
  rw [mem_biUnion]
  unfold full
  rw [mem_filter]
  constructor
  · rintro ⟨l, hl, hx⟩
    obtain ⟨h1, h2⟩ := mem_heavy.1 hl
    exact ⟨h.tri_sub (R.memA h1) hx, ρ l, h.mem_tri_symm (R.memA h1) hx, R.org_eq h1, h2⟩
  · rintro ⟨hx, y, hy, hz, h2⟩
    obtain ⟨l, hl, rfl⟩ := R.index (h.tri_sub hx hy) hz
    exact ⟨l, mem_heavy.2 ⟨hl, h2⟩, h.mem_tri_symm hx hy⟩

/-- such a triangle has one wall: a wall without demand opposite `z`, or a loaded wall that starts or ends at `z` -/
theorem Row.heavy_cases (hl : l ∈ S.heavy m ρ) :
    (S.Post (S.nx (ρ l)) ∧ S.Link (ρ l) ∧ S.Link (S.pv (ρ l))) ∨
    (S.Wall (ρ l) ∧ S.dm (ρ l) = 1 ∧ S.Link (S.nx (ρ l)) ∧ S.Link (S.pv (ρ l))) ∨
    (S.Wall (S.pv (ρ l)) ∧ S.dm (S.pv (ρ l)) = 1 ∧ S.Link (S.nx (ρ l)) ∧ S.Link (ρ l)) := by
  have h := M.glued
  obtain ⟨h1, h2⟩ := mem_heavy.1 hl
  have hA := R.memA h1
  have wall : ∀ {x}, x ∈ S.A → 0 < S.dm x → S.Wall x ∧ S.dm x = 1 := fun hx h0 =>
    ⟨⟨hx, h.dmW _ hx h0⟩, by have := M.dm_le_one hx; omega⟩
  rcases h2 with h2 | h2 | h2
  · have h3 := M.links_of_wall h2.1
    rw [h.pv_nx hA] at h3
    exact Or.inl ⟨h2, h3.2, h3.1⟩
  · obtain ⟨h3, h4⟩ := wall hA h2
    exact Or.inr (Or.inl ⟨h3, h4, M.links_of_wall h3⟩)
  · obtain ⟨h3, h4⟩ := wall (h.pvA hA) h2
    have h5 := M.links_of_wall h3
    rw [h.nx_pv hA, h.pv_pv hA] at h5
    exact Or.inr (Or.inr ⟨h3, h4, h5.2, h5.1⟩)

omit R in
theorem Min.dm_link (hl : S.Link x) : S.dm x = 0 := by
  by_contra h0
  exact M.glued.dmW x hl.1 (Nat.pos_of_ne_zero h0) hl

/-- it counts like a plain triangle -/
theorem Row.heavy_six (F : S.FanCut z m ρ J t) (hl : l ∈ S.heavy m ρ) (ht : S.Link (S.nx (ρ l)) → S.lk (S.nx (ρ l)) ∉ t) :
    2 + 6 * (S.dm (ρ l) + S.dm (S.pv (ρ l)) : ℤ) + S.gain (S.taken ρ J t) (S.nx (ρ l)) = 6 := by
  have h1 := (mem_heavy.1 hl).1
  unfold gain
  rcases R.heavy_cases M hl with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩
  · rw [M.dm_link a2, M.dm_link a3, a1.2, ite_eq_right a1.1.2, ite_eq_right fun h => a1.1.2 h.1]
    norm_num
  · rw [M.dm_link a3, M.dm_link a4, a2, ite_eq_left a3, ite_eq_left ⟨a3, F.opp_out M h1 a3 (ht a3)⟩]
    norm_num
  · rw [M.dm_link a3, M.dm_link a4, a2, ite_eq_left a3, ite_eq_left ⟨a3, F.opp_out M h1 a3 (ht a3)⟩]
    norm_num

/-- the guard `z` serves it -/
theorem Row.heavy_ok (hl : l ∈ S.heavy m ρ) (hx : x ∈ S.tri (ρ l)) :
    0 < S.dm x → S.org x ∈ ({z} : Finset V) ∨ S.dst x ∈ ({z} : Finset V) := by
  have h1 := (mem_heavy.1 hl).1
  intro h0
  rw [mem_singleton, mem_singleton]
  rcases mem_tri.1 hx with e | e | e
  · exact Or.inl (by rw [e, R.org_eq h1])
  · exfalso
    rw [e] at h0
    rcases R.heavy_cases M hl with ⟨a1, -, -⟩ | ⟨-, -, a3, -⟩ | ⟨-, -, a3, -⟩
    · exact absurd a1.2 (by omega)
    · exact absurd (M.dm_link a3) (by omega)
    · exact absurd (M.dm_link a3) (by omega)
  · exact Or.inr (by rw [e, M.glued.dst_pv (R.memA h1), R.org_eq h1])

theorem Row.hit_z (hl : l < m) (hx : x ∈ S.tri (ρ l)) : S.Hit {z} x :=
  ⟨ρ l, M.glued.mem_tri_symm (R.memA hl) hx, mem_singleton.2 (R.org_eq hl)⟩

theorem Row.heavy_links (hl : l ∈ S.heavy m ρ) : ((S.tri (ρ l)).filter fun x => S.Link x).card ≤ 2 := by
  have h1 := R.memA (mem_heavy.1 hl).1
  have key : ∀ w ∈ S.tri (ρ l), ¬ S.Link w → ((S.tri (ρ l)).filter fun x => S.Link x).card ≤ 2 := by
    intro w hw hn
    refine (card_le_card (t := (S.tri (ρ l)).erase w) fun x hx => ?_).trans ?_
    · obtain ⟨h2, h3⟩ := mem_filter.1 hx
      exact mem_erase.2 ⟨fun e => hn (e ▸ h3), h2⟩
    · rw [card_erase_of_mem hw, M.glued.tri_card h1]
  rcases R.heavy_cases M hl with ⟨a1, -, -⟩ | ⟨a1, -⟩ | ⟨a1, -⟩
  · exact key _ nx_mem_tri a1.1.2
  · exact key _ mem_tri_self a1.2
  · exact key _ pv_mem_tri a1.2

omit M in
theorem Row.fan : S.FanCut z m ρ (S.heavy m ρ) ∅ :=
  ⟨R, fun _ hl => (mem_heavy.1 hl).1, ⟨empty_subset _, fun _ hx => absurd hx (notMem_empty _)⟩,
    fun _ hx => absurd hx (notMem_empty _)⟩

/-- **All triangles that count for `z` are taken out** -/
theorem Row.count (hne : (S.heavy m ρ).Nonempty) :
    S.Count d k (S.taken ρ (S.heavy m ρ) ∅) z (S.heavy m ρ).card ∅ := by
  have h := M.glued
  have F := R.fan
  have hQ : ∀ {x}, x ∈ S.taken ρ (S.heavy m ρ) ∅ → ∃ l ∈ S.heavy m ρ, x ∈ S.tri (ρ l) := fun hx =>
    (mem_taken.1 hx).resolve_right (notMem_empty _)
  obtain ⟨l, hl⟩ := hne
  refine ⟨⟨⟨ρ l, mem_taken.2 (Or.inl ⟨l, hl, mem_tri_self⟩)⟩, ρ 0, R.memA R.pos, Or.inr (Or.inl ?_)⟩,
    ⟨F.tset M, fun x hx => ?_, fun x hx => ?_, fun x hx h0 => ?_⟩, ⟨ρ 0, R.memA R.pos, R.org_eq R.pos⟩,
    F.val M ?_, ?_, fun x hx => absurd hx (notMem_empty x)⟩
  · rw [R.org_eq R.pos, ← R.heavy_full M, taken, union_empty]
  · obtain ⟨l, hl, h1⟩ := hQ hx
    exact Or.inl (R.hit_z M (mem_heavy.1 hl).1 h1)
  · obtain ⟨l, hl, h1⟩ := hQ hx
    exact R.heavy_ok M hl h1
  · exact absurd h0 (by rw [M.no_am x ((F.tset M).1 hx)]; omega)
  · rw [sum_empty, add_zero, sum_congr rfl fun l hl => R.heavy_six M F hl fun _ => notMem_empty _, sum_const,
      nsmul_eq_mul, mul_comm]
  · refine le_trans ?_ (Nat.le_succ _)
    have h1 : (S.taken ρ (S.heavy m ρ) ∅).filter (fun x => S.Link x) \ ∅ ⊆
        (S.heavy m ρ).biUnion fun l => (S.tri (ρ l)).filter fun x => S.Link x := by
      intro x hx
      obtain ⟨h2, h3⟩ := mem_filter.1 (mem_sdiff.1 hx).1
      obtain ⟨l, hl, h4⟩ := hQ h2
      exact mem_biUnion.2 ⟨l, hl, mem_filter.2 ⟨h4, h3⟩⟩
    have h2 := (card_le_card h1).trans (card_biUnion_le_card_mul _ _ 2 fun l hl => R.heavy_links M hl)
    omega

end heavy

/-! ## The components -/

/-- **`Windows` follows from the count**, if no loaded wall ends at `z` and every component has at least two links at `z`
to the triangles at the places `I` -/
theorem Min.windows (M : Min ν r S d k) (C : S.Cut z m ρ I t) (B : S.Count d k (S.taken ρ I t) z I.card U)
    (h0 : S.dm (ρ 0) = 0) (h1 : S.dm (S.pv (ρ (m - 1))) = 0)
    (two : ∀ x ∈ S.wind ρ I t, 2 ≤ ((brd m I).filter fun p => ρ p.2 ∈ S.lobe ρ I t x).card) :
    S.Windows m ρ I t := by
  classical
  have h := M.glued
  have tY : S.TSet (S.wind ρ I t) := C.tset_wind M
  have hP : ∀ i, i ∈ range m \ I ↔ i < m ∧ i ∉ I := fun i => by rw [mem_sdiff, mem_range]
  -- the components are the ones of the places
  have cnt : I.card ≤ ((range m \ I).image fun l => S.lobe ρ I t (ρ l)).card := by
    have h2 : (S.comps (S.wind ρ I t)).card = I.card := B.card M.toBase
    rw [← h2]
    refine card_le_card fun K hK => ?_
    obtain ⟨x, hx, rfl⟩ := mem_comps.1 hK
    obtain ⟨p, hp⟩ := card_pos.1 (lt_of_lt_of_le Nat.two_pos (two x hx))
    obtain ⟨h3, h4⟩ := mem_filter.1 hp
    obtain ⟨_, h5, h6, _⟩ := mem_brd.1 (show (p.1, p.2) ∈ brd m I from h3)
    exact mem_image.2 ⟨p.2, (hP _).2 ⟨h5, h6⟩, C.lobe_eq M hx h4⟩
  have adj : ∀ i, i ∉ I → i + 1 ∉ I → i + 1 < m →
      S.lobe ρ I t (ρ i) = S.lobe ρ I t (ρ (i + 1)) := fun i h1 h2 h3 => C.lobe_succ M h3 h1 h2
  obtain ⟨p1, p2, p3, p4⟩ := posts (m := m) (I := I) (fun i => S.lobe ρ I t (ρ i)) adj
    (by
      intro i hi hiI
      have h1 := C.rho_wind M hi hiI
      refine (two _ h1).trans (card_le_card fun p hp => ?_)
      obtain ⟨h2, h3⟩ := mem_filter.1 hp
      obtain ⟨_, h4, h5, _⟩ := mem_brd.1 (show (p.1, p.2) ∈ brd m I from h2)
      exact mem_filter.2 ⟨h2, (C.mem_lobe_iff M h1 (C.rho_wind M h4 h5)).1 h3⟩)
    cnt
  have hsucc : ∀ i ∈ I, i + 1 < m ∧ i + 1 ∉ I := fun i hi => ⟨(p2 i hi).2.1, (p2 i hi).2.2.1⟩
  have hwin : ∀ i ∈ I, ρ (i + 1) ∈ S.wind ρ I t := fun i hi =>
    C.rho_wind M (hsucc i hi).1 (hsucc i hi).2
  refine ⟨fun x hx => ?_, p2, fun i j l hn hl hlI => ?_, fun i j hn => (p3 i j hn).1,
    fun i j hn x hx => ?_, fun i hi j hj e => posts_inj (cl := fun i => S.lobe ρ I t (ρ i)) p2 p3 hi hj e,
    fun x hx => ?_, fun i hi => ?_⟩
  · -- the demands
    obtain ⟨l, hl, hxl⟩ := Reg.mem_band.1 hx
    have hA := h.tri_sub (C.row.memA hl) hxl
    split_ifs with hw
    · obtain ⟨-, -, -, -, h2⟩ := Reg.mem_wsh.1 hw
      have := M.dm_le_one hA
      omega
    · by_contra h2
      have h3 : 0 < S.dm x := Nat.pos_of_ne_zero h2
      have h4 : S.Wall x := ⟨hA, h.dmW x hA h3⟩
      rcases mem_tri.1 hxl with e | e | e
      · have h5 := (C.row.wall_iff h hl).1 (e ▸ h4)
        rw [e, h5] at h2
        exact h2 h0
      · exact hw (Reg.mem_wsh.2 ⟨l, hl, e, h4, h3⟩)
      · have h5 := (C.row.wall_pv_iff hl).1 (e ▸ h4)
        rw [e, h5] at h2
        exact h2 h1
  · rw [C.mem_lobe_iff M (hwin i hn.1) (C.rho_wind M hl hlI)]
    exact posts_window adj p2 p3 hn hl hlI
  · rcases C.lobe_exit M (hwin i hn.1) hx with h1 | ⟨a, b, h1, h2, h3⟩
    · exact Or.inl h1
    · refine Or.inr ?_
      have h4 := mem_brd.1 h1
      have h5 := (p3 i j hn).2 a b h1
        ((C.mem_lobe_iff M (hwin i hn.1) (C.rho_wind M h4.2.1 h4.2.2.1)).1 h3)
      have h6 := p2 j hn.2.1
      rw [Prod.mk.injEq, Prod.mk.injEq] at h5
      rcases h5 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl (by rw [h2, Reg.gate, ite_eq_left rfl])
      · exact Or.inr (by rw [h2, Reg.gate, ite_eq_right (by omega)])
  · obtain ⟨p, hp⟩ := card_pos.1 (lt_of_lt_of_le Nat.two_pos (two x hx))
    obtain ⟨h2, h3⟩ := mem_filter.1 hp
    obtain ⟨_, h4, h5, _⟩ := mem_brd.1 (show (p.1, p.2) ∈ brd m I from h2)
    obtain ⟨i, hi, h6⟩ := p4 p.2 h4 h5
    have h6 : S.lobe ρ I t (ρ p.2) = S.lobe ρ I t (ρ (i + 1)) := h6
    exact ⟨i, hi, h6 ▸ (C.lobe_eq M hx h3).symm ▸ Reg.Cut.lobe_self hx⟩
  · rw [C.row.org_eq C.row.pos]
    exact ⟨_, B.dvd M.toBase (mem_comps.2 ⟨ρ (i + 1), hwin i hi, rfl⟩)⟩

end Reg
end Corners
