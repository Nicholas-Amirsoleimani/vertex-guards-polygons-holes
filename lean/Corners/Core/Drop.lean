module

public import Corners.Core.Chain

/-! # One plain triangle is taken out

Lemma 4.7. If a plain triangle `t` is taken out, no vertex has to become a guard, as long as the
neighbors of `t` see to it that `t` is hit. Then this is a cut step that is right and cheap. So if no
reduction applies, certain neighbors of `t` are junctions and not the root (`Base.T1`, `Base.T2`). -/

@[expose] public section

noncomputable section

namespace Corners
namespace Reg

open Finset

variable {D V : Type} [DecidableEq D] {S T : Reg D V} {r : Rule V} {d c : D} {k ν : ℕ} {x y : D}
  {K : Finset D} {G : Finset V}

/-- A plain triangle, given by its wall `c : a → b`: this wall carries no demand, and `nx c : b → z`
and `pv c : z → a` are links. The vertex `z` is its apex. -/
def WT (S : Reg D V) (c : D) : Prop := S.Post c ∧ S.Link (S.nx c) ∧ S.Link (S.pv c)
/-- a junction: a triangle with three links -/
def Jn (S : Reg D V) (x : D) : Prop := ∀ y ∈ S.tri x, S.Link y

theorem not_jn : ¬ S.Jn x ↔ ∃ y ∈ S.tri x, ¬ S.Link y := by
  unfold Jn
  push Not
  rfl

/-- the sides of a plain triangle carry no demands -/
theorem WT.dm (hc : S.WT c) (h : S.Glued) (hx : x ∈ S.tri c) : S.dm x = 0 := by
  obtain ⟨⟨⟨hcA, _⟩, hc0⟩, hc1, hc2⟩ := hc
  rcases mem_tri.1 hx with e | e | e
  · rw [e, hc0]
  · by_contra hne
    exact h.dmW x (h.tri_sub hcA hx) (Nat.pos_of_ne_zero hne) (e ▸ hc1)
  · by_contra hne
    exact h.dmW x (h.tri_sub hcA hx) (Nat.pos_of_ne_zero hne) (e ▸ hc2)

/-- a plain triangle alone has weight 3, and it has two links to the rest -/
theorem Min.wt_val (M : Min ν r S d k) (hc : S.WT c) :
    (S.res (S.tri c)).val6 = 12 ∧ S.exits (S.tri c) = {S.nx c, S.pv c} := by
  classical
  have h := M.glued
  obtain ⟨ln, o, hP⟩ := M.ok
  have hc' := hc
  obtain ⟨⟨⟨hcA, hcW⟩, hc0⟩, hc1, hc2⟩ := hc
  have hK := h.tset_tri hcA
  have o1 : S.lk (S.nx c) ∉ S.tri c := hP.lk_not_mem_tri' hcA nx_mem_tri hc1
  have o2 : S.lk (S.pv c) ∉ S.tri c := hP.lk_not_mem_tri' hcA pv_mem_tri hc2
  have e1 : S.exits (S.tri c) = {S.nx c, S.pv c} := by
    ext x
    rw [mem_exits, mem_insert, mem_singleton]
    constructor
    · rintro ⟨a1, a2, _⟩
      rcases mem_tri.1 a1 with e | e | e
      · exact (hcW (e ▸ a2)).elim
      · exact Or.inl e
      · exact Or.inr e
    · rintro (e | e)
      · exact e ▸ ⟨nx_mem_tri, hc1, o1⟩
      · exact e ▸ ⟨pv_mem_tri, hc2, o2⟩
  refine ⟨?_, e1⟩
  have e2 : (S.exits (S.tri c)).card = 2 := by rw [e1, card_pair (h.nx_ne_pv hcA)]
  have a1 := val6_res hK.1
  have a2 : S.W ∩ S.tri c = {c} := by
    ext x
    rw [mem_inter, mem_W, mem_singleton]
    constructor
    · rintro ⟨b1, b2⟩
      rcases mem_tri.1 b2 with e | e | e
      · exact e
      · exact (b1.2 (e ▸ hc1)).elim
      · exact (b1.2 (e ▸ hc2)).elim
    · rintro rfl
      exact ⟨⟨hcA, hcW⟩, mem_tri_self⟩
  have a3 : ∑ x ∈ S.tri c, S.dm x = 0 := sum_eq_zero fun x hx => hc'.dm h hx
  have a4 : ∑ x ∈ S.tri c, S.am x = 0 := sum_eq_zero fun x hx => M.no_am x (hK.1 hx)
  rw [a1, a2, a3, a4, e2, h.tri_card hcA, card_singleton]

/-- a triangle behind a link of `K` that is no junction is a leaf of the rest -/
theorem TSet.leaf_out (h : S.Glued) (tK : S.TSet K) (hx : x ∈ K) (hl : S.Link x) (ho : S.lk x ∉ K)
    (hn : ¬ S.Jn (S.lk x)) : (S.res (S.A \ K)).Leaf (S.lk x) := by
  classical
  have hY : S.TSet (S.A \ K) := tK.compl h
  obtain ⟨y, hy, hyl⟩ := not_jn.1 hn
  refine ⟨mem_sdiff.2 ⟨hl.2.1, ho⟩, ?_⟩
  have h4 : ((S.tri (S.lk x)).filter fun y => (S.res (S.A \ K)).Link y) ⊆
      ((S.tri (S.lk x)).erase y).erase (S.lk x) := by
    intro w hw
    obtain ⟨h5, h6⟩ := mem_filter.1 hw
    obtain ⟨_, h7, h8⟩ := (link_res hY.1).1 h6
    refine mem_erase.2 ⟨fun e => ?_, mem_erase.2 ⟨fun e => hyl (e ▸ h7), h5⟩⟩
    rw [e, h.lk2 x hl.1] at h8
    exact (mem_sdiff.1 h8).2 hx
  refine (card_le_card h4).trans ?_
  have h5 : S.lk x ∈ (S.tri (S.lk x)).erase y :=
    mem_erase.2 ⟨fun e => hyl (e ▸ hl.symm h), mem_tri_self⟩
  rw [card_erase_of_mem h5, card_erase_of_mem hy, h.tri_card hl.2.1]

/-- **A neighbor of a plain triangle that is no junction, or is the root, is certainly hit** if the plain triangle
is taken out: it is the root or a leaf of the rest -/
theorem Base.sure_out (M : S.Base d k) (hc : S.WT c) (hx : x ∈ S.tri c) (hl : S.Link x)
    (hn : ¬ (S.Jn (S.lk x) ∧ d ∉ S.tri (S.lk x))) : S.Sure d (S.tri c) (∅ : Finset V) (S.lk x) := by
  have h := M.glued
  obtain ⟨ln, o, hP⟩ := M.ok
  have hcA := hc.1.1.1
  have ho := hP.lk_not_mem_tri' hcA hx hl
  refine Or.inr ⟨mem_sdiff.2 ⟨hl.2.1, ho⟩, ?_⟩
  by_cases hd' : d ∈ S.tri (S.lk x)
  · exact Or.inl hd'
  · exact Or.inr ((h.tset_tri hcA).leaf_out h hx hl ho fun h2 => hn ⟨h2, hd'⟩)

/-- **A plain triangle that is not the root is not supported** by triangles that are certainly hit if it is taken
out: otherwise this step costs nothing -/
theorem Base.no_drop (M : S.Base d k) (hc : S.WT c) (hd : d ∉ S.tri c)
    (hs : (∃ y ∈ S.tri c, S.Flp y ∧ S.Sure d (S.tri c) (∅ : Finset V) (S.lk y)) ∨
      ∃ y ∈ S.tri c, S.Mk y ∧ S.Mk (S.rot y) ∧ S.Sure d (S.tri c) (∅ : Finset V) (S.lk y) ∧
        S.Sure d (S.tri c) (∅ : Finset V) (S.rot y)) : False := by
  have h := M.glued
  have hcA := hc.1.1.1
  obtain ⟨tY, hYc, _, _, hv⟩ := M.rest hc.1.1
  refine M.no_cut (Q := S.tri c) (A := ∅) ⟨⟨c, mem_tri_self⟩, c, hcA, Or.inl rfl⟩ (by simp)
    (fun a ha => absurd ha (notMem_empty a))
    ⟨h.tset_tri hcA, fun x hx => Or.inr ⟨?_, M.no_leaf x, ?_⟩, fun x hx h0 => ?_, fun x hx h0 => ?_⟩ ?_
  · rwa [h.tri_eq hcA hx]
  · rwa [h.tri_eq hcA hx]
  · rw [hc.dm h hx] at h0
    exact absurd h0 (Nat.lt_irrefl 0)
  · rw [M.no_am x (h.tri_sub hcA hx)] at h0
    exact absurd h0 (Nat.lt_irrefl 0)
  · unfold Cheap share
    rw [comps_eq_self h tY hYc, sum_singleton, sum_singleton, cops_empty, card_empty]
    omega

/-- **Lemma 4.7(a).** The triangle behind a flippable link of a plain triangle is a
junction and not the root. -/
theorem Base.T1 (M : S.Base d k) (hc : S.WT c) (hd : d ∉ S.tri c) (hx : x ∈ S.tri c)
    (hf : S.Flp x) : S.Jn (S.lk x) ∧ d ∉ S.tri (S.lk x) := by
  by_contra hn
  exact M.no_drop hc hd (Or.inl ⟨x, hx, hf, M.sure_out hc hx hf.1 hn⟩)

/-- **Lemma 4.7(b).** If both links of a plain triangle are reflex at its apex, one of
the two triangles behind them is a junction and not the root. -/
theorem Base.T2 (M : S.Base d k) (hc : S.WT c) (hd : d ∉ S.tri c) (m1 : S.Mk (S.pv c))
    (m2 : S.Mk (S.lk (S.nx c))) :
    (S.Jn (S.lk (S.pv c)) ∧ d ∉ S.tri (S.lk (S.pv c))) ∨
      (S.Jn (S.lk (S.nx c)) ∧ d ∉ S.tri (S.lk (S.nx c))) := by
  by_contra hn
  rw [not_or] at hn
  have e : S.rot (S.pv c) = S.lk (S.nx c) := by
    show S.lk (S.pv (S.pv c)) = _
    rw [M.glued.pv_pv hc.1.1.1]
  exact M.no_drop hc hd (Or.inr ⟨S.pv c, pv_mem_tri, m1, e ▸ m2, M.sure_out hc pv_mem_tri hc.2.2 hn.1,
    e ▸ M.sure_out hc nx_mem_tri hc.2.1 hn.2⟩)

end Reg
end Corners
