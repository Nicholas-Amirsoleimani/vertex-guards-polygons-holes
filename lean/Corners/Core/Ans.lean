module

public import Corners.Core.K
public import Corners.Core.Mirror
public import Corners.Core.PieceB

/-! # Answers

`S.Got r d G`: the set `G` is good for the root `d` after some allowed flips. `S.Ans r d G`: moreover `G` is small
enough for the weight of `S`. The steps of the program are proved right in this form, with the sets themselves
(`Sound.lean`).

**The count.** The names of `S` need not be exact: two copies of a vertex, with different fans, can have the same
name. If both carry a demand, the weight pays for both, but `G` contains the name only once. So `S.cost G` counts a
demanded vertex once for every demand. This is what an answer in exact names gives (`Ans.push`), it is at least
`G.card` (`card_le_cost`), and for exact names and a good set it is equal to `G.card` (`cost_le_card`). -/

@[expose] public section

noncomputable section

namespace Corners
namespace Reg

section Defs
variable {D V : Type} [DecidableEq D]

/-- `G` is good after some allowed flips -/
def Got (S : Reg D V) (r : Rule V) (d : D) (G : Finset V) : Prop :=
  ∃ T : Reg D V, Reach r d S T ∧ T.Good G d

/-- the darts with a demand at their start -/
def ams (S : Reg D V) : Finset D := S.A.filter fun x => 0 < S.am x

open Classical in
/-- the vertices of `G` without a demand -/
def loose (S : Reg D V) (G : Finset V) : Finset V := G.filter fun v => ¬ ∃ x ∈ S.ams, S.org x = v

/-- the number of vertices of `G`, where a vertex with demands counts once for every dart with a demand -/
def cost (S : Reg D V) (G : Finset V) : ℕ := (S.loose G).card + S.ams.card

/-- **An answer** for `S` with the root `d`: good after some allowed flips, and small enough -/
def Ans (S : Reg D V) (r : Rule V) (d : D) (G : Finset V) : Prop :=
  18 * S.cost G ≤ S.val6 + 6 ∧ S.Got r d G

end Defs

section Basic
variable {D V : Type} [DecidableEq D] {S T P Q : Reg D V} {r : Rule V} {d e x : D} {k m : ℕ}
  {u v : D → ℕ} {G G' : Finset V}

theorem mem_ams : x ∈ S.ams ↔ x ∈ S.A ∧ 0 < S.am x := by
  unfold ams
  rw [Finset.mem_filter]

theorem mem_loose {a : V} : a ∈ S.loose G ↔ a ∈ G ∧ ∀ x ∈ S.ams, S.org x ≠ a := by
  classical
  unfold loose
  rw [Finset.mem_filter]
  push Not
  rfl

theorem card_le_cost (S : Reg D V) (G : Finset V) : G.card ≤ S.cost G := by
  classical
  have h1 := Finset.card_filter_add_card_filter_not (s := G) fun v => ∃ x ∈ S.ams, S.org x = v
  have h2 : (G.filter fun v => ∃ x ∈ S.ams, S.org x = v).card ≤ S.ams.card := by
    refine le_trans (Finset.card_le_card fun v hv => ?_) (Finset.card_image_le (f := S.org))
    exact Finset.mem_image.2 (Finset.mem_filter.1 hv).2
  unfold cost loose
  omega

theorem cost_le_card (hg : S.Glued) (hE : S.Exact) (h : S.Good G d) : S.cost G ≤ G.card := by
  classical
  have h1 := Finset.card_filter_add_card_filter_not (s := G) fun v => ∃ x ∈ S.ams, S.org x = v
  have h2 : S.ams.card ≤ (G.filter fun v => ∃ x ∈ S.ams, S.org x = v).card := by
    refine Finset.card_le_card_of_injOn S.org (fun x hx => ?_) fun x hx y hy e => ?_
    · have hx' : x ∈ S.ams := hx
      obtain ⟨a1, a2⟩ := mem_ams.1 hx'
      exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨(h.2 x a1).2.2.2 a2, x, hx', rfl⟩)
    · obtain ⟨a1, a2⟩ := mem_ams.1 (Finset.mem_coe.1 hx)
      obtain ⟨b1, b2⟩ := mem_ams.1 (Finset.mem_coe.1 hy)
      exact hE x y ⟨a1, hg.amW x a1 a2⟩ ⟨b1, hg.amW y b1 b2⟩ e
  unfold cost loose
  omega

/-- the count depends only on the names of the darts with a demand -/
theorem cost_congr (h1 : T.ams = S.ams) (h2 : ∀ x ∈ S.ams, T.org x = S.org x) :
    T.cost G = S.cost G := by
  have e : T.loose G = S.loose G := by
    ext v
    rw [mem_loose, mem_loose, h1]
    exact and_congr_right fun _ => forall₂_congr fun x hx => by rw [h2 x hx]
  unfold cost
  rw [h1, e]

/-! ## Flips, demands, twins, the mirror image -/

theorem Got.of_reach (h : Reach r d S T) (k : T.Got r d G) : S.Got r d G := by
  obtain ⟨R, h3, h4⟩ := k
  exact ⟨R, h.trans h3, h4⟩

theorem Got.less (h : (S.more u v).Got r d G) : S.Got r d G := by
  obtain ⟨T', h1, h3⟩ := h
  obtain ⟨T, k1, k2⟩ := Reach.less h1
  rw [k2] at h3
  exact ⟨T, k1, Good.less h3⟩

theorem Got.twin (H : Twin P Q) (hd : d ∈ P.A) (h : P.Got r d G) : Q.Got r d G := by
  obtain ⟨P', h1, h3⟩ := h
  obtain ⟨Q', q1, q2⟩ := H.reach h1
  exact ⟨Q', q1, q2.good_imp (by rw [h1.A]; exact hd) h3⟩

theorem Got.of_mir (hO : S.OK) (ha : ∀ x ∈ S.A, S.am x = 0) (hd : d ∈ S.A)
    (h : S.mir.Got r.mir d G) : S.Got r d G := by
  obtain ⟨ln, o, hP⟩ := hO
  obtain ⟨T, h1, h2⟩ := h
  obtain ⟨h3, h4⟩ := good_of_mir hP ha hd h1 h2
  exact ⟨T.mir, h3, h4⟩

/-- the demands are satisfied, with the names before the flips -/
theorem Got.wish (hO : S.OK) (h : S.Got r d G) (hx : x ∈ S.A) (h0 : 0 < S.dm x) :
    S.org x ∈ G ∨ S.dst x ∈ G := by
  obtain ⟨T, h1, h2⟩ := h
  obtain ⟨w1, w2⟩ := h1.walls hO ⟨hx, hO.glued.dmW x hx h0⟩
  have h3 := (h2.2 x (by rw [h1.A]; exact hx)).2.2.1 (by rw [h1.dm]; exact h0)
  rwa [w1, w2] at h3

theorem Got.pin (hO : S.OK) (h : S.Got r d G) (hx : x ∈ S.A) (h0 : 0 < S.am x) : S.org x ∈ G := by
  obtain ⟨T, h1, h2⟩ := h
  obtain ⟨w1, _⟩ := h1.walls hO ⟨hx, hO.glued.amW x hx h0⟩
  have h3 := (h2.2 x (by rw [h1.A]; exact hx)).2.2.2 (by rw [h1.am]; exact h0)
  rwa [w1] at h3

theorem Ans.got (h : S.Ans r d G) : S.Got r d G := h.2

theorem Ans.card (h : S.Ans r d G) : 18 * G.card ≤ S.val6 + 6 := by
  have h1 := S.card_le_cost G
  have h2 := h.1
  omega

theorem Ans.card_le (h : S.Ans r d G) (hk : S.val6 ≤ 18 * k + 6) : G.card ≤ k := by
  have := h.card
  omega

/-- with exact names the count is the number of vertices -/
theorem Got.ans (hO : S.OK) (hE : S.Exact) (h : S.Got r d G) (hc : 18 * G.card ≤ S.val6 + 6) :
    S.Ans r d G := by
  classical
  refine ⟨?_, h⟩
  obtain ⟨T, h1, h2⟩ := h
  have hT := h1.ok hO
  have h3 := cost_le_card hT.glued (h1.exact hO hE) h2
  have h4 : T.cost G = S.cost G := by
    have e : T.ams = S.ams := by
      ext x
      rw [mem_ams, mem_ams, h1.A, h1.am]
    refine cost_congr e fun x hx => ?_
    obtain ⟨a1, a2⟩ := mem_ams.1 hx
    exact (h1.walls hO ⟨a1, hO.glued.amW x a1 a2⟩).1
  omega

theorem Ans.of_reach (hO : S.OK) (hE : S.Exact) (h : Reach r d S T) (k : T.Ans r d G) :
    S.Ans r d G := by
  refine (Got.of_reach h k.2).ans hO hE ?_
  rw [← h.val6]
  exact k.card

theorem Ans.of_mir (hO : S.OK) (hE : S.Exact) (ha : ∀ x ∈ S.A, S.am x = 0) (hd : d ∈ S.A)
    (h : S.mir.Ans r.mir d G) : S.Ans r d G := by
  refine (Got.of_mir hO ha hd h.2).ans hO hE ?_
  rw [← val6_mir hO.glued]
  exact h.card

theorem Ans.twin (H : Twin P Q) (hd : d ∈ P.A) (h : P.Ans r d G) : Q.Ans r d G := by
  classical
  have h1 : Q.ams = P.ams := by
    ext x
    rw [mem_ams, mem_ams, H.A]
    exact and_congr_right fun hx => by rw [H.same.am x hx]
  have h2 : Q.cost G = P.cost G := cost_congr h1 fun x hx => H.same.org x (mem_ams.1 hx).1
  have h3 : Q.W = P.W := by
    ext x
    rw [mem_W, mem_W]
    exact ⟨fun ⟨a, b⟩ => ⟨H.A ▸ a, fun c => b (H.link_imp c)⟩,
      fun ⟨a, b⟩ => ⟨H.A.symm ▸ a, fun c => b (H.symm.link_imp c)⟩⟩
  have h4 : Q.val6 = P.val6 := by
    unfold val6
    rw [h3, H.A, Finset.sum_congr rfl H.same.dm, Finset.sum_congr rfl H.same.am]
  refine ⟨?_, h.2.twin H hd⟩
  rw [h2, h4]
  exact h.1

/-- at most two demands on walls are forgotten, and `val6` was `18 k + 6` with them -/
theorem Ans.less (hs : ∑ x ∈ S.A, u x ≤ 2) (hv : (S.more u fun _ => 0).val6 = 18 * k + 6)
    (h : (S.more u fun _ => 0).Ans r d G) : S.Ans r d G := by
  classical
  refine ⟨?_, h.2.less⟩
  have h1 := h.1
  have h2 : (S.more u fun _ => 0).cost G = S.cost G := cost_congr rfl fun _ _ => rfl
  have h3 := val6_more S u fun _ => 0
  rw [Finset.sum_const_zero] at h3
  omega

end Basic

/-! ## New names -/
section Names
variable {D U V : Type} [DecidableEq D] {S : Reg D U} {q : U → V} {r : Rule V} {d : D}
  {G : Finset U} {G' : Finset V}

theorem Got.push (h : S.Got (r.comap q) d G) (hG : ∀ a ∈ G, q a ∈ G') : (S.push q).Got r d G' := by
  obtain ⟨T, h1, h2⟩ := h
  exact ⟨T.push q, reach_push h1, Good.push hG h2⟩

/-- **An answer in finer names is an answer**: `q` leads back -/
theorem Ans.push [DecidableEq V] (h : S.Ans (r.comap q) d G) : (S.push q).Ans r d (G.image q) := by
  classical
  refine ⟨le_trans (Nat.mul_le_mul_left 18 ?_) h.1,
    h.2.push fun a ha => Finset.mem_image_of_mem q ha⟩
  refine Nat.add_le_add_right ?_ _
  refine le_trans (Finset.card_le_card fun v hv => ?_) (Finset.card_image_le (f := q))
  obtain ⟨h1, h2⟩ := mem_loose.1 hv
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h1
  exact Finset.mem_image_of_mem q (mem_loose.2 ⟨ha, fun x hx e => h2 x hx (congrArg q e)⟩)

variable {R : Reg D V}

/-- **Every complex has exact names**, one for every fan: the wall where the fan begins. `S.org` leads back -/
theorem OK.names (h : R.OK) : ∃ S : Reg D D, S.OK ∧ S.Exact ∧ S.A = R.A ∧ S.val6 = R.val6 ∧
    S.push R.org = R := by
  obtain ⟨ln, o, hP⟩ := h
  obtain ⟨p, h1, h2⟩ := hP.exists_names
  have hg : R.Glued := hP.toGlued
  have hp : ∀ z, R.Link z → p (R.lk z) = p (R.nx z) := by
    intro z hz
    have l2 : R.Link (R.lk z) := hz.symm hg
    have e : R.back (R.lk z) = R.nx z := congrArg R.nx (hg.lk2 z hz.1)
    have r1 : R.Run (R.lk z) (p (R.lk z)) := h2 (R.lk z) l2.1
    have r2 : R.Run (R.nx z) (p (R.nx z)) := h2 (R.nx z) (hg.nxA z hz.1)
    rw [← e] at r2
    have r3 : R.Run (R.lk z) (p (R.back (R.lk z))) := Run.of_back l2 r2
    rw [e] at r3
    exact r1.unique r3
  have hw : ∀ z, R.Wall z → p z = z := fun z hz => (h2 z hz.1).unique (Run.wall hz)
  refine ⟨R.ren p, ⟨ln ∘ R.org, o, Piece.ren (q := R.org) hP (fun z _ => h1 z) hp⟩, ?_, rfl,
    ren_val6 R p, Reg.ext rfl rfl rfl (funext h1) rfl rfl rfl⟩
  intro a b ha hb hab
  exact (hw a ha).symm.trans (Eq.trans hab (hw b hb))

end Names

/-! ## What flips elsewhere do not change -/
section Keep
variable {D V : Type} [DecidableEq D] {S T : Reg D V} {r : Rule V} {d x y z w : D} {B C K : Finset D}
  {u₁ v₁ : D → ℕ} {G : Finset V}

theorem Same.three (h : Same K S T) (hK : S.TSet K) (hx : x ∈ K) :
    T.nx x = S.nx x ∧ T.pv x = S.pv x ∧ T.tri x = S.tri x :=
  ⟨h.nx x hx, h.pv hK.2 hx, h.tri hK.2 hx⟩

theorem Same.hit (h : Same K S T) (hK : S.TSet K) (hx : x ∈ K) (hG : S.Hit G x) : T.Hit G x := by
  obtain ⟨y, hy, hyG⟩ := hG
  refine ⟨y, (h.tri hK.2 hx).symm ▸ hy, ?_⟩
  rwa [h.org y (hK.tri_sub hx hy)]

/-- whether a link is reflex at an end depends only on its two triangles -/
theorem Mk.same {K : Finset D} (hs : Same K S T) (hA : T.A = S.A) (hx : S.Link x) (h1 : x ∈ K)
    (h2 : S.lk x ∈ K) (h3 : S.nx (S.lk x) ∈ K) : T.Mk x ↔ S.Mk x := by
  have e4 : T.Link x ↔ S.Link x := by unfold Link; rw [hA, hs.lk x h1]
  unfold Mk
  rw [e4, hs.lk x h1, hs.nx _ h2, hs.ang _ h3, hs.ang x h1]

theorem Leans.turn (h : S.Glued) (hz : z ∈ S.A) (hw : w ∈ S.tri z) (hl : S.Leans G z) :
    S.Leans G w := by
  unfold Leans at hl ⊢
  rwa [h.tri_eq hz hw]

theorem Hit.turn (h : S.Glued) (hz : z ∈ S.A) (hw : w ∈ S.tri z) (hl : S.Hit G z) :
    S.Hit G w := by
  unfold Hit at hl ⊢
  rwa [h.tri_eq hz hw]

theorem Same.of_part (hr : Reach r d S T)
    (h : Same C ((S.res B).more u₁ v₁) ((T.res B).more u₁ v₁)) : Same C S T :=
  ⟨h.nx, h.lk, h.org, h.ang, fun z _ => by rw [hr.dm], fun z _ => by rw [hr.am]⟩

end Keep

end Reg
end Corners
