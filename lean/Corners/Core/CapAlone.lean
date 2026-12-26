module

public import Corners.Core.CapSolve

/-! # The replacement when `p` is a guard

Lemma 10.2. Suppose that an answer `G₁` for `X` contains `p`. Let `E` be the set of the triangles behind `x` and `y`
(`capE`); if `X` is an A, the plain triangle `t` of the reflex pair also belongs to `E`. The first two have the vertex
`p`, so they are hit, and `t` is hit or supported. So `E` can be taken out (`PCut`), and the triangles outside `X` and
`E`, if there are any, form one complex. An answer `G₂` for it, together with `G₁`, is an answer for `S`
(`Side.sound_p`); the smaller weight of `X` pays for it. -/

@[expose] public section

noncomputable section

namespace Corners
namespace Reg

variable {D V : Type} [DecidableEq D] {r : Rule V} {S T U W T₀ : Reg D V} {d e x y o z w q c : D}
  {k j : ℕ} {X B C E : Finset D} {κ : Gate D} {a b v : V} {G G₀ G₁ G₂ : Finset V}

/-- two different triangles have no common dart -/
theorem Glued.tri_disj (h : S.Glued) (hx : x ∈ S.A) (hy : y ∈ S.A) (hxy : y ∉ S.tri x) :
    Disjoint (S.tri x) (S.tri y) := by
  refine Finset.disjoint_left.2 fun z h1 h2 => hxy ?_
  rw [← h.tri_eq hx h1, h.tri_eq hy h2]
  exact Reg.mem_tri_self

/-- the triangle of a dart outside a set of triangles lies outside this set -/
theorem TSet.tri_disj (h : S.Glued) (hX : S.TSet X) (hz : z ∈ S.A) (hzX : z ∉ X) :
    Disjoint X (S.tri z) := by
  refine Finset.disjoint_left.2 fun w h1 h2 => hzX ?_
  exact hX.tri_sub h1 (h.mem_tri_symm hz h2)

open Classical in
/-- the triangles that are taken out if `p` is a guard: the ones behind `x` and `y`. If the second one is a junction,
also the plain triangle of the reflex pair at this junction -/
def capE (S : Reg D V) (x y : D) : Finset D :=
  (S.tri (S.lk x) ∪ S.tri (S.lk y)) ∪ if S.Jn (S.lk y) then S.tri (S.lk (S.nx (S.lk y))) else ∅

/-- `E` can be taken out together with `X` if `p` is a guard, and it is heavy enough -/
structure PCut (S : Reg D V) (d : D) (X E : Finset D) (p : V) : Prop where
  dis : Disjoint X E
  cut : S.CutOK d E {p}
  dm : ∀ z ∈ E, S.dm z = 0
  ex : (S.exits (X ∪ E)).card ≤ 3
  val : 3 * (S.exits (X ∪ E)).card + 6 ≤ E.card + 3 * (S.W ∩ E).card

section Alone
variable (H : S.Side d X x y κ) (M : Min 0 r S d k)
include H M

/-- the triangle behind `x`: it has a wall and two links and no demand, and it has the vertex `p` -/
theorem Side.behind_x_part : S.lk x ∈ S.A ∧ S.Wall (S.pv (S.lk x)) ∧ S.Link (S.lk x) ∧
    S.Link (S.nx (S.lk x)) ∧ (∀ z ∈ S.tri (S.lk x), S.dm z = 0) ∧
    (S.org x ∈ G → S.Hit G (S.lk x)) := by
  have h := M.glued
  have hl := H.x_mem.2.1.symm h
  have hA := hl.1
  have hg := H.gx
  refine ⟨hA, hg.1.1, hl, ?_, fun z hz => ?_, fun hp => ⟨_, Reg.nx_mem_tri, ?_⟩⟩
  · have := hg.2.2
    rwa [h.pv_pv hA] at this
  · refine hg.dm h ?_
    rwa [h.tri_pv hA]
  · have h1 : S.dst (S.lk x) = S.org x := h.dst_lk H.x_mem.2.1
    show S.dst (S.lk x) ∈ G
    rwa [h1]

/-- the triangle behind `y` has the vertex `p` -/
theorem Side.behind_y : S.lk y ∈ S.A ∧ S.Link (S.lk y) ∧ S.org (S.lk y) = S.org x ∧
    (S.org x ∈ G → S.Hit G (S.lk y)) := by
  have h := M.glued
  have hl := H.y_mem.2.1.symm h
  have e1 : S.org (S.lk y) = S.org x := (h.org_lk H.y_mem.2.1).trans H.at_p
  exact ⟨hl.1, hl, e1, fun hp => ⟨_, Reg.mem_tri_self, by rwa [e1]⟩⟩

/-- the set `E` for an M_j -/
theorem Side.pcut_wall (H' : S.Side d X x y .wall) :
    S.PCut d X (S.tri (S.lk x) ∪ S.tri (S.lk y)) (S.org x) := by
  have h := M.glued
  have hp : S.org x ∈ ({S.org x} : Finset V) := Finset.mem_singleton_self _
  obtain ⟨xA, xw, xl, xl', xd, xh⟩ := H'.behind_x_part (G := {S.org x}) M
  obtain ⟨yA, yl, yo, yh⟩ := H'.behind_y (G := {S.org x}) M
  have hgy : S.WT (S.nx (S.lk y)) := H'.gy
  have yw : S.Wall (S.nx (S.lk y)) := hgy.1.1
  have llx : S.lk (S.lk x) = x := h.lk2 _ (H'.ts.1 H'.x_mem.1)
  have lly : S.lk (S.lk y) = y := h.lk2 _ (H'.ts.1 H'.y_mem.1)
  have tx := h.tset_tri xA
  have ty := h.tset_tri yA
  have yd : ∀ z ∈ S.tri (S.lk y), S.dm z = 0 := fun z hz => hgy.dm h (by rwa [h.tri_nx yA])
  have dX : Disjoint X (S.tri (S.lk x) ∪ S.tri (S.lk y)) :=
    Finset.disjoint_union_right.2 ⟨H'.ts.tri_disj h xA H'.x_mem.2.2,
      H'.ts.tri_disj h yA H'.y_mem.2.2⟩
  have hE : S.exits (X ∪ (S.tri (S.lk x) ∪ S.tri (S.lk y))) ⊆
      ({S.nx (S.lk x), S.pv (S.lk y)} : Finset D) := by
    intro q hq
    obtain ⟨q1, q2, q3⟩ := mem_exits.1 hq
    rcases Finset.mem_union.1 q1 with q1 | q1
    · exfalso
      rcases H'.exit_cases q1 q2 fun h1 => q3 (Finset.mem_union_left _ h1) with rfl | rfl
      · exact q3 (Finset.mem_union_right _ (Finset.mem_union_left _ Reg.mem_tri_self))
      · exact q3 (Finset.mem_union_right _ (Finset.mem_union_right _ Reg.mem_tri_self))
    rcases Finset.mem_union.1 q1 with q1 | q1
    · rcases Reg.mem_tri.1 q1 with rfl | rfl | rfl
      · exact absurd (Finset.mem_union_left _ (by rw [llx]; exact H'.x_mem.1)) q3
      · exact Finset.mem_insert_self _ _
      · exact absurd q2 xw.2
    · rcases Reg.mem_tri.1 q1 with rfl | rfl | rfl
      · exact absurd (Finset.mem_union_left _ (by rw [lly]; exact H'.y_mem.1)) q3
      · exact absurd q2 yw.2
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hE2 : (S.exits (X ∪ (S.tri (S.lk x) ∪ S.tri (S.lk y)))).card ≤ 2 :=
    (Finset.card_le_card hE).trans Finset.card_le_two
  have hdm : ∀ z ∈ S.tri (S.lk x) ∪ S.tri (S.lk y), S.dm z = 0 := fun z hz =>
    (Finset.mem_union.1 hz).elim (xd z) (yd z)
  refine ⟨dX, ⟨tx.union ty, fun z hz => Or.inl ((Finset.mem_union.1 hz).elim (fun h1 => (xh hp).turn h xA h1)
    fun h1 => (yh hp).turn h yA h1), fun z hz h0 => absurd h0 (by rw [hdm z hz]; omega), fun z hz h0 =>
    absurd h0 (by rw [M.no_am z ((tx.union ty).1 hz)]; omega)⟩, hdm, by omega, ?_⟩
  · by_cases hxy : S.lk y ∈ S.tri (S.lk x)
    · -- the same triangle lies behind both links, and there are no other triangles
      have e1 : S.tri (S.lk y) = S.tri (S.lk x) := h.tri_eq xA hxy
      have e2 : S.lk y = S.nx (S.lk x) := by
        rcases Reg.mem_tri.1 hxy with e | e | e
        · exact absurd (h.lk_inj (H'.ts.1 H'.y_mem.1) (H'.ts.1 H'.x_mem.1) e).symm H'.ne
        · exact e
        · exact absurd yl (e ▸ xw.2)
      have e3 : S.exits (X ∪ (S.tri (S.lk x) ∪ S.tri (S.lk y))) = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun q hq => ?_
        obtain ⟨-, q2, q3⟩ := mem_exits.1 hq
        rcases Finset.mem_insert.1 (hE hq) with rfl | h1
        · rw [← e2, lly] at q3
          exact q3 (Finset.mem_union_left _ H'.y_mem.1)
        · rw [Finset.mem_singleton.1 h1, e2, h.pv_nx xA, llx] at q3
          exact q3 (Finset.mem_union_left _ H'.x_mem.1)
      rw [e3, e1, Finset.union_self, h.tri_card xA, Finset.card_empty]
      have : 1 ≤ (S.W ∩ S.tri (S.lk x)).card :=
        Finset.one_le_card.2 ⟨_, Finset.mem_inter.2 ⟨mem_W.2 xw, Reg.pv_mem_tri⟩⟩
      omega
    · have hd := h.tri_disj xA yA hxy
      rw [Finset.card_union_of_disjoint hd, h.tri_card xA, h.tri_card yA]
      have h2 : ({S.pv (S.lk x), S.nx (S.lk y)} : Finset D) ⊆
          S.W ∩ (S.tri (S.lk x) ∪ S.tri (S.lk y)) := by
        intro q hq
        rcases Finset.mem_insert.1 hq with rfl | hq
        · exact Finset.mem_inter.2 ⟨mem_W.2 xw, Finset.mem_union_left _ Reg.pv_mem_tri⟩
        · rw [Finset.mem_singleton.1 hq]
          exact Finset.mem_inter.2 ⟨mem_W.2 yw, Finset.mem_union_right _ Reg.nx_mem_tri⟩
      have h3 := Finset.card_le_card h2
      rw [Finset.card_pair (fun e : S.pv (S.lk x) = S.nx (S.lk y) =>
        Finset.disjoint_left.1 hd Reg.pv_mem_tri (e ▸ Reg.nx_mem_tri))] at h3
      omega

/-- the set `E` for an A -/
theorem Side.pcut_jout (H' : S.Side d X x y (.jout c)) :
    S.PCut d X ((S.tri (S.lk x) ∪ S.tri (S.lk y)) ∪ S.tri c) (S.org x) := by
  have h := M.glued
  have hp : S.org x ∈ ({S.org x} : Finset V) := Finset.mem_singleton_self _
  obtain ⟨xA, xw, xl, xl', xd, xh⟩ := H'.behind_x_part (G := {S.org x}) M
  obtain ⟨yA, yl, yo, yh⟩ := H'.behind_y (G := {S.org x}) M
  obtain ⟨f, hcX, hy⟩ : S.DFlag d c ∧ c ∉ X ∧ y = S.lk (S.pv (S.nb c)) := H'.gy
  have hb := f.wt.nbA M
  have hcA : c ∈ S.A := f.wt.1.1.1
  have hcW : S.Wall c := f.wt.1.1
  have l1 := f.jn _ (Reg.pv_mem_tri (S := S) (x := S.nb c))
  have ely : S.lk y = S.pv (S.nb c) := by rw [hy, h.lk2 _ l1.1]
  have eJ : S.tri (S.lk y) = S.tri (S.nb c) := by rw [ely, h.tri_pv hb]
  have etar : S.target c = S.org x := by
    rw [← yo, ely]
    rfl
  have llx : S.lk (S.lk x) = x := h.lk2 _ (H'.ts.1 H'.x_mem.1)
  have lly : S.lk (S.lk y) = y := h.lk2 _ (H'.ts.1 H'.y_mem.1)
  have lnb : S.lk (S.nb c) = S.pv c := f.wt.lk_nb h
  have tx := h.tset_tri xA
  have ty := h.tset_tri yA
  have tc := h.tset_tri hcA
  have not_t := fun {z : D} (hz : z ∈ S.tri c) => f.wt.target_not M f.jn hz
  -- `lk x` and `lk y` are not sides of `t`
  have n1 : S.nx c ≠ S.lk x := by
    intro e
    refine not_t Reg.pv_mem_tri (show S.org (S.pv c) = _ from ?_)
    rw [etar, ← h.dst_lk H'.x_mem.2.1, ← e]
    rfl
  have n2 : S.nx c ≠ S.lk y := by
    intro e
    exact not_t Reg.nx_mem_tri (by rw [e, etar, yo])
  have c1 : c ∉ S.tri (S.lk x) := by
    intro h1
    rcases Reg.mem_tri.1 h1 with e | e | e
    · exact hcW.2 (e ▸ xl)
    · exact hcW.2 (e ▸ xl')
    · exact n1 (by rw [e, h.nx_pv xA])
  have c2 : c ∉ S.tri (S.lk y) := by
    intro h1
    rw [eJ] at h1
    exact hcW.2 (f.jn c h1)
  have c3 : S.lk y ∉ S.tri (S.lk x) := by
    intro h1
    have h2 : S.pv (S.lk x) ∈ S.tri (S.nb c) := by
      rw [← eJ, h.tri_eq xA h1]
      exact Reg.pv_mem_tri
    exact xw.2 (f.jn _ h2)
  have dxy := h.tri_disj xA yA c3
  have dxc := h.tri_disj xA hcA c1
  have dyc := h.tri_disj yA hcA c2
  have dxyc : Disjoint (S.tri (S.lk x) ∪ S.tri (S.lk y)) (S.tri c) :=
    Finset.disjoint_union_left.2 ⟨dxc, dyc⟩
  set E := (S.tri (S.lk x) ∪ S.tri (S.lk y)) ∪ S.tri c with hEdef
  have xE : S.tri (S.lk x) ⊆ E := Finset.subset_union_left.trans Finset.subset_union_left
  have yE : S.tri (S.lk y) ⊆ E := Finset.subset_union_right.trans Finset.subset_union_left
  have cE : S.tri c ⊆ E := Finset.subset_union_right
  have mE : ∀ z ∈ E, z ∈ S.tri (S.lk x) ∨ z ∈ S.tri (S.lk y) ∨ z ∈ S.tri c := fun z hz =>
    (Finset.mem_union.1 hz).elim (fun h1 => (Finset.mem_union.1 h1).imp id Or.inl)
      fun h1 => Or.inr (Or.inr h1)
  have tE : S.TSet E := (tx.union ty).union tc
  have dX : Disjoint X E :=
    Finset.disjoint_union_right.2 ⟨Finset.disjoint_union_right.2
      ⟨H'.ts.tri_disj h xA H'.x_mem.2.2, H'.ts.tri_disj h yA H'.y_mem.2.2⟩,
      H'.ts.tri_disj h hcA hcX⟩
  have hE : S.exits (X ∪ E) ⊆ ({S.nx (S.lk x), S.nx (S.nb c), S.nx c} : Finset D) := by
    intro q hq
    obtain ⟨q1, q2, q3⟩ := mem_exits.1 hq
    rcases Finset.mem_union.1 q1 with q1 | q1
    · exfalso
      rcases H'.exit_cases q1 q2 fun h1 => q3 (Finset.mem_union_left _ h1) with rfl | rfl
      · exact q3 (Finset.mem_union_right _ (xE Reg.mem_tri_self))
      · exact q3 (Finset.mem_union_right _ (yE Reg.mem_tri_self))
    rcases mE q q1 with q1 | q1 | q1
    · rcases Reg.mem_tri.1 q1 with rfl | rfl | rfl
      · exact absurd (Finset.mem_union_left _ (by rw [llx]; exact H'.x_mem.1)) q3
      · exact Finset.mem_insert_self _ _
      · exact absurd q2 xw.2
    · rw [eJ] at q1
      rcases Reg.mem_tri.1 q1 with rfl | rfl | rfl
      · exact absurd (Finset.mem_union_right _ (cE (by rw [lnb]; exact Reg.pv_mem_tri))) q3
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · exact absurd (Finset.mem_union_left _ (by rw [← ely, lly]; exact H'.y_mem.1)) q3
    · rcases Reg.mem_tri.1 q1 with rfl | rfl | rfl
      · exact absurd q2 hcW.2
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      · refine absurd (Finset.mem_union_right _ (yE ?_)) q3
        rw [eJ]
        exact Reg.mem_tri_self
  have hE3 : (S.exits (X ∪ E)).card ≤ 3 := (Finset.card_le_card hE).trans Finset.card_le_three
  have hdm : ∀ z ∈ E, S.dm z = 0 := by
    intro z hz
    rcases mE z hz with h1 | h1 | h1
    · exact xd z h1
    · rw [eJ] at h1
      by_contra h2
      exact h.dmW z ((h.tset_tri hb).1 h1) (Nat.pos_of_ne_zero h2) (f.jn z h1)
    · exact f.wt.dm h h1
  have key : ∀ z, z ∈ S.tri (S.lk x) ∨ z ∈ S.tri (S.lk y) → S.Hit {S.org x} z := fun z hz =>
    hz.elim (fun h1 => (xh hp).turn h xA h1) fun h1 => (yh hp).turn h yA h1
  have hnl : S.Link (S.nx c) := f.wt.2.1
  -- the two triangles behind the links of `t` will be hit
  have s1 : S.Sure d E {S.org x} (S.lk (S.pv c)) := by
    have h1 : S.lk (S.pv c) ∈ S.tri (S.lk y) := by
      rw [eJ]
      exact Reg.mem_tri_self
    exact Or.inl ⟨yE h1, key _ (Or.inr h1)⟩
  have s2 : S.Sure d E {S.org x} (S.lk (S.nx c)) := by
    by_cases hK : S.lk (S.nx c) ∈ E
    · refine Or.inl ⟨hK, key _ ?_⟩
      rcases mE _ hK with h2 | h2 | h2
      · exact Or.inl h2
      · exact Or.inr h2
      · obtain ⟨ln, i₀, hP⟩ := M.ok
        exact absurd h2 (hP.lk_not_mem_tri' hcA Reg.nx_mem_tri hnl)
    · refine Or.inr ⟨Finset.mem_sdiff.2 ⟨hnl.2.1, hK⟩, ?_⟩
      by_cases hd' : d ∈ S.tri (S.lk (S.nx c))
      · exact Or.inl hd'
      · exact Or.inr (tE.leaf_out h (cE Reg.nx_mem_tri) hnl hK fun h2 => f.free ⟨h2, hd'⟩)
  have er : S.rot (S.pv c) = S.lk (S.nx c) := by
    show S.lk (S.pv (S.pv c)) = _
    rw [h.pv_pv hcA]
  refine ⟨dX, ⟨tE, fun z hz => ?_, fun z hz h0 => absurd h0 (by rw [hdm z hz]; omega), fun z hz h0 =>
    absurd h0 (by rw [M.no_am z (tE.1 hz)]; omega)⟩, hdm, hE3, ?_⟩
  · rcases mE z hz with h1 | h1 | h1
    · exact Or.inl (key z (Or.inl h1))
    · exact Or.inl (key z (Or.inr h1))
    · have ez := h.tri_eq hcA h1
      refine Or.inr ⟨by rw [ez]; exact f.nd, M.no_leaf z, Or.inr ⟨S.pv c, ?_, f.m1, ?_, s1, ?_⟩⟩
      · rw [ez]
        exact Reg.pv_mem_tri
      · rw [er]
        exact f.m2
      · rw [er]
        exact s2
  · rw [hEdef, Finset.card_union_of_disjoint dxyc, Finset.card_union_of_disjoint dxy,
      h.tri_card xA, h.tri_card yA, h.tri_card hcA, ← hEdef]
    have h2 : ({S.pv (S.lk x), c} : Finset D) ⊆ S.W ∩ E := by
      intro q hq
      rcases Finset.mem_insert.1 hq with rfl | hq
      · exact Finset.mem_inter.2 ⟨mem_W.2 xw, xE Reg.pv_mem_tri⟩
      · rw [Finset.mem_singleton.1 hq]
        exact Finset.mem_inter.2 ⟨mem_W.2 hcW, cE Reg.mem_tri_self⟩
    have h3 := Finset.card_le_card h2
    rw [Finset.card_pair (fun e : S.pv (S.lk x) = c => c1 (e ▸ Reg.pv_mem_tri))] at h3
    omega

/-- **The set `E`** of `capE` has the properties that are needed -/
theorem Side.pcut (hj : κ.jins = 0) : S.PCut d X (S.capE x y) (S.org x) := by
  have h := M.glued
  cases κ with
  | wall =>
    have h1 : ¬ S.Jn (S.lk y) := fun h1 => (H.gy : S.WT (S.nx (S.lk y))).1.1.2 (h1 _ Reg.nx_mem_tri)
    unfold capE
    rw [ite_eq_right h1, Finset.union_empty]
    exact H.pcut_wall M H
  | jout c =>
    obtain ⟨f, -, hy⟩ : S.DFlag d c ∧ c ∉ X ∧ y = S.lk (S.pv (S.nb c)) := H.gy
    have hb := f.wt.nbA M
    have hcA : c ∈ S.A := f.wt.1.1.1
    have ely : S.lk y = S.pv (S.nb c) := by rw [hy, h.lk2 _ (f.jn _ Reg.pv_mem_tri).1]
    have h1 : S.Jn (S.lk y) := by
      intro z hz
      rw [ely, h.tri_pv hb] at hz
      exact f.jn z hz
    have h2 : S.tri (S.lk (S.nx (S.lk y))) = S.tri c := by
      rw [ely, h.nx_pv hb, f.wt.lk_nb h, h.tri_pv hcA]
    unfold capE
    rw [ite_eq_left h1, h2]
    exact H.pcut_jout M H
  | jin c => simp at hj

/-- the weight of the triangles outside `X` and `E` -/
theorem Side.rest_val {E : Finset D} {p : V} (P : S.PCut d X E p) :
    (S.res (S.A \ (X ∪ E))).val6 + (S.res X).val6 ≤ S.val6 := by
  have h := M.glued
  have tK : S.TSet (X ∪ E) := H.ts.union P.cut.ts
  have v1 := h.val6_split tK
  have v2 : (S.res (X ∪ E)).val6 = (X ∪ E).card +
      3 * ((S.W ∩ (X ∪ E)).card + (S.exits (X ∪ E)).card) +
      6 * (∑ z ∈ X ∪ E, S.dm z) + 12 * (∑ z ∈ X ∪ E, S.am z) := val6_res tK.1
  have v3 : (S.res X).val6 = X.card + 3 * ((S.W ∩ X).card + (S.exits X).card) +
      6 * (∑ z ∈ X, S.dm z) + 12 * (∑ z ∈ X, S.am z) := val6_res H.ts.1
  have v4 : (S.W ∩ (X ∪ E)).card = (S.W ∩ X).card + (S.W ∩ E).card := by
    rw [Finset.inter_union_distrib_left]
    exact Finset.card_union_of_disjoint
      (P.dis.mono Finset.inter_subset_right Finset.inter_subset_right)
  have v5 : ∑ z ∈ E, S.am z = 0 := Finset.sum_eq_zero fun z hz => M.no_am z (P.cut.ts.1 hz)
  rw [v4, Finset.card_union_of_disjoint P.dis, Finset.sum_union P.dis, Finset.sum_union P.dis,
    Finset.sum_eq_zero P.dm, v5] at v2
  rw [H.card_exits] at v3
  have v6 := P.val
  omega

/-- the triangles outside `X` and `E`, if there are any, form one complex -/
theorem Side.rest_ok {E : Finset D} {p : V} (P : S.PCut d X E p) :
    S.A \ (X ∪ E) = ∅ ∨ (S.res (S.A \ (X ∪ E))).OK := by
  have h := M.glued
  have tK : S.TSet (X ∪ E) := H.ts.union P.cut.ts
  rcases Finset.eq_empty_or_nonempty (S.A \ (X ∪ E)) with h0 | h0
  · exact Or.inl h0
  · refine Or.inr (M.ok.part (tK.compl h) (M.conn_of_exits (tK.compl h) h0 ?_))
    rw [h.exits_compl tK]
    exact P.ex

/-- **If the answer `G₁` for `X` contains `p`**, an answer `G₂` for the triangles outside `X` and `E` completes it -/
theorem Side.sound_p [DecidableEq V] (hj : κ.jins = 0) (hi : S.Inn X (S.org x)) (hq : q ∈ S.exits X) (he : e ∈ X)
    (h1 : ((S.res X).more (wishAt q 1) fun _ => 0).Ans r e G₁) (hp : S.org x ∈ G₁)
    (h2 : S.A \ (X ∪ S.capE x y) = ∅ ∧ G₂ = ∅ ∨ (z ∈ S.A \ (X ∪ S.capE x y) ∧
      (d ∈ S.A \ (X ∪ S.capE x y) → z ∈ S.tri d) ∧ (S.res (S.A \ (X ∪ S.capE x y))).Ans r z G₂)) :
    S.Ans r d (G₁ ∪ G₂) := by
  have P := H.pcut M hj
  have hv := H.rest_val M P
  obtain ⟨c1, -, -⟩ := H.of_ans M hj hi hq he h1
  have c2 : 18 * G₂.card ≤ (S.res (S.A \ (X ∪ S.capE x y))).val6 + 6 := by
    rcases h2 with ⟨-, rfl⟩ | ⟨-, -, h2⟩
    · simp
    · exact h2.card
  have c3 := Finset.card_union_le G₁ G₂
  refine Got.ans M.ok M.exact ?_ (by omega)
  refine Got.two (e₂ := z) M.ok M.hd H.ts P.cut P.dis.symm he (fun h => absurd h H.nd) (H.ask_ok M hq) h1.got
    (Finset.singleton_subset_iff.2 hp) ?_
  rcases h2 with ⟨h2, -⟩ | ⟨a1, a2, a3⟩
  · exact Or.inl h2
  · exact Or.inr ⟨a1, a2, (H.rest_ok M P).resolve_left fun h0 => by
      rw [h0] at a1
      exact Finset.notMem_empty _ a1, a3.got⟩

end Alone

end Reg
end Corners
