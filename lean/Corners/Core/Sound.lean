module

public import Corners.Core.Small

/-! # The steps of the program are right

Good answers for the smaller complexes give a good answer for `S`. Nothing here is about a smallest counterexample:
`S` is any complex.

* `Reach.parts`: flips of disjoint parts, one part after the other, are flips of `S`.
* `Got.glue`: some triangles `Q` are taken out, the rest is divided into parts, and `A` serves `Q` (`CutOK`). Answers
  for the parts, together with `A`, are good for `S`. This serves the cut step, the step with one link, and the case
  of the replacement in which the center is a guard. -/

@[expose] public section

noncomputable section

namespace Corners

open Reg

section Parts
variable {D V : Type} [DecidableEq D] {S T : Reg D V} {r : Rule V} {d : D}

/-- **Flips of disjoint parts**, each with its own root and its own additional demands, are flips of `S`. They change
nothing outside the parts -/
theorem Reach.parts (hS : S.OK) {e : Finset D → D} {u v : Finset D → D → ℕ} {T' : Finset D → Reg D V}
    (P : Finset (Finset D)) :
    (∀ C ∈ P, S.TSet C) → (∀ C ∈ P, ∀ C' ∈ P, C ≠ C' → Disjoint C C') →
    (∀ C ∈ P, d ∈ C → e C ∈ S.tri d) →
    (∀ C ∈ P, Reach r (e C) ((S.res C).more (u C) (v C)) (T' C)) →
    ∃ T, Reach r d S T ∧ (∀ C ∈ P, Twin (T' C) ((T.res C).more (u C) (v C)) ∧ T.TSet C) ∧
      ∀ B ⊆ S.A, (∀ C ∈ P, Disjoint B C) → Same B S T := by
  induction P using Finset.induction_on with
  | empty =>
    intro _ _ _ _
    exact ⟨S, .refl, fun C hC => absurd hC (Finset.notMem_empty C), fun B _ _ => Same.refl B S⟩
  | @insert C P hC ih =>
    intro h1 h2 h3 h4
    have sub : ∀ {C'}, C' ∈ P → C' ∈ insert C P := fun h => Finset.mem_insert_of_mem h
    have hCi : C ∈ insert C P := Finset.mem_insert_self C P
    obtain ⟨T₁, k1, k2, k3⟩ := ih (fun C' h => h1 C' (sub h))
      (fun C' h C'' h' => h2 C' (sub h) C'' (sub h')) (fun C' h => h3 C' (sub h))
      fun C' h => h4 C' (sub h)
    have ne : ∀ {C'}, C' ∈ P → C ≠ C' := fun h e => hC (e ▸ h)
    have s1 : Same C S T₁ := k3 C (h1 C hCi).1 fun C' h => h2 C hCi C' (sub h) (ne h)
    obtain ⟨T, l1, l2, l3, l4⟩ := Reach.join hS (h1 C hCi) k1 s1 (h3 C hCi) (h4 C hCi)
    refine ⟨T, k1.trans l1, fun C' hC' => ?_, fun B hB hd => ?_⟩
    · rcases Finset.mem_insert.1 hC' with rfl | hC'
      · exact ⟨l2, l4⟩
      · obtain ⟨m1, m2⟩ := k2 C' hC'
        have hd := h2 C' (sub hC') C hCi (ne hC').symm
        have s2 : Same C' T₁ T := l3.mono fun x hx =>
          Finset.mem_sdiff.2 ⟨(h1 C' (sub hC')).1 hx, Finset.disjoint_left.1 hd hx⟩
        exact ⟨m1.trans ((Twin.of_same s2 m2).more (u C') (v C')), s2.tset m2 l1.A⟩
    · have hBC := hd C hCi
      have s2 : Same B T₁ T := l3.mono fun x hx =>
        Finset.mem_sdiff.2 ⟨hB hx, Finset.disjoint_left.1 hBC hx⟩
      exact (k3 B hB fun C' h => hd C' (sub h)).trans s2

end Parts

namespace Reg

variable {D V : Type} [DecidableEq D] {S T P : Reg D V} {r : Rule V} {d x y : D} {Q : Finset D}
  {A G : Finset V} {B : Finset D} {Ps : Finset (Finset D)} {e : Finset D → D} {u v : Finset D → D → ℕ}
  {g : Finset D → Finset V} {k : ℕ}

/-- a leaf stays a leaf -/
theorem _root_.Corners.Reach.leaf (h : Reach r d S T) (hS : S.OK) (hx : S.Leaf x) : T.Leaf x := by
  obtain ⟨_, h2⟩ := h.frozen hS hx.1 (Or.inr (Or.inr hx))
  refine ⟨by rw [h.A]; exact hx.1, ?_⟩
  rw [h2, Finset.filter_congr fun y _ => h.link]
  exact hx.2

/-- the set `Q` is taken out and the rest is divided into the parts `Ps`; `e` gives the roots -/
structure Split (S : Reg D V) (d : D) (Q : Finset D) (Ps : Finset (Finset D)) (e : Finset D → D) : Prop where
  ts : S.TSet Q
  part : ∀ C ∈ Ps, S.TSet C
  sep : ∀ C ∈ Ps, ∀ C' ∈ Ps, C ≠ C' → Disjoint C C'
  off : ∀ C ∈ Ps, Disjoint Q C
  all : ∀ x ∈ S.A, x ∈ Q ∨ ∃ C ∈ Ps, x ∈ C
  mem : ∀ C ∈ Ps, e C ∈ C
  root : ∀ C ∈ Ps, d ∈ C → e C ∈ S.tri d

/-- **Answers for the parts give an answer for `S`**, if `A` serves the triangles that are taken out -/
theorem Got.glue (hS : S.OK) (hd : d ∈ S.A) (H : S.Split d Q Ps e) (hQ : S.CutOK d Q A)
    (hP : ∀ C ∈ Ps, ((S.res C).more (u C) (v C)).OK)
    (hG : ∀ C ∈ Ps, ((S.res C).more (u C) (v C)).Got r (e C) (g C))
    (hA : A ⊆ G) (hg : ∀ C ∈ Ps, g C ⊆ G) : S.Got r d G := by
  classical
  have h := hS.glued
  have : Nonempty (Reg D V) := ⟨S⟩
  choose! T' hR hT' using hG
  obtain ⟨T, hT, tw, same⟩ := Reach.parts hS Ps H.part H.sep H.root hR
  have hTok := hT.ok hS
  have hTg := hTok.glued
  have hTA := hT.A
  have sQ : Same Q S T := same Q H.ts.1 H.off
  have inC : ∀ {y C}, C ∈ Ps → y ∈ C → y ∈ S.A \ Q := fun hC hy => Finset.mem_sdiff.2
    ⟨(H.part _ hC).1 hy, fun h1 => Finset.disjoint_left.1 (H.off _ hC) h1 hy⟩
  -- a part, with the names of `S`
  have frz : ∀ C ∈ Ps, ∀ y ∈ C, (e C ∈ S.tri y ∨ (S.res C).Leaf y) →
      Same (S.tri y) S T ∧ (T' C).tri y = S.tri y := by
    intro C hC y hy hf
    obtain ⟨a1, a2⟩ := (hR C hC).frozen (hP C hC) (y := y) hy (hf.imp id fun h1 => Or.inr h1)
    refine ⟨?_, a2⟩
    have hsub : S.tri y ⊆ C := (H.part C hC).tri_sub hy
    have b1 : (T' C).A = C := (hR C hC).A
    have a3 : Same (S.tri y) (T' C) ((T.res C).more (u C) (v C)) :=
      (tw C hC).1.same.mono (by rw [b1]; exact hsub)
    exact Same.of_part hT (Same.trans a1 a3)
  -- the triangles that are certainly hit
  have sure : ∀ y, S.Sure d Q A y → Same (S.tri y) S T ∧ T.Hit G y := by
    rintro y (⟨hy, h1⟩ | ⟨hy, h1⟩)
    · exact ⟨sQ.mono (H.ts.tri_sub hy), (sQ.hit H.ts hy h1).mono hA⟩
    · obtain ⟨hyA, hyQ⟩ := Finset.mem_sdiff.1 hy
      obtain ⟨C, hC, hyC⟩ := (H.all y hyA).resolve_left hyQ
      have tC := H.part C hC
      have CA : C ⊆ S.A \ Q := fun z hz => inC hC hz
      have b1 : (T' C).A = C := (hR C hC).A
      by_cases hdy : d ∈ S.tri y
      · have e1 : S.tri d = S.tri y := h.tri_eq hyA hdy
        have e2 : e C ∈ S.tri y := e1 ▸ H.root C hC (tC.tri_sub hyC hdy)
        obtain ⟨a1, _⟩ := frz C hC y hyC (Or.inl e2)
        refine ⟨a1, ?_⟩
        have a3 : T.Hit (g C) (e C) := (tw C hC).1.hit_imp (by rw [b1]; exact H.mem C hC) (hT' C hC).1
        have a4 : T.tri y = S.tri y := a1.tri (h.tset_tri hyA).2 mem_tri_self
        have hyT : y ∈ T.A := by rw [hTA]; exact hyA
        have a5 : e C ∈ T.tri y := by rw [a4]; exact e2
        exact (a3.turn hTg (hTg.tri_sub hyT a5) (hTg.mem_tri_symm hyT a5)).mono (hg C hC)
      · have h2 : (S.res C).Leaf y := Leaf.res (S := S.res (S.A \ Q)) CA hyC (h1.resolve_left hdy)
        obtain ⟨a1, _⟩ := frz C hC y hyC (Or.inr h2)
        refine ⟨a1, ?_⟩
        have h3 : ((S.res C).more (u C) (v C)).Leaf y := h2
        have h4 : (T' C).Leaf y := (hR C hC).leaf (hP C hC) h3
        have h5 : (T' C).Hit (g C) y := ((hT' C hC).2 y (by rw [b1]; exact hyC)).2.1 h4
        have h6 : T.Hit (g C) y := (tw C hC).1.hit_imp (by rw [b1]; exact hyC) h5
        exact h6.mono (hg C hC)
  have hdS : S.Sure d Q A d ∨ (d ∈ Q ∧ S.Hit A d) := by
    by_cases hdQ : d ∈ Q
    · exact Or.inr ⟨hdQ, (hQ.hit d hdQ).resolve_right fun h1 => h1.1 mem_tri_self⟩
    · exact Or.inl (Or.inr ⟨Finset.mem_sdiff.2 ⟨hd, hdQ⟩, Or.inl mem_tri_self⟩)
  refine ⟨T, hT, ?_, fun x hx => ?_⟩
  · rcases hdS with h1 | h1
    · exact (sure d h1).2
    · exact (sure d (Or.inl h1)).2
  rw [hTA] at hx
  rcases H.all x hx with hxQ | ⟨C, hC, hxC⟩
  · have ex : T.tri x = S.tri x := sQ.tri H.ts.2 hxQ
    have hsub := H.ts.tri_sub hxQ
    have eL : ∀ y, T.Link y ↔ S.Link y := fun y => hT.link
    -- whether a side is reflex, if both triangles are not changed
    have mk : ∀ y ∈ S.tri x, S.Link y → Same (S.tri (S.lk y)) S T →
        (T.Mk y ↔ S.Mk y) ∧ (T.Mk (S.lk y) ↔ S.Mk (S.lk y)) := by
      intro y hy hl hs
      have hs' : Same (Q ∪ S.tri (S.lk y)) S T := sQ.union hs
      have hyQ := hsub hy
      have e2 : S.lk (S.lk y) = y := h.lk2 y hl.1
      refine ⟨Mk.same hs' hTA hl (Finset.mem_union_left _ hyQ)
        (Finset.mem_union_right _ mem_tri_self) (Finset.mem_union_right _ nx_mem_tri),
        Mk.same hs' hTA (hl.symm h) (Finset.mem_union_right _ mem_tri_self) ?_ ?_⟩
      · rw [e2]
        exact Finset.mem_union_left _ hyQ
      · rw [e2]
        exact Finset.mem_union_left _ (H.ts.2 y hyQ)
    have hw : (0 < T.dm x → T.org x ∈ G ∨ T.dst x ∈ G) ∧ (0 < T.am x → T.org x ∈ G) := by
      rw [sQ.dm x hxQ, sQ.am x hxQ, sQ.org x hxQ, sQ.dst H.ts.2 hxQ]
      exact ⟨fun h0 => (hQ.dm x hxQ h0).imp (fun h1 => hA h1) fun h1 => hA h1, fun h0 => hA (hQ.am x hxQ h0)⟩
    rcases hQ.hit x hxQ with h1 | ⟨_, h2, h3⟩
    · have h4 : T.Hit G x := (sQ.hit H.ts hxQ h1).mono hA
      exact ⟨Or.inl h4, fun _ => h4, hw⟩
    · refine ⟨Or.inr ?_, fun hl => absurd ⟨hx, ?_⟩ h2, hw⟩
      · rcases h3 with ⟨y, hy, hf, hs⟩ | ⟨y, hy, m1, m2, s1, s2⟩
        · obtain ⟨a1, a2⟩ := sure _ hs
          obtain ⟨b1, b2⟩ := mk y hy hf.1 a1
          refine Or.inl ⟨y, by rwa [ex], ⟨(eL y).2 hf.1, fun h5 => hf.2.1 (b1.1 h5), fun h5 => hf.2.2 (b2.1 ?_)⟩, ?_⟩
          · rwa [hT.lk] at h5
          · rwa [hT.lk]
        · obtain ⟨a1, a2⟩ := sure _ s1
          obtain ⟨a3, a4⟩ := sure _ s2
          have hyQ := hsub hy
          have hp : S.pv y ∈ S.tri x := by
            rw [← h.tri_eq hx hy]
            exact pv_mem_tri
          have hlp : S.Link (S.pv y) := by
            rw [← h.link_lk (H.ts.1 (hsub hp))]
            exact m2.1
          have er : T.rot y = S.rot y := by
            show T.lk (T.pv y) = _
            rw [sQ.pv H.ts.2 hyQ, hT.lk]
            rfl
          refine Or.inr ⟨y, by rwa [ex], (mk y hy m1.1 a1).1.2 m1, ?_, ?_, ?_⟩
          · rw [er]
            exact (mk (S.pv y) hp hlp a3).2.2 m2
          · rwa [hT.lk]
          · rwa [er]
      · have h5 := hl.2
        rw [ex, Finset.filter_congr fun y _ => eL y] at h5
        exact h5
  · have b1 : (T' C).A = C := (hR C hC).A
    have h1 : ((T.res C).more (u C) (v C)).Fed (g C) x :=
      (tw C hC).1.fed_imp (by rw [b1]; exact hxC) ((hT' C hC).2 x (by rw [b1]; exact hxC))
    have h2 : C ⊆ T.A := by
      rw [hTA]
      exact (H.part C hC).1
    exact (Fed.lift hTg h2 hxC (Fed.less h1)).mono (hg C hC)

/-- **Two parts**: the triangles `Q` are taken out, `X` is one part, and the rest is the other part, if anything is
left. Here `A` lies in the answer for `X` -/
theorem Got.two [DecidableEq V] {X : Finset D} {e₁ e₂ : D} {G₁ G₂ : Finset V} {u v : D → ℕ} (hS : S.OK)
    (hd : d ∈ S.A) (tX : S.TSet X) (hQ : S.CutOK d Q A) (dis : Disjoint Q X) (he : e₁ ∈ X)
    (hr : d ∈ X → e₁ ∈ S.tri d) (hO : ((S.res X).more u v).OK) (h1 : ((S.res X).more u v).Got r e₁ G₁)
    (hA : A ⊆ G₁) (h2 : S.A \ (X ∪ Q) = ∅ ∨ (e₂ ∈ S.A \ (X ∪ Q) ∧ (d ∈ S.A \ (X ∪ Q) → e₂ ∈ S.tri d) ∧
      (S.res (S.A \ (X ∪ Q))).OK ∧ (S.res (S.A \ (X ∪ Q))).Got r e₂ G₂)) : S.Got r d (G₁ ∪ G₂) := by
  classical
  have h := hS.glued
  set R := S.A \ (X ∪ Q) with hR
  have cov : ∀ y ∈ S.A, y ∈ Q ∨ y ∈ X ∨ y ∈ R := by
    intro y hy
    by_cases h3 : y ∈ X ∪ Q
    · exact (Finset.mem_union.1 h3).elim (fun h => Or.inr (Or.inl h)) Or.inl
    · exact Or.inr (Or.inr (Finset.mem_sdiff.2 ⟨hy, h3⟩))
  rcases h2 with h2 | ⟨a1, a2, a3, a4⟩
  · refine Got.glue (Ps := {X}) (e := fun _ => e₁) (u := fun _ => u) (v := fun _ => v) (g := fun _ => G₁) hS hd
      ⟨hQ.ts, ?_, ?_, ?_, fun y hy => ?_, ?_, ?_⟩ hQ ?_ ?_ (hA.trans Finset.subset_union_left)
      fun _ _ => Finset.subset_union_left
    · intro C hC; rwa [Finset.mem_singleton.1 hC]
    · intro C hC C' hC' hne
      exact absurd ((Finset.mem_singleton.1 hC).trans (Finset.mem_singleton.1 hC').symm) hne
    · intro C hC; rwa [Finset.mem_singleton.1 hC]
    · rcases cov y hy with h3 | h3 | h3
      · exact Or.inl h3
      · exact Or.inr ⟨X, Finset.mem_singleton_self X, h3⟩
      · rw [h2] at h3
        exact absurd h3 (Finset.notMem_empty y)
    · intro C hC; rwa [Finset.mem_singleton.1 hC]
    · intro C hC; rwa [Finset.mem_singleton.1 hC]
    · intro C hC; rwa [Finset.mem_singleton.1 hC]
    · intro C hC; rwa [Finset.mem_singleton.1 hC]
  · have ne : R ≠ X := fun e => (Finset.mem_sdiff.1 a1).2 (Finset.mem_union_left _ (e ▸ a1))
    have tR : S.TSet R := (tX.union hQ.ts).compl h
    have dXR : Disjoint X R := Finset.disjoint_left.2 fun y h3 h4 =>
      (Finset.mem_sdiff.1 h4).2 (Finset.mem_union_left _ h3)
    have dQR : Disjoint Q R := Finset.disjoint_left.2 fun y h3 h4 =>
      (Finset.mem_sdiff.1 h4).2 (Finset.mem_union_right _ h3)
    let u' : Finset D → D → ℕ := fun C => if C = X then u else fun _ => 0
    let v' : Finset D → D → ℕ := fun C => if C = X then v else fun _ => 0
    let g : Finset D → Finset V := fun C => if C = X then G₁ else G₂
    let e : Finset D → D := fun C => if C = X then e₁ else e₂
    have u1 : u' X = u := ite_eq_left rfl
    have u2 : u' R = fun _ => 0 := ite_eq_right ne
    have v1 : v' X = v := ite_eq_left rfl
    have v2 : v' R = fun _ => 0 := ite_eq_right ne
    have g1 : g X = G₁ := ite_eq_left rfl
    have g2 : g R = G₂ := ite_eq_right ne
    have r1 : e X = e₁ := ite_eq_left rfl
    have r2 : e R = e₂ := ite_eq_right ne
    have two : ∀ {p : Finset D → Prop}, p X → p R → ∀ C ∈ ({X, R} : Finset (Finset D)), p C := by
      intro p h1 h2 C hC
      rcases Finset.mem_insert.1 hC with rfl | hC
      · exact h1
      · exact (Finset.mem_singleton.1 hC) ▸ h2
    refine Got.glue (Ps := {X, R}) (e := e) (u := u') (v := v') (g := g) hS hd
      ⟨hQ.ts, two tX tR, two (two (fun h => absurd rfl h) fun _ => dXR) (two (fun _ => dXR.symm) fun h => absurd rfl h),
        two dis dQR, fun y hy => ?_, two (by rw [r1]; exact he) (by rw [r2]; exact a1),
        two (by rw [r1]; exact hr) (by rw [r2]; exact a2)⟩
      hQ ?_ ?_ (hA.trans Finset.subset_union_left) ?_
    · rcases cov y hy with h3 | h3 | h3
      · exact Or.inl h3
      · exact Or.inr ⟨X, Finset.mem_insert_self _ _, h3⟩
      · exact Or.inr ⟨R, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), h3⟩
    · exact two (by rw [u1, v1]; exact hO) (by rw [u2, v2]; exact a3)
    · exact two (by rw [u1, v1, r1, g1]; exact h1) (by rw [u2, v2, r2, g2]; exact a4)
    · exact two (by rw [g1]; exact Finset.subset_union_left) (by rw [g2]; exact Finset.subset_union_right)

/-! ## One triangle -/

/-- **One triangle**: any vertices that satisfy the demands and contain a vertex of the triangle, if they are few
enough -/
theorem Ans.tri (hS : S.OK) (hE : S.Exact) (hA : S.tri d = S.A) (hd : d ∈ S.A) (h1 : S.Hit G d)
    (h2 : ∀ x ∈ S.A, 0 < S.dm x → S.org x ∈ G ∨ S.dst x ∈ G) (h3 : ∀ x ∈ S.A, 0 < S.am x → S.org x ∈ G)
    (hc : 18 * G.card ≤ S.val6 + 6) : S.Ans r d G := by
  refine Got.ans hS hE ⟨S, .refl, h1, fun x hx => ?_⟩ hc
  have h4 : S.Hit G x := h1.turn hS.glued hd (by rwa [hA])
  exact ⟨Or.inl h4, fun _ => h4, h2 x hx, h3 x hx⟩

/-! ## The cut step -/

/-- the component `C` as a complex of its own, with a demand at every copy of a vertex of `A` -/
def quest (S : Reg D V) (C : Finset D) (A : Finset V) : Reg D V := (S.res C).more (fun _ => 0) (S.dem C A)

theorem part_ok (hS : S.OK) (hB : S.TSet B) (hc : (S.res B).Conn) {u v : D → ℕ}
    (hu : ∀ x ∈ B, 0 < u x → ¬ (S.res B).Link x) (hv : ∀ x ∈ B, 0 < v x → ¬ (S.res B).Link x) :
    ((S.res B).more u v).OK := by
  obtain ⟨l, p, h⟩ := hS.part hB hc
  exact ⟨l, p, h.more hu hv⟩

theorem quest_ok (hS : S.OK) (hB : S.TSet B) (hc : (S.res B).Conn) : (S.quest B A).OK :=
  part_ok hS hB hc (fun _ _ h => absurd h (Nat.lt_irrefl 0)) fun _ _ h => (dem_pos.1 h).1.2

theorem quest_val6 : (S.quest B A).val6 = (S.res B).val6 + 12 * S.cops B A := by
  have h := val6_more (S.res B) (fun _ => 0) (S.dem B A)
  rw [Finset.sum_const_zero] at h
  exact h

/-- the vertices of an answer for a component that do not lie in `A`; the demanded copies are counted apart -/
theorem quest_card [DecidableEq V] (hB : S.TSet B) (h : (S.quest B A).Ans r y G) :
    (G \ A).card + S.cops B A ≤ S.share B A := by
  classical
  have h1 := h.1
  rw [quest_val6] at h1
  have h2 : (G \ A).card + S.cops B A ≤ (S.quest B A).cost G := by
    have a1 : S.cops B A ≤ ((S.quest B A).ams.filter fun x => S.org x ∈ A).card := by
      have : S.cops B A = (B.filter fun x => (S.res B).Wall x ∧ S.org x ∈ A).card := by
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        unfold dem
        split_ifs <;> rfl
      rw [this]
      refine Finset.card_le_card fun x hx => ?_
      obtain ⟨b1, b2⟩ := Finset.mem_filter.1 hx
      refine Finset.mem_filter.2 ⟨mem_ams.2 ⟨b1, ?_⟩, b2.2⟩
      show 0 < S.am x + S.dem B A x
      rw [dem_eq_one b2.1 b2.2]
      omega
    have a2 : (G \ A) ⊆ (S.quest B A).loose G ∪
        ((S.quest B A).ams.filter fun x => ¬ S.org x ∈ A).image S.org := by
      intro a ha
      obtain ⟨b1, b2⟩ := Finset.mem_sdiff.1 ha
      by_cases hc : ∃ x ∈ (S.quest B A).ams, S.org x = a
      · obtain ⟨x, hx, rfl⟩ := hc
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hx, b2⟩))
      · exact Finset.mem_union_left _ (mem_loose.2 ⟨b1, fun x hx e => hc ⟨x, hx, e⟩⟩)
    have a3 := (Finset.card_le_card a2).trans (Finset.card_union_le _ _)
    have a4 := (Finset.card_image_le (s := (S.quest B A).ams.filter fun x => ¬ S.org x ∈ A) (f := S.org))
    have a5 := Finset.card_filter_add_card_filter_not (s := (S.quest B A).ams) fun x => S.org x ∈ A
    unfold cost
    omega
  unfold share
  omega

/-- **The cut step is right**: `A` together with answers for the components is an answer for `S` -/
theorem Ans.cut [DecidableEq V] (hS : S.OK) (hE : S.Exact) (hd : d ∈ S.A) (hv : S.val6 = 18 * k + 6)
    (hQ : S.CutOK d Q A) (hc : S.Cheap k Q A) (he : ∀ C ∈ S.comps (S.A \ Q), e C ∈ C ∧ (d ∈ C → e C ∈ S.tri d))
    (hG : ∀ C ∈ S.comps (S.A \ Q), (S.quest C A).Ans r (e C) (g C)) :
    S.Ans r d (A ∪ (S.comps (S.A \ Q)).biUnion g) := by
  have h := hS.glued
  have tY : S.TSet (S.A \ Q) := TSet.compl h hQ.ts
  have hC := fun C hC => comp_tset (C := C) h tY hC
  refine Got.ans hS hE ?_ ?_
  · refine Got.glue (Ps := S.comps (S.A \ Q)) (g := g) (e := e) (u := fun _ _ => 0) (v := fun C => S.dem C A) hS hd
      ⟨hQ.ts, hC, fun C h1 C' h2 h3 => comp_disj h tY h1 h2 h3, fun C h1 => ?_, fun x hx => ?_,
        fun C h1 => (he C h1).1, fun C h1 => (he C h1).2⟩ hQ
      (fun C h1 => quest_ok hS (hC C h1) (comp_conn h tY h1)) (fun C h1 => (hG C h1).got)
      Finset.subset_union_left fun C h1 => (Finset.subset_biUnion_of_mem g h1).trans Finset.subset_union_right
    · exact Finset.disjoint_left.2 fun x h2 h3 => (Finset.mem_sdiff.1 (comp_sub h tY h1 h3)).2 h2
    · by_cases hxQ : x ∈ Q
      · exact Or.inl hxQ
      · exact Or.inr (comp_cover h tY (Finset.mem_sdiff.2 ⟨hx, hxQ⟩))
  · have h1 : A ∪ (S.comps (S.A \ Q)).biUnion g ⊆ A ∪ (S.comps (S.A \ Q)).biUnion fun C => g C \ A := by
      intro a ha
      by_cases haA : a ∈ A
      · exact Finset.mem_union_left _ haA
      obtain ⟨C, h2, h3⟩ := Finset.mem_biUnion.1 ((Finset.mem_union.1 ha).resolve_left haA)
      exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨C, h2, Finset.mem_sdiff.2 ⟨h3, haA⟩⟩)
    have h2 := ((Finset.card_le_card h1).trans (Finset.card_union_le _ _)).trans
      (Nat.add_le_add_left Finset.card_biUnion_le _)
    have h3 := Finset.sum_le_sum fun C h1 => quest_card (hC C h1) (hG C h1)
    rw [Finset.sum_add_distrib] at h3
    unfold Cheap at hc
    omega

/-! ## A part with one link to the rest -/

/-- the weight with `m` more demands on the wall `y` -/
theorem val6_wish {m : ℕ} (hy : y ∈ S.A) : (S.more (wishAt y m) fun _ => 0).val6 = S.val6 + 6 * m := by
  rw [val6_more, wishAt_sum hy, Finset.sum_const_zero]
  omega

/-- the weight with `m` more demands at the start of the wall `y` -/
theorem val6_pin {m : ℕ} (hy : y ∈ S.A) : (S.more (fun _ => 0) (wishAt y m)).val6 = S.val6 + 12 * m := by
  rw [val6_more, wishAt_sum hy, Finset.sum_const_zero]
  omega

/-- the two complexes of the step with one link: the rest, with `m` demands on its side of the link -/
theorem link_ok (hS : S.OK) (hB : S.TSet B) (hx : S.exits B = {x}) (m : ℕ) :
    ((S.res (S.A \ B)).more (wishAt (S.lk x) m) fun _ => 0).OK := by
  have h := hS.glued
  have hx1 : x ∈ S.exits B := hx ▸ Finset.mem_singleton_self x
  obtain ⟨hxB, hxl, -⟩ := mem_exits.1 hx1
  obtain ⟨_, _, hP⟩ := id hS
  refine part_ok hS (TSet.compl h hB) (one_exit_conn h hP.conn (TSet.compl h hB) (one_exit_compl h hx)) ?_
    fun _ _ h => absurd h (Nat.lt_irrefl 0)
  intro p _ hp hl
  rw [wishAt_eq hp] at hl
  have h4 : S.lk (S.lk x) ∈ S.A \ B := hl.2.1
  rw [h.lk2 x hxl.1] at h4
  exact (Finset.mem_sdiff.1 h4).2 hxB

/-- and the part itself, with `m` demands at a wall -/
theorem link_ok' (hS : S.OK) (hB : S.TSet B) (hx : S.exits B = {x}) {w : D} (hw : (S.res B).Wall w) (m : ℕ) :
    ((S.res B).more (fun _ => 0) (wishAt w m)).OK := by
  obtain ⟨_, _, hP⟩ := id hS
  refine part_ok hS hB (one_exit_conn hS.glued hP.conn hB hx) (fun _ _ h => absurd h (Nat.lt_irrefl 0)) ?_
  intro p _ hp
  rw [wishAt_eq hp]
  exact hw.2

/-- **The step with one link is right.** First an answer `G₂` for the rest, with `m` demands on its side of the
link. If `m = 1`, a vertex of `G₂` lies in `B`; a wall `w` of `B` starts there. The part `B` gets `m` demands at
this vertex. The two answers have it in common. -/
theorem Ans.link [DecidableEq V] {i j m : ℕ} {w e₁ e₂ : D} {G₁ G₂ : Finset V} (hS : S.OK) (hE : S.Exact)
    (hd : d ∈ S.A) (hB : S.TSet B) (hx : S.exits B = {x}) (hm : m ≤ 1)
    (h2 : (S.res (S.A \ B)).val6 + 6 * m = 18 * j + 6) (h1 : (S.res B).val6 + 12 * m = 18 * (i + m) + 6)
    (he₁ : e₁ ∈ B) (hd₁ : d ∈ B → e₁ ∈ S.tri d) (he₂ : e₂ ∈ S.A \ B) (hd₂ : d ∈ S.A \ B → e₂ ∈ S.tri d)
    (hw : (S.res B).Wall w) (hG₂ : ((S.res (S.A \ B)).more (wishAt (S.lk x) m) fun _ => 0).Ans r e₂ G₂)
    (hwG : 0 < m → S.org w ∈ G₂) (hG₁ : ((S.res B).more (fun _ => 0) (wishAt w m)).Ans r e₁ G₁) :
    S.Ans r d (G₁ ∪ G₂) := by
  classical
  have h := hS.glued
  have hx1 : x ∈ S.exits B := hx ▸ Finset.mem_singleton_self x
  obtain ⟨hxB, hxl, hxo⟩ := mem_exits.1 hx1
  have htQ : S.lk x ∈ S.A \ B := Finset.mem_sdiff.2 ⟨hxl.2.1, hxo⟩
  have hdis : Disjoint B (S.A \ B) := Finset.disjoint_sdiff
  have ne : B ≠ S.A \ B := fun e => (Finset.mem_sdiff.1 (e ▸ hxB)).2 hxB
  have hv := h.val6_split hB
  rw [hx, Finset.card_singleton] at hv
  have c1 : G₁.card ≤ i + m := hG₁.card_le (by rw [val6_pin (S := S.res B) hw.1]; omega)
  have c2 : G₂.card ≤ j := hG₂.card_le (by rw [val6_wish (S := S.res (S.A \ B)) htQ]; omega)
  have c3 : m ≤ (G₁ ∩ G₂).card := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · omega
    have c4 := hG₁.got.pin (link_ok' hS hB hx hw m) hw.1 (by
      show 0 < S.am w + wishAt w m w
      rw [wishAt_self]
      omega)
    exact hm.trans (Finset.card_pos.2 ⟨S.org w, Finset.mem_inter.2 ⟨c4, hwG h0⟩⟩)
  have c4 : (G₁ ∪ G₂).card + (G₁ ∩ G₂).card = G₁.card + G₂.card := Finset.card_union_add_card_inter G₁ G₂
  refine Got.ans hS hE ?_ (by omega)
  let u : Finset D → D → ℕ := fun C => if C = B then fun _ => 0 else wishAt (S.lk x) m
  let v : Finset D → D → ℕ := fun C => if C = B then wishAt w m else fun _ => 0
  let g : Finset D → Finset V := fun C => if C = B then G₁ else G₂
  let e : Finset D → D := fun C => if C = B then e₁ else e₂
  have u1 : u B = fun _ => 0 := ite_eq_left rfl
  have u2 : u (S.A \ B) = wishAt (S.lk x) m := ite_eq_right ne.symm
  have v1 : v B = wishAt w m := ite_eq_left rfl
  have v2 : v (S.A \ B) = fun _ => 0 := ite_eq_right ne.symm
  have g1 : g B = G₁ := ite_eq_left rfl
  have g2 : g (S.A \ B) = G₂ := ite_eq_right ne.symm
  have r1 : e B = e₁ := ite_eq_left rfl
  have r2 : e (S.A \ B) = e₂ := ite_eq_right ne.symm
  have two : ∀ {p : Finset D → Prop}, p B → p (S.A \ B) → ∀ C ∈ ({B, S.A \ B} : Finset (Finset D)), p C := by
    intro p h1 h2 C hC
    rcases Finset.mem_insert.1 hC with rfl | hC
    · exact h1
    · exact (Finset.mem_singleton.1 hC) ▸ h2
  refine Got.glue (Q := ∅) (A := ∅) (Ps := {B, S.A \ B}) (e := e) (u := u) (v := v) (g := g) hS hd
    ⟨⟨by simp, by simp⟩, two hB (TSet.compl h hB), two (two (fun h => absurd rfl h) fun _ => hdis)
      (two (fun _ => hdis.symm) fun h => absurd rfl h), fun C _ => Finset.disjoint_empty_left C, fun y hy => ?_,
      two (by rw [r1]; exact he₁) (by rw [r2]; exact he₂), two (by rw [r1]; exact hd₁) (by rw [r2]; exact hd₂)⟩
    ⟨⟨by simp, by simp⟩, by simp, by simp, by simp⟩ ?_ ?_ (Finset.empty_subset _) ?_
  · refine Or.inr ?_
    by_cases hyB : y ∈ B
    · exact ⟨B, Finset.mem_insert_self _ _, hyB⟩
    · exact ⟨S.A \ B, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), Finset.mem_sdiff.2 ⟨hy, hyB⟩⟩
  · exact two (by rw [u1, v1]; exact link_ok' hS hB hx hw m) (by rw [u2, v2]; exact link_ok hS hB hx m)
  · exact two (by rw [u1, v1, r1, g1]; exact hG₁.got) (by rw [u2, v2, r2, g2]; exact hG₂.got)
  · exact two (by rw [g1]; exact Finset.subset_union_left) (by rw [g2]; exact Finset.subset_union_right)

/-- **The wall `w`** of the last lemma -/
theorem link_end {m : ℕ} {e₂ : D} {G₂ : Finset V} (hS : S.OK) (hB : S.TSet B) (hx : S.exits B = {x})
    (hG₂ : ((S.res (S.A \ B)).more (wishAt (S.lk x) m) fun _ => 0).Ans r e₂ G₂) :
    ∃ w, (S.res B).Wall w ∧ (0 < m → S.org w ∈ G₂) := by
  have h := hS.glued
  have hx1 : x ∈ S.exits B := hx ▸ Finset.mem_singleton_self x
  obtain ⟨hxB, hxl, hxo⟩ := mem_exits.1 hx1
  obtain ⟨_, _, hP⟩ := id hS
  obtain ⟨_, _, hR⟩ := hP.part hB (one_exit_conn h hP.conn hB hx)
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · exact ⟨x, ⟨hxB, fun hl => hxo hl.2.1⟩, fun h1 => absurd h1 (by omega)⟩
  have h4 := hG₂.got.wish (link_ok hS hB hx m) (Finset.mem_sdiff.2 ⟨hxl.2.1, hxo⟩) (by
    show 0 < S.dm (S.lk x) + wishAt (S.lk x) m (S.lk x)
    rw [wishAt_self]
    omega)
  have h3 : S.org (S.lk x) ∈ G₂ ∨ S.dst (S.lk x) ∈ G₂ := h4
  rw [h.org_lk hxl, show S.dst (S.lk x) = S.org x from h.org_back hxl] at h3
  rcases h3 with h3 | h3
  · obtain ⟨w, hw, hwp⟩ := hR.name_has_wall (x := S.nx x) (hB.2 x hxB)
    exact ⟨w, hw, fun _ => (show S.org w = S.org (S.nx x) from hwp).symm ▸ h3⟩
  · obtain ⟨w, hw, hwp⟩ := hR.name_has_wall (x := x) hxB
    exact ⟨w, hw, fun _ => (show S.org w = S.org x from hwp).symm ▸ h3⟩

/-! ## All steps together -/

/-- there are answers for all complexes with fewer triangles than `n` darts have -/
def Smaller (D V : Type) [DecidableEq D] (n : ℕ) : Prop :=
  ∀ (r : Rule V) (P : Reg D V), P.OK → P.A.card < n → ∀ e ∈ P.A, ∃ G, P.Ans r e G

/-- a root for every part -/
theorem exists_roots (h : S.Glued) (d : D) (P : Finset D → Prop) (hP : ∀ C, P C → C.Nonempty) :
    ∃ e : Finset D → D, ∀ C, P C → e C ∈ C ∧ (d ∈ C → e C ∈ S.tri d) := by
  have : ∀ C, ∃ e, P C → e ∈ C ∧ (d ∈ C → e ∈ S.tri d) := by
    intro C
    by_cases hC : P C
    · obtain ⟨e, h1, h2⟩ := exists_wanted d (hP C hC)
      exact ⟨e, fun _ => ⟨h1, fun h3 => by rw [h2 h3]; exact mem_tri_self⟩⟩
    · exact ⟨d, fun h1 => absurd h1 hC⟩
  choose e he using this
  exact ⟨e, he⟩

/-- the step with one link -/
theorem solve_link (hS : S.OK) (hE : S.Exact) (hd : d ∈ S.A) (hv : S.val6 = 18 * k + 6)
    (ih : Smaller D V S.A.card) (hB : S.TSet B) (hne : B.Nonempty) (hBA : B ≠ S.A)
    (h1 : (S.exits B).card ≤ 1) : ∃ G, S.Ans r d G := by
  classical
  have h := hS.glued
  obtain ⟨_, _, hP⟩ := id hS
  have hQt : S.TSet (S.A \ B) := TSet.compl h hB
  have h0 : 0 < (S.exits B).card := Finset.card_pos.2 (hP.conn.exit hB hne hBA)
  -- the case of two weights that fit
  have key : ∀ {B : Finset D} {x : D} {i j m : ℕ}, S.TSet B → S.exits B = {x} → m ≤ 1 →
      (S.res (S.A \ B)).val6 + 6 * m = 18 * j + 6 → (S.res B).val6 + 12 * m = 18 * (i + m) + 6 →
      ∃ G, S.Ans r d G := by
    intro B x i j m hB hx hm k2 k1
    have hx1 : x ∈ S.exits B := hx ▸ Finset.mem_singleton_self x
    obtain ⟨hxB, hxl, hxo⟩ := mem_exits.1 hx1
    have htQ : S.lk x ∈ S.A \ B := Finset.mem_sdiff.2 ⟨hxl.2.1, hxo⟩
    obtain ⟨e₂, a1, a2⟩ := exists_wanted d (B := S.A \ B) ⟨S.lk x, htQ⟩
    obtain ⟨e₁, b1, b2⟩ := exists_wanted d (B := B) ⟨x, hxB⟩
    have s2 : (S.A \ B).card < S.A.card := Finset.card_lt_card
      (Finset.ssubset_iff_of_subset Finset.sdiff_subset |>.2 ⟨x, hxl.1, fun h3 => (Finset.mem_sdiff.1 h3).2 hxB⟩)
    have s1 : B.card < S.A.card := Finset.card_lt_card
      (Finset.ssubset_iff_of_subset hB.1 |>.2 ⟨S.lk x, hxl.2.1, hxo⟩)
    obtain ⟨G₂, hG₂⟩ := ih r _ (link_ok hS hB hx m) s2 e₂ a1
    obtain ⟨w, hw, hwG⟩ := link_end hS hB hx hG₂
    obtain ⟨G₁, hG₁⟩ := ih r _ (link_ok' hS hB hx hw m) s1 e₁ b1
    exact ⟨_, Ans.link hS hE hd hB hx hm k2 k1 b1 (fun h3 => by rw [b2 h3]; exact mem_tri_self) a1
      (fun h3 => by rw [a2 h3]; exact mem_tri_self) hw hG₂ hwG hG₁⟩
  obtain ⟨x, hx⟩ := Finset.card_eq_one.1 (show (S.exits B).card = 1 by omega)
  have h3 : (S.res B).val6 + (S.res (S.A \ B)).val6 = S.val6 + 6 * (S.exits B).card := h.val6_split hB
  rw [hx, Finset.card_singleton, hv] at h3
  obtain ⟨b, hb⟩ := (h.res hB).six_dvd
  obtain ⟨q, hq⟩ := (h.res hQt).six_dvd
  rcases (by omega : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2) with h5 | h5 | h5
  · -- the two sides are exchanged
    refine key (i := q / 3) (j := b / 3) (m := 1) hQt (one_exit_compl h hx) le_rfl ?_ (by omega)
    rw [Finset.sdiff_sdiff_eq_self hB.1]
    omega
  · exact key (i := b / 3) (j := q / 3) (m := 0) hB hx (Nat.zero_le 1) (by omega) (by omega)
  · exact key (i := b / 3) (j := q / 3) (m := 1) hB hx le_rfl (by omega) (by omega)

/-- **If one of the three steps applies to `S`, there is an answer** -/
theorem Red0.solve (hS : S.OK) (hE : S.Exact) (hd : d ∈ S.A) (hv : S.val6 = 18 * k + 6)
    (ih : Smaller D V S.A.card) (hR : S.Red0 d k) : ∃ G, S.Ans r d G := by
  classical
  have h := hS.glued
  rcases hR with hA | ⟨B, h1, h2, h3, h4⟩ | ⟨Q, A, h1, -, -, h2, h3⟩
  · obtain ⟨T, k1, G, k2, k3⟩ := one_triangle (r := r) hS hd hA k hv.le
    exact ⟨G, Got.ans hS hE ⟨T, k1, k3⟩ (by omega)⟩
  · exact solve_link hS hE hd hv ih h1 h2 h3 h4
  · have tY : S.TSet (S.A \ Q) := TSet.compl h h2.ts
    obtain ⟨e, he⟩ := exists_roots h d (fun C => C ∈ S.comps (S.A \ Q)) fun C hC => (comp_conn h tY hC).1
    have hlt : (S.A \ Q).card < S.A.card := by
      obtain ⟨x, hx⟩ := h1.1
      exact Finset.card_lt_card (Finset.ssubset_iff_of_subset Finset.sdiff_subset |>.2
        ⟨x, h2.ts.1 hx, fun h3 => (Finset.mem_sdiff.1 h3).2 hx⟩)
    have hG : ∀ C, ∃ g, C ∈ S.comps (S.A \ Q) → (S.quest C A).Ans r (e C) g := by
      intro C
      by_cases hC : C ∈ S.comps (S.A \ Q)
      · obtain ⟨g, hg⟩ := ih r _ (quest_ok (A := A) hS (comp_tset h tY hC) (comp_conn h tY hC))
          ((Finset.card_le_card (comp_sub h tY hC)).trans_lt hlt) (e C) (he C hC).1
        exact ⟨g, fun _ => hg⟩
      · exact ⟨∅, fun h1 => absurd h1 hC⟩
    choose g hg using hG
    exact ⟨_, Ans.cut hS hE hd hv h2 h3 he hg⟩

/-- **If a reduction applies to `S` or to its mirror image, there is an answer.** The mirror image is needed only if
no step applies to `S` itself; then there is no demand at a vertex (`Base.no_am`), and answers can be mirrored -/
theorem Red.solve (hS : S.OK) (hE : S.Exact) (hd : d ∈ S.A) (hv : S.val6 = 18 * k + 6)
    (ih : Smaller D V S.A.card) (hR : S.Red d k) : ∃ G, S.Ans r d G := by
  by_cases h0 : S.Red0 d k
  · exact h0.solve hS hE hd hv ih
  have M : S.Base d k := ⟨hS, hE, hd, hv, h0⟩
  obtain ⟨ln, o, hP⟩ := id hS
  obtain ⟨G, hG⟩ := Red0.solve (r := r.mir) (S := S.mir) (hS.mir M.no_am) (hE.mir hP) hd
    ((val6_mir hS.glued).trans hv) ih (hR.resolve_left h0)
  exact ⟨G, hG.of_mir hS hE M.no_am hd⟩

end Reg
end Corners
