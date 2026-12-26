module

public import Corners.Core.Drop

/-! # Critical pairs, and what is left without the target

Definition 4.8 and Proposition 5.6(b). `c : a → b` is the wall of a
plain triangle `t = (z, a, b)` with apex `z`. Behind its link `pv c : z → a` lies `J = (z, a, p)`;
the vertex `p` is the *target*. `FFlag` is a flippable pair, `DFlag` a reflex pair.

For a reflex pair we take out `t`, `J`, and the plain triangles with apex `p`. The components of the
rest are again as described in `Windows` (`DFlag.windows`). -/

@[expose] public section

noncomputable section

namespace Corners
namespace Reg

open Finset

variable {D V : Type} [DecidableEq D] {S T : Reg D V} {r : Rule V} {d c : D} {k ν : ℕ} {x y : D}
  {z : V} {m : ℕ} {ρ : ℕ → D} {I : Finset ℕ} {t K : Finset D} {i j l : ℕ} {G : Finset V}

/-- the side `a → z` of the triangle `J` behind the link `z → a` of a plain triangle with the wall
`c` -/
def nb (S : Reg D V) (c : D) : D := S.lk (S.pv c)
/-- the third vertex `p` of `J` -/
def target (S : Reg D V) (c : D) : V := S.org (S.pv (S.nb c))

/-- A flippable pair: `t` is not the root, and `z a` is flippable. That `J` is a junction and not
the root follows from Lemma 4.7(a), see `FFlag.jn`. -/
structure FFlag (S : Reg D V) (d c : D) : Prop where
  wt : S.WT c
  nd : d ∉ S.tri c
  fl : S.Flp (S.pv c)

/-- A reflex pair: `t` is not the root, both of its links are reflex at `z`, `J` is a junction and
not the root, and the other neighbor of `t` is no junction or is the root. -/
structure DFlag (S : Reg D V) (d c : D) : Prop where
  wt : S.WT c
  nd : d ∉ S.tri c
  m1 : S.Mk (S.pv c)
  m2 : S.Mk (S.lk (S.nx c))
  jn : S.Jn (S.nb c)
  nj : d ∉ S.tri (S.nb c)
  free : ¬ (S.Jn (S.lk (S.nx c)) ∧ d ∉ S.tri (S.lk (S.nx c)))

/-! ## The vertices of a critical pair -/

section corners
variable (M : Min ν r S d k) (hc : S.WT c)
include M hc

theorem WT.nbA : S.nb c ∈ S.A := hc.2.2.2.1

theorem WT.nb_link : S.Link (S.nb c) := hc.2.2.symm M.glued

omit M in
theorem WT.lk_nb (h : S.Glued) : S.lk (S.nb c) = S.pv c := h.lk2 _ hc.2.2.1

theorem WT.org_nb : S.org (S.nb c) = S.org c := by
  have h := M.glued
  show S.org (S.lk (S.pv c)) = _
  rw [h.org_lk hc.2.2, h.dst_pv hc.1.1.1]

theorem WT.dst_nb : S.dst (S.nb c) = S.org (S.pv c) := M.glued.dst_lk hc.2.2

theorem WT.org_pv_nb : S.org (S.pv (S.nb c)) = S.target c := rfl

theorem WT.dst_pv_nb : S.dst (S.pv (S.nb c)) = S.org c := by
  rw [M.glued.dst_pv (x := S.nb c) hc.2.2.2.1, hc.org_nb M]

theorem WT.org_nx_nb : S.org (S.nx (S.nb c)) = S.org (S.pv c) := hc.dst_nb M

theorem WT.dst_nx_nb : S.dst (S.nx (S.nb c)) = S.target c := rfl

/-- If `J` is a junction, then `z`, `a`, `p` lie on three different boundary curves, and `b` on that
of `a`. -/
theorem WT.lines (hj : S.Jn (S.nb c)) {ln : V → ℕ} {o : ℕ} (hP : S.Piece ln o) :
    ln (S.org (S.nx c)) = ln (S.org c) ∧ ln (S.target c) ≠ ln (S.org c) ∧
      ln (S.target c) ≠ ln (S.org (S.pv c)) ∧ ln (S.org (S.pv c)) ≠ ln (S.org c) := by
  refine ⟨hP.wall c hc.1.1, ?_, ?_, ?_⟩
  · have h1 := M.two_lines hP (hj _ Reg.pv_mem_tri)
    rwa [hc.dst_pv_nb M, hc.org_pv_nb M] at h1
  · have h1 := M.two_lines hP (hj _ Reg.nx_mem_tri)
    rw [hc.org_nx_nb M, hc.dst_nx_nb M] at h1
    exact h1.symm
  · have h1 := M.two_lines hP hc.2.2
    rwa [M.glued.dst_pv hc.1.1.1] at h1

/-- the target is no vertex of the plain triangle -/
theorem WT.target_not (hj : S.Jn (S.nb c)) (hx : x ∈ S.tri c) : S.org x ≠ S.target c := by
  obtain ⟨ln, o, hP⟩ := M.ok
  obtain ⟨h1, h2, h3, _⟩ := hc.lines M hj hP
  intro e
  rcases Reg.mem_tri.1 hx with e1 | e1 | e1
  · exact h2 (by rw [← e, e1])
  · exact h2 (by rw [← e, e1, h1])
  · exact h3 (by rw [← e, e1])

/-- the link `z b` is not the side opposite `p` of a triangle in the fan of `p` -/
theorem WT.apart (hj : S.Jn (S.nb c)) (R : S.Row (S.target c) m ρ) (hi : i < m) :
    S.lk (S.nx c) ≠ S.nx (ρ i) := by
  intro e
  have h := M.glued
  obtain ⟨ln, o, hP⟩ := M.ok
  obtain ⟨h1, h2, h3, h4⟩ := hc.lines M hj hP
  have hiA := R.memA hi
  -- `ρ i` leads from `p` to `z`
  have e1 : S.dst (ρ i) = S.org (S.pv c) := by
    show S.org (S.nx (ρ i)) = _
    rw [← e, h.org_lk hc.2.1]
    rfl
  have e2 : S.lk (S.nx (S.nb c)) = ρ i := by
    have a1 := hj _ (Reg.nx_mem_tri (S := S) (x := S.nb c))
    refine M.no_double (a1.symm h) ?_ ?_ ?_
    · by_contra hn
      have := hP.wall (ρ i) ⟨hiA, hn⟩
      rw [e1, R.org_eq hi] at this
      exact h3 this.symm
    · rw [h.org_lk a1, R.org_eq hi, hc.dst_nx_nb M]
    · rw [h.dst_lk a1, e1, hc.org_nx_nb M]
  -- the fan of `z` closes up after three steps
  have hzA : S.pv c ∈ S.A := h.pvA hc.1.1.1
  obtain ⟨n, σ, Q⟩ := M.exists_row hzA
  obtain ⟨a, ha, ha'⟩ := (Q.mem _).1 ⟨hzA, rfl⟩
  have s : ∀ i < n, ∀ w, σ i = w → S.Link (S.pv w) → i + 1 < n ∧ σ (i + 1) = S.lk (S.pv w) := by
    rintro i hi w rfl hl
    have h5 : i + 1 < n := by
      by_contra hc
      obtain rfl : i = n - 1 := by omega
      exact Q.last.2 hl
    exact ⟨h5, (Q.step i h5).2⟩
  have hbA := hc.nbA M
  have k1 : S.pv (S.pv c) = S.nx c := h.pv_pv hc.1.1.1
  have k2 : S.pv (S.lk (S.nx c)) = ρ i := by rw [e, h.pv_nx hiA]
  have k3 : S.lk (ρ i) = S.nx (S.nb c) := by
    rw [← e2, h.lk2 _ (h.nxA _ hbA)]
  have k4 : S.pv (S.nx (S.nb c)) = S.nb c := h.pv_nx hbA
  obtain ⟨s1, s2⟩ := s a ha _ ha' (k1.symm ▸ hc.2.1)
  obtain ⟨s3, s4⟩ := s _ s1 _ s2 (by
    rw [k1, k2, ← e2]
    exact (hj _ Reg.nx_mem_tri).symm h)
  rw [k1, k2, k3] at s4
  obtain ⟨s5, s6⟩ := s _ s3 _ s4 (by rw [k4]; exact hc.nb_link M)
  rw [k4, hc.lk_nb h, ← ha'] at s6
  have := Q.index_inj s5 ha s6
  omega

end corners

/-! ## What is taken out for a reflex pair -/

/-- the place of `J` in the fan of the target -/
theorem WT.place (M : Min ν r S d k) (hc : S.WT c) (R : S.Row (S.target c) m ρ) :
    ∃ j < m, ρ j = S.pv (S.nb c) :=
  (R.mem _).1 ⟨M.glued.pvA (hc.nbA M), rfl⟩

section cut
variable (M : Min ν r S d k) (f : S.DFlag d c) (R : S.Row (S.target c) m ρ) (hj : j < m)
  (hjJ : ρ j = S.pv (S.nb c))
include M f R hj hjJ

theorem DFlag.nx_place : S.nx (ρ j) = S.nb c := by rw [hjJ, M.glued.nx_pv (f.wt.nbA M)]

theorem DFlag.pv_place : S.pv (ρ j) = S.nx (S.nb c) := by rw [hjJ, M.glued.pv_pv (f.wt.nbA M)]

theorem DFlag.tri_place : S.tri (ρ j) = S.tri (S.nb c) := by
  rw [hjJ, M.glued.tri_pv (f.wt.nbA M)]

theorem DFlag.not_pst : j ∉ S.pst m ρ := fun h1 => by
  have h2 := (mem_pst.1 h1).2.1.2
  rw [f.nx_place M R hj hjJ] at h2
  exact h2 (f.wt.nb_link M)

theorem DFlag.cut : S.Cut (S.target c) m ρ (insert j (S.pst m ρ)) (S.tri c) := by
  have h := M.glued
  have hcA := f.wt.1.1.1
  have hdis : ∀ x ∈ S.tri c, x ∉ S.band m ρ := by
    intro x hx hb
    obtain ⟨_, y, hy, e⟩ := (R.mem_band M).1 hb
    rw [h.tri_eq hcA hx] at hy
    exact f.wt.target_not M f.jn hy e
  refine ⟨R, fun i hi => ?_, h.tset_tri hcA, hdis, fun i hi hiI => ?_, fun i hi => ?_, ?_⟩
  · rcases mem_insert.1 hi with rfl | hi
    · exact hj
    · exact (mem_pst.1 hi).1
  · rw [mem_insert, not_or] at hiI
    rcases (R.cut M).out i hi hiI.2 with h1 | ⟨h1, _⟩
    · exact Or.inl h1
    · refine Or.inr ⟨h1, fun h2 => ?_⟩
      have hb := h.lk2 _ h1.1
      rcases mem_tri.1 h2 with e | e | e
      · exact f.wt.1.1.2 (e ▸ h1.symm h)
      · exact f.wt.apart M f.jn R hi (by rw [← e, hb])
      · refine hiI.1 (R.index_inj hi hj (h.nx_inj (R.memA hi) (R.memA hj) ?_))
        rw [f.nx_place M R hj hjJ, ← hb, e]
        rfl
  · rcases mem_insert.1 hi with rfl | hi
    · rw [f.nx_place M R hj hjJ]
      refine ⟨fun h1 => ?_, fun _ => ?_⟩
      · obtain ⟨_, _, _, h2, _⟩ := mem_wsh.1 h1
        exact h2.2 (f.wt.nb_link M)
      · rw [f.wt.lk_nb h]
        exact pv_mem_tri
    · obtain ⟨h1, h2⟩ := (R.cut M).inn i hi
      exact ⟨h1, fun h3 => (notMem_empty _ (h2 h3)).elim⟩
  · have key : ∀ x, S.Link x → S.lk x ∈ S.tri c → x ∉ S.band m ρ ∪ S.tri c →
        x = S.lk (S.nx c) := by
      intro x h1 h2 h3
      have hb := h.lk2 _ h1.1
      rcases mem_tri.1 h2 with e | e | e
      · exact (f.wt.1.1.2 (e ▸ h1.symm h)).elim
      · rw [← e, hb]
      · refine (h3 (mem_union_left _ (Reg.mem_band.2 ⟨j, hj, ?_⟩))).elim
        rw [← hb, e, f.tri_place M R hj hjJ]
        exact mem_tri_self
    intro x y hx hy hx' hy' hx2 hy2
    rw [key x hx hx' hx2, key y hy hy' hy2]

/-- the other neighbor of `t` is neither `t` nor a triangle of the fan of `p` -/
theorem DFlag.out_rest : S.lk (S.nx c) ∈ S.rest m ρ (S.tri c) := by
  have h := M.glued
  obtain ⟨ln, o, hP⟩ := M.ok
  have C := f.cut M R hj hjJ
  refine mem_rest.2 ⟨f.wt.2.1.2.1, fun h1 => ?_,
    hP.lk_not_mem_tri' f.wt.1.1.1 nx_mem_tri f.wt.2.1⟩
  obtain ⟨i, hi, h2⟩ := Reg.mem_band.1 h1
  refine f.wt.apart M f.jn R hi ((R.run M).eq_nx h hi h2 (f.wt.2.1.symm h) ?_)
  rw [h.lk2 _ f.wt.2.1.1]
  exact C.dis _ nx_mem_tri

theorem DFlag.pv_out : S.lk (S.pv c) ∈ S.band m ρ :=
  Reg.mem_band.2 ⟨j, hj, (f.tri_place M R hj hjJ).symm ▸ Reg.mem_tri_self⟩

/-- Every component has at least two links at `p` to the triangles taken out: by
Lemma 5.2, their number is even. -/
theorem DFlag.two (hx : x ∈ S.wind ρ (insert j (S.pst m ρ)) (S.tri c)) :
    2 ≤ ((brd m (insert j (S.pst m ρ))).filter fun p =>
      ρ p.2 ∈ S.lobe ρ (insert j (S.pst m ρ)) (S.tri c) x).card := by
  classical
  have h := M.glued
  obtain ⟨ln, o, hP⟩ := M.ok
  have C := f.cut M R hj hjJ
  set I := insert j (S.pst m ρ) with hI
  have hjI : j ∈ I := mem_insert_self _ _
  set B := S.lobe ρ I (S.tri c) x with hB
  have h1 : 2 ≤ (S.exits B).card :=
    M.two_exits (C.tset_lobe M (x := x)) ⟨x, Reg.Cut.lobe_self hx⟩ fun e =>
      (Reg.mem_wind.1 (Reg.Cut.lobe_sub (e.symm ▸ R.memA hj))).2.1 j hjI Reg.mem_tri_self
  -- the exits at `p`
  set P := (brd m I).filter fun p => ρ p.2 ∈ B with hP'
  set E := P.image fun p => S.gate ρ p.1 p.2 with hE
  have h2 : ∀ y ∈ S.exits B, y ∉ E → y = S.lk (S.nx c) := by
    intro y hy hyE
    obtain ⟨h3, h4, h5⟩ := Reg.mem_exits.1 hy
    have h6 := Reg.mem_wind.1 (Reg.Cut.lobe_sub h3)
    rcases C.lobe_exit M hx hy with h7 | ⟨a, b, h7, h8, h9⟩
    · have hb := h.lk2 _ h4.1
      rcases mem_tri.1 h7 with e | e | e
      · exact (f.wt.1.1.2 (e ▸ h4.symm h)).elim
      · rw [← e, hb]
      · refine (h6.2.1 j hjI ?_).elim
        rw [← hb, e, f.tri_place M R hj hjJ]
        exact Reg.mem_tri_self
    · exact (hyE (mem_image.2 ⟨(a, b), mem_filter.2 ⟨h7, h9⟩, h8.symm⟩)).elim
  obtain ⟨l1, l2, l3, l4⟩ := f.wt.lines M f.jn hP
  -- at `p` there is an even number of exits
  set φ : ℕ → ZMod 2 := fun n => if n = ln (S.target c) then 1 else 0 with hφ
  have p1 : φ (ln (S.target c)) = 1 := ite_eq_left rfl
  have p0 : ∀ n, n ≠ ln (S.target c) → φ n = 0 := fun n hn => ite_eq_right hn
  have h3 := Reg.cut_parity h (C.tset_lobe M (x := x)) hP.lab φ
  have h4 : ∀ y ∈ S.exits B, φ (ln (S.org y)) + φ (ln (S.org (S.nx y))) =
      if y ∈ E then 1 else 0 := by
    intro y hy
    obtain ⟨_, h5, _⟩ := Reg.mem_exits.1 hy
    split_ifs with hyE
    · obtain ⟨p, hp, e⟩ := mem_image.1 hyE
      have h6 := (mem_brd.1 (show (p.1, p.2) ∈ brd m I from (mem_filter.1 hp).1)).2.1
      have h7 := M.two_lines hP h5
      have h8 : S.org y = S.target c ∨ S.dst y = S.target c := by
        have e : (if p.2 = p.1 + 1 then ρ p.2 else S.pv (ρ p.2)) = y := e
        split_ifs at e
        · exact Or.inl (by rw [← e, R.org_eq h6])
        · exact Or.inr (by rw [← e, h.dst_pv (R.memA h6), R.org_eq h6])
      rcases h8 with h8 | h8
      · rw [h8] at h7
        have h7 : ln (S.target c) ≠ ln (S.org (S.nx y)) := h7
        rw [h8, p1, p0 _ h7.symm, add_zero]
      · rw [h8] at h7
        have h8 : S.org (S.nx y) = S.target c := h8
        rw [h8, p1, p0 _ h7, zero_add]
    · have e := h2 y hy hyE
      have e1 : S.org y = S.org (S.pv c) := by rw [e, h.org_lk f.wt.2.1]; rfl
      have e2 : S.org (S.nx y) = S.org (S.nx c) := by
        rw [e]
        exact h.dst_lk f.wt.2.1
      rw [e1, e2, l1, p0 _ l3.symm, p0 _ l2.symm, add_zero]
  have h5 : ((((S.exits B).filter fun y => y ∈ E).card : ℕ) : ZMod 2) = 0 := by
    rw [← h3, card_filter, Nat.cast_sum]
    refine sum_congr rfl fun y hy => ?_
    rw [h4 y hy]
    split_ifs <;> simp
  have h6 : 2 ∣ ((S.exits B).filter fun y => y ∈ E).card := (ZMod.natCast_eq_zero_iff _ 2).1 h5
  have h7 : ((S.exits B).filter fun y => y ∉ E).card ≤ 1 := card_le_one.2 fun a ha b hb => by
    obtain ⟨a1, a2⟩ := mem_filter.1 ha
    obtain ⟨b1, b2⟩ := mem_filter.1 hb
    rw [h2 a a1 a2, h2 b b1 b2]
  have h8 := card_filter_add_card_filter_not (s := S.exits B) (fun y => y ∈ E)
  have h9 : ((S.exits B).filter fun y => y ∈ E).card ≤ P.card :=
    (card_le_card fun y hy => (mem_filter.1 hy).2).trans card_image_le
  omega

/-- the triangle `J` does not count for its vertex `p`, since it has no wall -/
theorem DFlag.not_heavy : j ∉ S.heavy m ρ := fun h1 => by
  have key : ∀ x ∈ S.tri (ρ j), S.Link x := fun x hx => f.jn x (f.tri_place M R hj hjJ ▸ hx)
  rcases R.heavy_cases M h1 with ⟨a1, -⟩ | ⟨a1, -⟩ | ⟨a1, -⟩
  · exact a1.1.2 (key _ nx_mem_tri)
  · exact a1.2 (key _ mem_tri_self)
  · exact a1.2 (key _ pv_mem_tri)

theorem DFlag.fan : S.FanCut (S.target c) m ρ (insert j (S.heavy m ρ)) (S.tri c) := by
  have C := f.cut M R hj hjJ
  refine ⟨R, fun i hi => ?_, C.ts, C.dis⟩
  rcases mem_insert.1 hi with rfl | hi
  · exact hj
  · exact (mem_heavy.1 hi).1

/-- a triangle that counts for `p` is not a neighbor of `t` behind the side opposite `p` -/
theorem DFlag.heavy_opp (hl : l ∈ S.heavy m ρ) (h1 : S.Link (S.nx (ρ l))) : S.lk (S.nx (ρ l)) ∉ S.tri c := by
  have h := M.glued
  have hlm := (mem_heavy.1 hl).1
  intro h2
  have hb := h.lk2 _ h1.1
  rcases mem_tri.1 h2 with e | e | e
  · exact f.wt.1.1.2 (e ▸ h1.symm h)
  · exact f.wt.apart M f.jn R hlm (by rw [← e, hb])
  · refine f.not_heavy M R hj hjJ ?_
    rwa [← R.index_inj hlm hj (h.nx_inj (R.memA hlm) (R.memA hj) (by
      rw [f.nx_place M R hj hjJ, ← hb, e]
      rfl))]

/-- **`t`, `J` and all triangles that count for `p` are taken out**, and `p` becomes a guard. The triangle `t` is
supported by `J` and by its other neighbor -/
theorem DFlag.count : S.Count d k (S.taken ρ (insert j (S.heavy m ρ)) (S.tri c)) (S.target c)
    (insert j (S.heavy m ρ)).card {S.nb c, S.pv c} := by
  classical
  have h := M.glued
  have F := f.fan M R hj hjJ
  have hcA := f.wt.1.1.1
  have hnj := f.not_heavy M R hj hjJ
  have hjA := R.memA hj
  set J := insert j (S.heavy m ρ) with hJ
  set Q := S.taken ρ J (S.tri c) with hQd
  have hjJ' : j ∈ J := mem_insert_self _ _
  have hQ : ∀ {x}, x ∈ Q → (∃ l ∈ S.heavy m ρ, x ∈ S.tri (ρ l)) ∨ x ∈ S.tri (ρ j) ∨ x ∈ S.tri c := by
    intro x hx
    rcases mem_taken.1 hx with ⟨l, hl, h1⟩ | h1
    · rcases mem_insert.1 hl with rfl | hl
      · exact Or.inr (Or.inl h1)
      · exact Or.inl ⟨l, hl, h1⟩
    · exact Or.inr (Or.inr h1)
  have hcQ : ∀ {x}, x ∈ S.tri c → x ∈ Q := fun hx => mem_taken.2 (Or.inr hx)
  have hnb : S.nb c ∈ S.tri (ρ j) := f.nx_place M R hj hjJ ▸ nx_mem_tri
  have hnbQ : S.nb c ∈ Q := mem_taken.2 (Or.inl ⟨j, hjJ', hnb⟩)
  have hlj : ∀ x ∈ S.tri (ρ j), S.Link x := fun x hx => f.jn x (f.tri_place M R hj hjJ ▸ hx)
  -- the other neighbor of `t` is not taken out
  have hout : S.lk (S.nx c) ∉ Q := by
    have h1 := mem_rest.1 (f.out_rest M R hj hjJ)
    intro h2
    rcases mem_taken.1 h2 with ⟨l, hl, h3⟩ | h3
    · exact h1.2.1 (Reg.mem_band.2 ⟨l, F.sub l hl, h3⟩)
    · exact h1.2.2 h3
  have hpvl : S.lk (S.pv c) = S.nb c := rfl
  have hnbl : S.lk (S.nb c) = S.pv c := f.wt.lk_nb h
  have ne1 : S.pv c ∉ S.tri (ρ j) := fun h1 => F.dis _ pv_mem_tri (Reg.mem_band.2 ⟨j, hj, h1⟩)
  refine ⟨⟨⟨c, hcQ mem_tri_self⟩, S.pv c, h.pvA hcA, Or.inr (Or.inr ⟨f.wt.2.2, ?_⟩)⟩,
    ⟨F.tset M, fun x hx => ?_, fun x hx h0 => ?_, fun x hx h0 => ?_⟩, ⟨ρ 0, R.memA R.pos, R.org_eq R.pos⟩,
    F.val M ?_, ?_, fun x hx => ?_⟩
  · -- the set is the third one in `Tries`
    show Q = S.tri (S.pv c) ∪ S.tri (S.nb c) ∪ S.full (S.target c)
    rw [h.tri_pv hcA, ← R.heavy_full M, ← f.tri_place M R hj hjJ, hQd, taken, hJ, biUnion_insert]
    ext x
    simp only [mem_union]
    tauto
  · -- `p` hits everything but `t`
    rcases hQ hx with ⟨l, hl, h1⟩ | h1 | h1
    · exact Or.inl (R.hit_z M (mem_heavy.1 hl).1 h1)
    · exact Or.inl (R.hit_z M hj h1)
    · have e := h.tri_eq hcA h1
      refine Or.inr ⟨fun h2 => f.nd (e ▸ h2), M.no_leaf x, Or.inr ⟨S.pv c, ?_, f.m1, ?_, ?_, ?_⟩⟩
      · rw [e]
        exact pv_mem_tri
      · show S.Mk (S.lk (S.pv (S.pv c)))
        rw [h.pv_pv hcA]
        exact f.m2
      · exact Or.inl ⟨hnbQ, R.hit_z M hj hnb⟩
      · show S.Sure d Q _ (S.lk (S.pv (S.pv c)))
        rw [h.pv_pv hcA]
        refine Or.inr ⟨mem_sdiff.2 ⟨f.wt.2.1.2.1, hout⟩, ?_⟩
        by_cases h2 : d ∈ S.tri (S.lk (S.nx c))
        · exact Or.inl h2
        · exact Or.inr (TSet.leaf_out h (F.tset M) (hcQ nx_mem_tri) f.wt.2.1 hout fun h3 => f.free ⟨h3, h2⟩)
  · -- the demands
    rcases hQ hx with ⟨l, hl, h1⟩ | h1 | h1
    · exact R.heavy_ok M hl h1 h0
    · exact absurd (M.dm_link (hlj x h1)) (by omega)
    · exact absurd (f.wt.dm h h1) (by omega)
  · exact absurd h0 (by rw [M.no_am x ((F.tset M).1 hx)]; omega)
  · -- the weight
    have e1 : S.gain Q (S.nx (ρ j)) = 1 := by
      unfold gain
      rw [f.nx_place M R hj hjJ, M.dm_link (f.wt.nb_link M), ite_eq_left (f.wt.nb_link M), hnbl,
        ite_eq_right fun h1 => h1.2 (hcQ pv_mem_tri)]
      norm_num
    have e2 : S.gain Q c = 4 := by
      unfold gain
      rw [f.wt.1.2, ite_eq_right f.wt.1.1.2, ite_eq_right fun h1 => f.wt.1.1.2 h1.1]
      norm_num
    have e3 : S.gain Q (S.nx c) = -2 := by
      unfold gain
      rw [M.dm_link f.wt.2.1, ite_eq_left f.wt.2.1, ite_eq_left ⟨f.wt.2.1, hout⟩]
      norm_num
    have e4 : S.gain Q (S.pv c) = 1 := by
      unfold gain
      rw [M.dm_link f.wt.2.2, ite_eq_left f.wt.2.2, ite_eq_right fun h1 => h1.2 hnbQ]
      norm_num
    rw [Eul.sum_tri h hcA, e2, e3, e4, hJ, sum_insert hnj, ← hJ, ← hQd, e1, M.dm_link (hlj _ mem_tri_self),
      M.dm_link (hlj _ pv_mem_tri), sum_congr rfl fun l hl => R.heavy_six M F hl (f.heavy_opp M R hj hjJ hl),
      sum_const, nsmul_eq_mul, card_insert_of_notMem hnj]
    push_cast
    ring
  · -- the links
    have h1 : (Q.filter fun x => S.Link x) \ {S.nb c, S.pv c} ⊆
        ((S.heavy m ρ).biUnion fun l => (S.tri (ρ l)).filter fun x => S.Link x) ∪
          {ρ j, S.pv (ρ j), S.nx c} := by
      intro x hx
      obtain ⟨h2, h3⟩ := mem_sdiff.1 hx
      obtain ⟨h2, h4⟩ := mem_filter.1 h2
      rw [mem_insert, mem_singleton, not_or] at h3
      rw [mem_union, mem_insert, mem_insert, mem_singleton]
      rcases hQ h2 with ⟨l, hl, h5⟩ | h5 | h5
      · exact Or.inl (mem_biUnion.2 ⟨l, hl, mem_filter.2 ⟨h5, h4⟩⟩)
      · rcases mem_tri.1 h5 with e | e | e
        · exact Or.inr (Or.inl e)
        · exact absurd (e.trans (f.nx_place M R hj hjJ)) h3.1
        · exact Or.inr (Or.inr (Or.inl e))
      · rcases mem_tri.1 h5 with e | e | e
        · exact absurd (e ▸ h4) f.wt.1.1.2
        · exact Or.inr (Or.inr (Or.inr e))
        · exact absurd e h3.2
    have h2 := card_biUnion_le_card_mul (S.heavy m ρ) (fun l => (S.tri (ρ l)).filter fun x => S.Link x) 2
      fun l hl => R.heavy_links M hl
    have h3 := (card_le_card h1).trans (card_union_le _ _)
    have h4 : ({ρ j, S.pv (ρ j), S.nx c} : Finset D).card ≤ 3 := card_le_three
    rw [card_insert_of_notMem hnj]
    omega
  · rw [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · rw [hnbl]
      exact hcQ pv_mem_tri
    · exact hnbQ

/-- **No loaded wall ends at the target `p`** -/
theorem DFlag.quiet : S.dm (ρ 0) = 0 ∧ S.dm (S.pv (ρ (m - 1))) = 0 := by
  have h := M.glued
  have F := f.fan M R hj hjJ
  have B := f.count M R hj hjJ
  have hnj := f.not_heavy M R hj hjJ
  have hjA := R.memA hj
  have hl : m - 1 < m := by have := R.pos; omega
  have key : ∀ i ∈ S.heavy m ρ, ¬ (0 ∈ insert j (S.heavy m ρ) ∨ m - 1 ∈ insert j (S.heavy m ρ)) := by
    intro i hi h1
    have h2 : (insert j (S.heavy m ρ)).card = 1 := by
      refine F.ends M B (fun l hl => ?_) (fun l hl he => ?_) h1
      · have hnb : S.nb c ∈ S.tri (ρ j) := f.nx_place M R hj hjJ ▸ nx_mem_tri
        have e : ∀ x ∈ S.tri (ρ l), x ≠ S.nx (ρ l) → x ∉ ({S.nb c, S.pv c} : Finset D) := by
          intro x hx hne hc
          rw [mem_insert, mem_singleton] at hc
          rcases hc with rfl | rfl
          · have := (R.run M).uniq h hl hj hx hnb
            subst this
            exact hne (f.nx_place M R hj hjJ).symm
          · exact F.dis _ pv_mem_tri (Reg.mem_band.2 ⟨l, hl, hx⟩)
        exact ⟨e _ mem_tri_self (h.nx1 _ (R.memA hl)).symm, e _ pv_mem_tri (h.nx_ne_pv (R.memA hl)).symm⟩
      · rcases mem_insert.1 hl with rfl | hl
        · exfalso
          have hw : ∀ x ∈ S.tri (ρ l), ¬ S.Wall x := fun x hx h1 =>
            h1.2 (f.jn x (f.tri_place M R hj hjJ ▸ hx))
          rcases he with rfl | rfl
          · exact hw _ mem_tri_self R.first
          · exact hw _ pv_mem_tri R.last
        · exact f.heavy_opp M R hj hjJ hl
    rw [card_insert_of_notMem hnj] at h2
    have := card_pos.2 ⟨i, hi⟩
    omega
  constructor
  · by_contra h0
    have h1 : 0 ∈ S.heavy m ρ := mem_heavy.2 ⟨R.pos, Or.inr (Or.inl (Nat.pos_of_ne_zero h0))⟩
    exact key _ h1 (Or.inl (mem_insert_of_mem h1))
  · by_contra h0
    have h1 : m - 1 ∈ S.heavy m ρ := mem_heavy.2 ⟨hl, Or.inr (Or.inr (Nat.pos_of_ne_zero h0))⟩
    exact key _ h1 (Or.inr (mem_insert_of_mem h1))

theorem DFlag.heavy_pst : S.heavy m ρ = S.pst m ρ :=
  R.heavy_pst M (f.quiet M R hj hjJ).1 (f.quiet M R hj hjJ).2

/-- **Proposition 5.6(b).** Take out the plain triangles whose apex is the target `p`,
and `J` and `t`. The components of the rest are as described in `Windows`. The place of `J` is `j`.
-/
theorem DFlag.windows : S.Windows m ρ (insert j (S.pst m ρ)) (S.tri c) := by
  have B := f.count M R hj hjJ
  rw [f.heavy_pst M R hj hjJ] at B
  exact M.windows (f.cut M R hj hjJ) B (f.quiet M R hj hjJ).1 (f.quiet M R hj hjJ).2
    fun _ hx => f.two M R hj hjJ hx

end cut
end Reg
end Corners
