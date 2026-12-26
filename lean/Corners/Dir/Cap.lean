module

public import Corners.Dir.Fan
public import Corners.Core.CapReg

/-! # The triangle `E` that replaces a rigid fragment, with directions

Section 10 replaces the rigid fragment `X` by one triangle `E = (x, o, y)` with the loaded wall `o : x' → y'`. The
sides `x : p → x'` and `y : y' → p` keep their directions. The wall `o` gets the direction `f` (`CapDir`):

* if `x'` is convex in `X`: the direction of the wall `a` of `X` that begins at `x'`; then the angle of `E` at `x'` is
  exactly that of `X`;
* otherwise, if `y'` is convex in `X`: the direction of the wall `b` of `X` that ends at `y'`; then the angle of `E` at
  `y'` is exactly that of `X`;
* otherwise the direction from the corner `x'` to the corner `y'`: a real triangle.

**`HasDirs.cap`**: the three angles between these directions satisfy equation (10.1), `CapAng`, and the new complex
`S.capReg` has the directions `u` with the one change `o ↦ f`. So no angle is ever computed.

The questions that decide whether `X` is rigid: `HasDirs.tot_lt` for the part `S.res X` (which vertices are convex
in `X`), and `HasDirs.gate_x`, `HasDirs.gate_y` for the inequality (9.2) at `x'` and `y'`. -/

@[expose] public section

noncomputable section

open Real

namespace Corners

namespace Dir
variable {a b c : ℂ}

/-- if two angles of a triangle have less than 180 degrees together, the third side fits to them -/
theorem third (h1 : 0 < cross a b) (h2 : 0 < cross c a) (hs : gap a (-c) + gap b (-a) < 1) : 0 < cross b c := by
  have ha := ne_left h1
  have hb := ne_right h1
  have hc := ne_left h2
  have m1 := gap_mem (show 0 < cross a (-c) by rw [cross_rev]; exact h2)
  have m2 := gap_mem (show 0 < cross b (-a) by rw [cross_rev]; exact h1)
  have e : (((gap a (-c) + gap b (-a)) * π : ℝ) : Real.Angle) = (c.arg : Real.Angle) - (b.arg : Real.Angle) := by
    rw [add_mul, Real.Angle.coe_add, gap_coe ha (neg_ne_zero.2 hc), gap_coe hb (neg_ne_zero.2 ha), coe_neg_arg ha,
      coe_neg_arg hc]
    have h5 := Real.Angle.coe_pi_add_coe_pi
    calc _ = ((c.arg : Real.Angle) - (b.arg : Real.Angle)) + ((π : ℝ) + (π : ℝ) : Real.Angle) := by abel
      _ = _ := by rw [h5, add_zero]
  rcases sign_cases hb hc (by linarith) (by linarith) e with k | k | k
  · exact k.2
  · linarith [k.1]
  · linarith [k.1]

end Dir

namespace Reg
open Dir

section Cap
variable {D V : Type} [DecidableEq D] {S : Reg D V} {w : D → ℂ} {K : ℕ → Pt} {pt : V → Pt} {u : D → ℕ × ℕ}
  {X : Finset D} {x y o a b z : D} {ln : V → ℕ} {i₀ : ℕ} {c₁ c₂ v : V} {f : ℕ × ℕ}

/-! ## 1. The new complex has directions -/

/-- **The new complex has the directions of `S`, and `f` for the new wall**, if `w x`, `f`, `w y` turn to the left -/
theorem Dirs.cap (h : S.Dirs w) (P : S.CapG X x o y) {f : ℂ} (h1 : 0 < cross (w y) (w x)) (h2 : 0 < cross (w x) f)
    (h3 : 0 < cross f (w y)) :
    (S.capReg X x o y (gap (w x) (- w y)) (gap f (- w x)) (gap (w y) (- f))).Dirs
      fun z => if z = o then f else w z := by
  have hG := P.glued (α := gap (w x) (- w y)) (β := gap f (- w x)) (γ := gap (w y) (- f))
  have wx : (if x = o then f else w x) = w x := ite_eq_right P.ox.symm
  have wy : (if y = o then f else w y) = w y := ite_eq_right P.oy.symm
  have wo : (if o = o then f else w o) = f := ite_eq_left rfl
  have wR : ∀ z ∈ S.A \ X, (if z = o then f else w z) = w z := fun z hz =>
    ite_eq_right (P.ne_R (Finset.mem_sdiff.1 hz).2).2.1
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · have n1 : z ≠ o := fun e => P.not_link_o (e ▸ hz)
    have n2 : S.lk z ≠ o := fun e => P.not_link_o (e ▸ hz.symm hG)
    show (if S.lk z = o then f else w (S.lk z)) = - (if z = o then f else w z)
    rw [ite_eq_right n1, ite_eq_right n2]
    exact h.opp z (P.link_iff.1 hz).1
  · rcases CapG.mem_A.1 hz with hz | rfl | rfl | rfl
    · rw [P.same.nx z hz, wR z hz, wR _ (P.tR.2 z hz)]
      exact h.left z (Finset.mem_sdiff.1 hz).1
    · rw [CapG.nx_x, wx, wo]; exact h2
    · rw [P.nx_o, wy, wo]; exact h3
    · rw [P.nx_y, wx, wy]; exact h1
  · rcases CapG.mem_A.1 hz with hz | rfl | rfl | rfl
    · rw [P.same.ang z hz, P.same.pv P.tR.2 hz, wR z hz, wR _ (P.tR.pv_mem hz)]
      exact h.ang z (Finset.mem_sdiff.1 hz).1
    · rw [CapG.ang_x, P.pv_x, wx, wy]
    · rw [P.ang_o, P.pv_o, wx, wo]
    · rw [P.ang_y, P.pv_y, wy, wo]

/-! ## 2. The direction of the new wall -/

/-- **The direction `f` of the wall `o`.** `a` is the wall of `X` that begins at `x'`, `b` the wall of `X` that ends
at `y'`. The first question asks if `x'` is convex in `X`, the second if `y'` is. -/
def CapDir (K : ℕ → Pt) (u : D → ℕ × ℕ) (x y a b : D) (f : ℕ × ℕ) : Prop :=
  (Ask K (u a) (rev (u x)) ∧ f = u a) ∨
  (¬ Ask K (u a) (rev (u x)) ∧ Ask K (u y) (rev (u b)) ∧ f = u b) ∨
  (¬ Ask K (u a) (rev (u x)) ∧ ¬ Ask K (u y) (rev (u b)) ∧ f = ((u x).2, (u y).1))

omit [DecidableEq D] in
theorem exists_capDir (K : ℕ → Pt) (u : D → ℕ × ℕ) (x y a b : D) : ∃ f, CapDir K u x y a b f := by
  by_cases h1 : Ask K (u a) (rev (u x))
  · exact ⟨_, Or.inl ⟨h1, rfl⟩⟩
  · by_cases h2 : Ask K (u y) (rev (u b))
    · exact ⟨_, Or.inr (Or.inl ⟨h1, h2, rfl⟩)⟩
    · exact ⟨_, Or.inr (Or.inr ⟨h1, h2, rfl⟩)⟩

/-- if only `p`, `c₁`, `c₂` are convex, their angles have a sum of at most 180 degrees (Lemma 2.3(b)) -/
theorem Piece.three_sum {p : V} (hP : S.Piece ln i₀) (hE : S.Exact)
    (hc : ∀ z ∈ S.A, S.tot (S.org z) < 1 → S.org z = p ∨ S.org z = c₁ ∨ S.org z = c₂) :
    S.tot p + S.tot c₁ + S.tot c₂ ≤ 1 := by
  have h1 : ∀ x y, S.Wall x → S.Wall y → S.org x = S.org y → ln (S.org x) = i₀ → x = y :=
    fun x y hx hy e _ => hE x y hx hy e
  have h2 : ∀ v ∈ S.names ln i₀, S.tot v < 1 → v = p ∨ v = c₁ ∨ v = c₂ := by
    intro v hv
    obtain ⟨z, hz, -, rfl⟩ := mem_names.1 hv
    exact hc z hz
  obtain ⟨a, ha, b, hb, c, hc', m1, m2, m3, ta, tb, tc⟩ := hP.convex3 h1
  have k1 := h2 a ha ta
  have k2 := h2 b hb tb
  have k3 := h2 c hc' tc
  have hs := hP.convex3_sum h1 m1 m2 m3 ha hb hc' fun v hv tv => by
    have k4 := h2 v hv tv
    grind
  rcases k1 with rfl | rfl | rfl <;> rcases k2 with rfl | rfl | rfl <;> rcases k3 with rfl | rfl | rfl <;>
    first
      | exact (m1 rfl).elim
      | exact (m2 rfl).elim
      | exact (m3 rfl).elim
      | linarith

/-- a vertex of an exact complex has one wall that begins there and one that ends there -/
theorem Piece.exists_ends (hP : S.Piece ln i₀) (hE : S.Exact) (hz : z ∈ S.A) :
    ∃ a b, S.Wall a ∧ S.org a = S.org z ∧ S.Wall b ∧ S.dst b = S.org z := by
  obtain ⟨m, ρ, R⟩ := hP.exists_row hE hz
  have hm := R.pos
  refine ⟨ρ 0, S.pv (ρ (m - 1)), R.first, R.org_eq hm, R.last, ?_⟩
  rw [hP.toGlued.dst_pv (R.memA (by omega)), R.org_eq (by omega)]

/-- the two ends of a link are different -/
theorem HasDirs.ends_ne (h : S.HasDirs K pt u) (hG : S.Glued) (hx : S.Link x) : S.org x ≠ S.dst x := by
  intro e
  have k := (h.dirs hG).ne hx.1
  change dirv K (u x) ≠ 0 at k
  rw [h.dirv_eq hx.1 (hG.dm_link hx), e] at k
  exact k (by apply Complex.ext <;> simp [vec])

/-- **The triangle `E`**: with the direction `f` for its wall, its angles are the angles between its three
directions, they satisfy equation (10.1), and the new complex has directions again. `hP`, `hE`: the part `X` is an
exact complex, and `X` is rigid. -/
theorem HasDirs.cap (h : S.HasDirs K pt u) (P : S.CapG X x o y) (hP : (S.res X).Piece ln i₀)
    (hE : (S.res X).Exact) (hr : S.Rigid X (S.org x) c₁ c₂) (ha : (S.res X).Wall a) (ea : S.org a = S.dst x)
    (hb : (S.res X).Wall b) (eb : S.dst b = S.org y) (hf : CapDir K u x y a b f) :
    S.CapAng X x y c₁ c₂ (angle K (u x) (rev (u y))) (angle K f (rev (u x))) (angle K (u y) (rev f)) ∧
    (S.capReg X x o y (angle K (u x) (rev (u y))) (angle K f (rev (u x))) (angle K (u y) (rev f))).HasDirs K pt
      fun z => if z = o then f else u z := by
  have hG := P.h
  have hX := h.res P.ts
  have hGX := hP.toGlued
  obtain ⟨mx, lx, lx'⟩ := P.x_mem
  obtain ⟨my, ly, ly'⟩ := P.y_mem
  have wx : (S.res X).Wall x := ⟨mx, fun k => (Finset.mem_sdiff.1 lx').2 k.2.1⟩
  have wy : (S.res X).Wall y := ⟨my, fun k => (Finset.mem_sdiff.1 ly').2 k.2.1⟩
  have hsum : (S.res X).tot (S.org x) + (S.res X).tot c₁ + (S.res X).tot c₂ ≤ 1 :=
    hP.three_sum hE fun z hz k => (hr.conv _ (mem_nms.2 ⟨z, hz, rfl⟩)).1 k
  have pos : ∀ v ∈ S.nms X, 0 < (S.res X).tot v := by
    intro v hv
    obtain ⟨z, hz, rfl⟩ := mem_nms.1 hv
    exact hP.tot_pos (x := z) hz
  have p1 := pos _ hr.m1
  have p2 := pos _ hr.m2
  -- `p` is convex
  have tp : (S.res X).tot (S.org x) < 1 := (hr.conv _ hr.pm).2 (Or.inl rfl)
  have qp : Ask K (u x) (rev (u y)) := (hX.tot_lt hP hE wx rfl wy P.at_p).1 tp
  have ep : (S.res X).tot (S.org x) = angle K (u x) (rev (u y)) := hX.tot_angle hP hE wx rfl wy P.at_p tp
  have h1 : 0 < cross (dirv K (u y)) (dirv K (u x)) := ask_rev.1 qp
  -- the tests for `x'` and `y'`
  have mx' : S.dst x ∈ S.nms X := mem_nms.2 ⟨a, ha.1, ea⟩
  have my' : S.org y ∈ S.nms X := mem_nms.2 ⟨y, my, rfl⟩
  have tx : (S.res X).tot (S.dst x) < 1 ↔ Ask K (u a) (rev (u x)) := hX.tot_lt hP hE ha ea wx rfl
  have ty : (S.res X).tot (S.org y) < 1 ↔ Ask K (u y) (rev (u b)) := hX.tot_lt hP hE wy rfl hb eb
  have n1 := h.ends_ne hG lx
  have n2 : S.org x ≠ S.org y := fun e => h.ends_ne hG ly (e.symm.trans P.at_p.symm)
  have rx := h.dirv_eq lx.1 (hG.dm_link lx)
  have ry := h.dirv_eq ly.1 (hG.dm_link ly)
  have n3 : S.dst x ≠ S.org y := by
    intro e
    rw [rx, ry, ← e, P.at_p, vec_swap (pt (S.org x)), neg_cross, cross_self] at h1
    simp at h1
  have cx : S.dst x = c₁ ∨ S.dst x = c₂ → (S.res X).tot (S.dst x) < 1 := fun k =>
    (hr.conv _ mx').2 (Or.inr k)
  have cy : S.org y = c₁ ∨ S.org y = c₂ → (S.res X).tot (S.org y) < 1 := fun k =>
    (hr.conv _ my').2 (Or.inr k)
  -- the three turns of `E`, and the comparison with the angles of `X`
  have key : 0 < cross (dirv K (u x)) (dirv K f) ∧ 0 < cross (dirv K f) (dirv K (u y)) ∧
      (S.dst x = c₁ ∨ S.dst x = c₂ → (S.res X).tot (S.dst x) ≤ angle K f (rev (u x))) ∧
      (S.org y = c₁ ∨ S.org y = c₂ → (S.res X).tot (S.org y) ≤ angle K (u y) (rev f)) := by
    rcases hf with ⟨q, rfl⟩ | ⟨q, q', rfl⟩ | ⟨q, q', rfl⟩
    · have e := hX.tot_angle hP hE ha ea wx rfl (tx.2 q)
      change (S.res X).tot (S.dst x) = _ at e
      have h2 : 0 < cross (dirv K (u x)) (dirv K (u a)) := ask_rev.1 q
      have k := ((hr.conv _ mx').1 (tx.2 q)).resolve_left n1.symm
      have hlt : (S.res X).tot (S.org x) + (S.res X).tot (S.dst x) < 1 := by
        rcases k with k | k <;> rw [k] <;> linarith
      have h3 : 0 < cross (dirv K (u a)) (dirv K (u y)) := by
        refine third h2 h1 ?_
        rw [← angle_rev, ← angle_rev, ← ep, ← e]; exact hlt
      refine ⟨h2, h3, fun _ => e.le, fun k' => ?_⟩
      have hs := gap_sum h2 h3 h1
      rw [← angle_rev, ← angle_rev, ← angle_rev, ← ep, ← e] at hs
      have : (S.res X).tot (S.org x) + (S.res X).tot (S.dst x) + (S.res X).tot (S.org y) ≤ 1 := by
        rcases k with k | k <;> rcases k' with k' | k'
        · exact absurd (k.trans k'.symm) n3
        · rw [k, k']; exact hsum
        · rw [k, k']; linarith
        · exact absurd (k.trans k'.symm) n3
      linarith
    · have e := hX.tot_angle hP hE wy rfl hb eb (ty.2 q')
      change (S.res X).tot (S.org y) = _ at e
      have h3 : 0 < cross (dirv K (u b)) (dirv K (u y)) := ask_rev.1 q'
      have k := ((hr.conv _ my').1 (ty.2 q')).resolve_left n2.symm
      have hlt : (S.res X).tot (S.org y) + (S.res X).tot (S.org x) < 1 := by
        rcases k with k | k <;> rw [k] <;> linarith
      have h2 : 0 < cross (dirv K (u x)) (dirv K (u b)) := by
        refine third h1 h3 ?_
        rw [← angle_rev, ← angle_rev, ← ep, ← e]; exact hlt
      exact ⟨h2, h3, fun k' => absurd (tx.1 (cx k')) q, fun _ => e.le⟩
    · have e : dirv K ((u x).2, (u y).1) = - (dirv K (u x) + dirv K (u y)) := by
        have k1 := (h.real x lx.1 (hG.dm_link lx)).2
        have k2 := (h.real y ly.1 (hG.dm_link ly)).1
        rw [rx, ry, dirv, k1, k2, P.at_p, add_comm, vec_add, ← vec_swap]
      refine ⟨?_, ?_, fun k' => absurd (tx.1 (cx k')) q, fun k' => absurd (ty.1 (cy k')) q'⟩
      · rw [e, cross_neg, cross_add, cross_self, zero_add, ← cross_swap]; exact h1
      · rw [e, neg_cross, add_cross, cross_self, add_zero, ← cross_swap]; exact h1
  obtain ⟨h2, h3, bx, gy⟩ := key
  have hs := gap_sum h2 h3 h1
  rw [← angle_rev, ← angle_rev, ← angle_rev] at hs
  constructor
  · refine ⟨ep.symm, ?_, ?_, hs, bx, gy⟩
    · rw [angle_rev]; exact (gap_mem (by rw [cross_rev]; exact h2)).1
    · rw [angle_rev]; exact (gap_mem (by rw [cross_rev]; exact h3)).1
  · have k := (h.dirs hG).cap P h1 h2 h3
    beta_reduce at k
    rw [← angle_rev, ← angle_rev, ← angle_rev] at k
    have eW : ∀ z, (if z = o then dirv K f else dirv K (u z)) = dirv K (if z = o then f else u z) := by
      intro z; split_ifs <;> rfl
    refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz h0 => ?_⟩
    · have := k.left z hz
      rwa [eW, eW] at this
    · have := k.ang z hz
      rwa [eW, eW, ← angle_rev] at this
    · rcases CapG.mem_A.1 hz with hz | rfl | rfl | rfl
      · rw [P.same.org z hz, P.same.dst P.tR.2 hz, ite_eq_right (P.ne_R (Finset.mem_sdiff.1 hz).2).2.1]
        rw [P.same.dm z hz] at h0
        exact h.real z (Finset.mem_sdiff.1 hz).1 h0
      · rw [P.org_x, P.dst_x, ite_eq_right P.ox.symm]
        exact h.real _ lx.1 (hG.dm_link lx)
      · rw [CapG.dm_o] at h0
        exact absurd h0 one_ne_zero
      · rw [P.org_y, P.dst_y, ite_eq_right P.oy.symm, ← P.at_p]
        exact h.real _ ly.1 (hG.dm_link ly)

/-! ## 3. The inequality (9.2) at the two links -/

/-- the sum of the angles of the rest at `v`, along the fan of `v` in `S` -/
theorem Row.rest_sum {m : ℕ} {ρ : ℕ → D} (R : S.Row v m ρ) :
    (S.res (S.A \ X)).tot v = ∑ i ∈ Finset.range m, if ρ i ∈ X then 0 else S.ang (ρ i) := by
  have e : (S.res (S.A \ X)).outs v = (S.outs v).filter fun z => z ∉ X := by
    ext z
    rw [mem_outs, Finset.mem_filter, mem_outs, res_A, res_org, Finset.mem_sdiff]
    exact ⟨fun k => ⟨⟨k.1.1, k.2⟩, k.1.2⟩, fun k => ⟨⟨k.1.1, k.2⟩, k.1.2⟩⟩
  rw [← R.sum_outs fun z => if z ∈ X then (0 : ℝ) else S.ang z, tot_outs, e, Finset.sum_filter]
  exact Finset.sum_congr rfl fun z _ => ite_not _ _ _

/-- the darts `u` with `S.GateD X p u` are `nx x` and `y` -/
theorem gateD_iff {g : D} (hG : S.Glued) (hX : S.TSet X) (ex : S.exits X = {x, y}) (at_p : S.dst y = S.org x)
    (n1 : S.org x ≠ S.dst x) (n2 : S.org x ≠ S.org y) : S.GateD X (S.org x) g ↔ g = S.nx x ∨ g = y := by
  have mx : x ∈ S.exits X := by rw [ex]; exact Finset.mem_insert_self _ _
  have my : y ∈ S.exits X := by rw [ex]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hx := (mem_exits.1 mx).1
  have hy := (mem_exits.1 my).1
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hA := hX.1 h1
    rw [ex, Finset.mem_insert, Finset.mem_singleton, Finset.mem_insert, Finset.mem_singleton] at h2
    rcases h2 with (rfl | rfl) | (e | e)
    · exact absurd rfl h3
    · exact Or.inr rfl
    · exact Or.inl (by rw [← e, hG.nx_pv hA])
    · refine absurd ?_ h3
      rw [← at_p, ← e, hG.dst_pv hA]
  · rintro (rfl | rfl)
    · exact ⟨hX.2 x hx, Or.inr (by rw [hG.pv_nx (hX.1 hx)]; exact mx), n1.symm⟩
    · exact ⟨hy, Or.inl my, n2.symm⟩

/-- the third dart of `E` can be `nx x` -/
theorem Glued.capG (hG : S.Glued) (hX : S.TSet X) (ex : S.exits X = {x, y}) (ne : x ≠ y) (at_p : S.dst y = S.org x)
    (n3 : S.dst x ≠ S.org y) : S.CapG X x (S.nx x) y := by
  have hx := (mem_exits.1 (show x ∈ S.exits X by rw [ex]; exact Finset.mem_insert_self _ _)).1
  exact ⟨hG, hX, ex, ne, at_p, hX.2 x hx, hG.nx1 x (hX.1 hx), fun e => n3 (congrArg S.org e)⟩

section Gate
variable (h : S.HasDirs K pt u) (hP : S.Piece ln i₀) (hE : S.Exact) (hX : S.TSet X) (ex : S.exits X = {x, y})
  (at_p : S.dst y = S.org x) (n3 : S.dst x ≠ S.org y)
include h hP hE hX ex at_p n3

/-- **The inequality (9.2) at `x'`**: one question; `b` is the wall of `S` that ends at `x'` -/
theorem HasDirs.gate_x (hb : S.Wall b) (eb : S.dst b = S.dst x) :
    S.GateOK X (S.nx x) ↔ Ask K (u (S.nx x)) (rev (u b)) := by
  have hG := hP.toGlued
  obtain ⟨mx, lx, lx'⟩ := mem_exits.1 (show x ∈ S.exits X by rw [ex]; exact Finset.mem_insert_self _ _)
  have n1 := h.ends_ne hG lx
  have hnA := hG.nxA x lx.1
  obtain ⟨m, ρ, R⟩ := hP.exists_row hE hnA
  obtain ⟨j, hj, ej⟩ := R.index hnA rfl
  -- the fan of `x'` never comes into `X`
  have ent : ∀ i, i + 1 < m → ρ i ∉ X → ρ (i + 1) ∉ X := by
    intro i hi k1 k2
    have l2 : S.lk (ρ (i + 1)) ∉ X := by
      rw [R.lk_succ hG hi]
      intro k
      have := hX.2 _ k
      rw [hG.nx_pv (R.memA (by omega))] at this
      exact k1 this
    have k3 := mem_exits.2 ⟨k2, R.link_succ hG hi, l2⟩
    have k4 := R.org_eq hi
    rw [ex, Finset.mem_insert, Finset.mem_singleton] at k3
    rcases k3 with e | e
    · rw [e] at k4; exact n1 k4
    · rw [e] at k4; exact n3 k4.symm
  have ent' : ∀ t i, i + t < m → ρ i ∉ X → ρ (i + t) ∉ X := by
    intro t
    induction t with
    | zero => exact fun i _ k => k
    | succ t ih => exact fun i hi k => ent (i + t) hi (ih i (by omega) k)
  have inn : ∀ i ≤ j, ρ i ∈ X := by
    intro i hi
    by_contra k
    have := ent' (j - i) i (by omega) k
    rw [show i + (j - i) = j by omega, ej] at this
    exact this (hX.2 x mx)
  have out : ∀ k, j + (k + 1) < m → ρ (j + (k + 1)) ∉ X := by
    intro k hk
    have k1 : ρ (j + 1) ∉ X := by
      rw [R.succ (show j + 1 < m by omega), ej, hG.pv_nx lx.1]; exact lx'
    have := ent' k (j + 1) (by omega) k1
    rwa [show j + 1 + k = j + (k + 1) by omega] at this
  obtain ⟨t, rfl⟩ : ∃ t, m = j + (t + 1) := ⟨m - 1 - j, by omega⟩
  have sumR : (S.res (S.A \ X)).tot (S.org (S.nx x)) + S.ang (S.nx x) =
      ∑ k ∈ Finset.range (t + 1), S.ang (ρ (j + k)) := by
    have z1 : ∑ i ∈ Finset.range j, (if ρ i ∈ X then 0 else S.ang (ρ i)) = 0 :=
      Finset.sum_eq_zero fun i hi => ite_eq_left (inn i (Finset.mem_range.1 hi).le)
    have z2 : (if ρ (j + 0) ∈ X then 0 else S.ang (ρ (j + 0))) = 0 := ite_eq_left (inn j le_rfl)
    have z3 : ∑ k ∈ Finset.range t, (if ρ (j + (k + 1)) ∈ X then 0 else S.ang (ρ (j + (k + 1)))) =
        ∑ k ∈ Finset.range t, S.ang (ρ (j + (k + 1))) :=
      Finset.sum_congr rfl fun k hk => ite_eq_right (out k (by have := Finset.mem_range.1 hk; omega))
    rw [R.rest_sum, Finset.sum_range_add, z1, Finset.sum_range_succ', z2, z3, Finset.sum_range_succ', zero_add,
      add_zero, Nat.add_zero, ej]
  have hle : ∑ k ∈ Finset.range (t + 1), S.ang (ρ (j + k)) < 2 := by
    have k1 := hP.lt2 (S.org (S.nx x))
    rw [R.tot_eq_sum, Finset.sum_range_add] at k1
    have k2 : 0 ≤ ∑ i ∈ Finset.range j, S.ang (ρ i) := Finset.sum_nonneg fun i hi =>
      (hP.pos _ (R.memA (by have := Finset.mem_range.1 hi; omega))).le
    linarith
  have key := h.fan_lt hG (R.steps.shift (i := j) (k := t) (by omega)) hle
  have el := R.last_eq hG hb eb
  rw [show j + (t + 1) - 1 = j + t by omega] at el
  have e0 : ρ (j + 0) = S.nx x := ej
  beta_reduce at key
  rw [el, e0] at key
  unfold GateOK
  rw [sumR]
  exact key

/-- **The inequality (9.2) at `y'`**: one question; `a` is the wall of `S` that begins at `y'` -/
theorem HasDirs.gate_y (ha : S.Wall a) (ea : S.org a = S.org y) :
    S.GateOK X y ↔ Ask K (u a) (rev (u (S.pv y))) := by
  have hG := hP.toGlued
  obtain ⟨my, ly, ly'⟩ := mem_exits.1
    (show y ∈ S.exits X by rw [ex]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have n2 : S.org x ≠ S.org y := fun e => h.ends_ne hG ly (e.symm.trans at_p.symm)
  obtain ⟨m, ρ, R⟩ := hP.exists_row hE ly.1
  obtain ⟨j, hj, ej⟩ := R.index ly.1 rfl
  -- the fan of `y'` never leaves `X`
  have ext : ∀ i, i + 1 < m → ρ i ∈ X → ρ (i + 1) ∈ X := by
    intro i hi k1
    by_contra k2
    rw [R.succ hi] at k2
    have k3 := mem_exits.2 ⟨hX.pv_mem k1, R.link_pv hi, k2⟩
    have k4 := hG.dst_pv (R.memA (show i < m by omega))
    rw [R.org_eq (by omega)] at k4
    rw [ex, Finset.mem_insert, Finset.mem_singleton] at k3
    rcases k3 with e | e
    · rw [e] at k4; exact n3 k4
    · rw [e] at k4; exact n2 (at_p.symm.trans k4)
  have ext' : ∀ t i, i + t < m → ρ i ∈ X → ρ (i + t) ∈ X := by
    intro t
    induction t with
    | zero => exact fun i _ k => k
    | succ t ih => exact fun i hi k => ext (i + t) hi (ih i (by omega) k)
  have out : ∀ i < j, ρ i ∉ X := by
    intro i hi k
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have k1 := ext' (j' - i) i (by omega) k
    rw [show i + (j' - i) = j' by omega] at k1
    have k2 := R.lk_succ hG hj
    rw [ej] at k2
    exact ly' (by rw [k2]; exact hX.pv_mem k1)
  obtain ⟨t, rfl⟩ : ∃ t, m = j + t := ⟨m - j, by omega⟩
  have sumR : (S.res (S.A \ X)).tot (S.org y) + S.ang y = ∑ i ∈ Finset.range (j + 1), S.ang (ρ i) := by
    have z1 : ∑ i ∈ Finset.range j, (if ρ i ∈ X then 0 else S.ang (ρ i)) = ∑ i ∈ Finset.range j, S.ang (ρ i) :=
      Finset.sum_congr rfl fun i hi => ite_eq_right (out i (Finset.mem_range.1 hi))
    have z2 : ∑ k ∈ Finset.range t, (if ρ (j + k) ∈ X then 0 else S.ang (ρ (j + k))) = 0 :=
      Finset.sum_eq_zero fun k hk => ite_eq_left
        (ext' k j (by have := Finset.mem_range.1 hk; omega) (by rw [ej]; exact my))
    rw [R.rest_sum, Finset.sum_range_add, z1, z2, add_zero, Finset.sum_range_succ, ej]
  have hle : ∑ i ∈ Finset.range (j + 1), S.ang (ρ i) < 2 := by
    have k1 := hP.lt2 (S.org y)
    rw [R.tot_eq_sum, show j + t = j + 1 + (t - 1) by omega, Finset.sum_range_add] at k1
    have k2 : 0 ≤ ∑ i ∈ Finset.range (t - 1), S.ang (ρ (j + 1 + i)) := Finset.sum_nonneg fun i hi =>
      (hP.pos _ (R.memA (by have := Finset.mem_range.1 hi; omega))).le
    linarith
  have key := h.fan_lt hG (n := j) (ρ := ρ) ⟨R.steps.1, fun i hi => R.steps.2 i (by omega)⟩ hle
  rw [R.first_eq hG ha ea, ej] at key
  unfold GateOK
  rw [sumR]
  exact key

/-- the last condition in `Rigid` (Definition 9.1), with questions -/
theorem HasDirs.gate_iff (ha : S.Wall a) (ea : S.org a = S.org y) (hb : S.Wall b) (eb : S.dst b = S.dst x) :
    (∀ g, S.GateD X (S.org x) g → S.org g = c₁ ∨ S.org g = c₂ ∨ S.GateOK X g) ↔
      (S.dst x = c₁ ∨ S.dst x = c₂ ∨ Ask K (u (S.nx x)) (rev (u b))) ∧
      (S.org y = c₁ ∨ S.org y = c₂ ∨ Ask K (u a) (rev (u (S.pv y)))) := by
  have hG := hP.toGlued
  have lx := (mem_exits.1 (show x ∈ S.exits X by rw [ex]; exact Finset.mem_insert_self _ _)).2.1
  have ly := (mem_exits.1
    (show y ∈ S.exits X by rw [ex]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).2.1
  have n2 : S.org x ≠ S.org y := fun e => h.ends_ne hG ly (e.symm.trans at_p.symm)
  have gd := fun g => gateD_iff (g := g) hG hX ex at_p (h.ends_ne hG lx) n2
  rw [← h.gate_x hP hE hX ex at_p n3 hb eb, ← h.gate_y hP hE hX ex at_p n3 ha ea]
  constructor
  · exact fun k => ⟨k _ ((gd _).2 (Or.inl rfl)), k _ ((gd _).2 (Or.inr rfl))⟩
  · rintro ⟨k1, k2⟩ g hg
    rcases (gd g).1 hg with rfl | rfl
    · exact k1
    · exact k2

end Gate

end Cap

end Reg
end Corners
