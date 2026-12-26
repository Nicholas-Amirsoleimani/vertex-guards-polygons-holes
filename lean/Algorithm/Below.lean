module

public import Algorithm.Machine
public import Plane.Triangulation

/-!
# The edges below a point beside an edge

Not needed to read the final theorem.  `Loops.Und O e g`: the edge `g` lies below the points just above the
edge `e` near its left end, said with the three questions only (`Loops.below`).  `Loops.side_iff`: an odd
number of these edges means that the region lies above `e`.  All of this is about points; the numbers of the
corners come in `Algorithm/WaysOK.lean`.
-/

@[expose] public section

open Filter Topology

namespace Corners

open Algorithm (ToLeft)

theorem cr_ne {p q x : Pt} (h : p.1 ≤ q.1) :
    cr p q x ≠ 0 ↔ p.1 < x.1 ∧ x.1 < q.1 ∧ 0 < ccw p q x := by
  have h2 : ¬ (q.1 < x.1 ∧ x.1 < p.1 ∧ ccw p q x < 0) := fun ⟨a, b, _⟩ => by linarith
  by_cases h3 : p.1 < x.1 ∧ x.1 < q.1 ∧ 0 < ccw p q x
  · exact iff_of_true (by simp [cr, h2, h3]) h3
  · exact iff_of_false (fun h4 => h4 (by simp [cr, h2, h3])) h3

theorem cr_val (p q x : Pt) : cr p q x = 0 ∨ cr p q x = 1 ∨ cr p q x = -1 := by
  unfold cr; split_ifs <;> simp

/-- a point over the inner part of a segment, on its line -/
theorem mem_open {u v m : Pt} (h1 : u.1 < m.1) (h2 : m.1 < v.1) (h0 : ccw u v m = 0) :
    m ∈ openSegment ℝ u v := by
  have hd : 0 < v.1 - u.1 := by linarith
  refine ⟨(v.1 - m.1) / (v.1 - u.1), (m.1 - u.1) / (v.1 - u.1), div_pos (by linarith) hd,
    div_pos (by linarith) hd, ?_, Prod.ext ?_ ?_⟩
  · rw [← add_div, div_eq_iff hd.ne']; ring
  · change (v.1 - m.1) / (v.1 - u.1) * u.1 + (m.1 - u.1) / (v.1 - u.1) * v.1 = m.1
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hd.ne']; ring
  · change (v.1 - m.1) / (v.1 - u.1) * u.2 + (m.1 - u.1) / (v.1 - u.1) * v.2 = m.2
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hd.ne']
    simp only [ccw] at h0; linarith

/-- a point of a vertical segment -/
theorem mem_vert {a b x : Pt} (h1 : a.1 = x.1) (h2 : x.1 = b.1) (h3 : a.2 ≤ x.2) (h4 : x.2 ≤ b.2) :
    x ∈ segment ℝ a b := by
  rcases (h3.trans h4).eq_or_lt with h5 | h5
  · have : x = a := Prod.ext h1.symm (le_antisymm (h4.trans h5.symm.le) h3)
    rw [this]; exact left_mem_segment ℝ _ _
  · have hd : 0 < b.2 - a.2 := by linarith
    refine ⟨(b.2 - x.2) / (b.2 - a.2), (x.2 - a.2) / (b.2 - a.2), div_nonneg (by linarith) hd.le,
      div_nonneg (by linarith) hd.le, ?_, Prod.ext ?_ ?_⟩
    · rw [← add_div, div_eq_iff hd.ne']; ring
    · change (b.2 - x.2) / (b.2 - a.2) * a.1 + (x.2 - a.2) / (b.2 - a.2) * b.1 = x.1
      rw [h1, ← h2, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hd.ne']; ring
    · change (b.2 - x.2) / (b.2 - a.2) * a.2 + (x.2 - a.2) / (b.2 - a.2) * b.2 = x.2
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hd.ne']; ring

/-- **Every polygon has an edge that is not vertical.**  Otherwise take the highest corner `i`: the higher
one of its two neighbors would lie on the edge from `i` to the other one. -/
theorem Polygon.exists_slant (C : Polygon) : ∃ i, (C.corner i).1 ≠ (C.corner (i + 1)).1 := by
  by_contra h
  push Not at h
  obtain ⟨i, -, hi⟩ := (Finset.univ : Finset (ZMod C.N)).exists_max_image (fun i => (C.corner i).2)
    ⟨0, Finset.mem_univ _⟩
  have e1 : (C.corner (i - 1)).1 = (C.corner i).1 := by
    have := h (i - 1); rwa [sub_add_cancel] at this
  have e2 := h i
  have l1 := hi (i - 1) (Finset.mem_univ _)
  have l2 := hi (i + 1) (Finset.mem_univ _)
  rcases le_total (C.corner (i - 1)).2 (C.corner (i + 1)).2 with h3 | h3
  · have h4 : C.corner (i + 1) ∈ segment ℝ (C.corner (i - 1)) (C.corner (i - 1 + 1)) := by
      rw [sub_add_cancel]; exact mem_vert (e1.trans e2) e2.symm h3 l2
    rcases C.on _ _ h4 with h5 | h5
    · exact C.two_next (i - 1) (by rw [sub_add_cancel]; exact h5)
    · rw [sub_add_cancel] at h5
      exact C.ne_next i (congrArg C.corner h5.symm)
  · have h4 : C.corner (i - 1) ∈ segment ℝ (C.corner i) (C.corner (i + 1)) := by
      rw [segment_symm]; exact mem_vert (e2.symm.trans e1.symm) e1 h3 l1
    rcases C.on _ _ h4 with h5 | h5
    · refine C.ne_next (i - 1) (congrArg C.corner ?_)
      rw [sub_add_cancel]; exact h5
    · exact C.two_next (i - 1) (by rw [sub_add_cancel]; exact h5.symm)

namespace Loops

section
variable {V : Type*} (O : Loops V)

/-- the left end of the edge that starts at `v` -/
noncomputable def lf (v : V) : V := if (O.p v).1 < (O.p (O.σ v)).1 then v else O.σ v

/-- the right end of the edge that starts at `v` -/
noncomputable def rg (v : V) : V := if (O.p v).1 < (O.p (O.σ v)).1 then O.σ v else v

/-- the edge `g` lies below the points just above the edge `e` near its left end -/
def Und (e g : V) : Prop :=
  (O.p (O.lf g)).1 < (O.p (O.rg g)).1 ∧ ¬ (O.p (O.lf e)).1 < (O.p (O.lf g)).1 ∧
  (O.p (O.lf e)).1 < (O.p (O.rg g)).1 ∧
  (g = e ∨ ToLeft (O.p (O.lf g)) (O.p (O.rg g)) (O.p (O.lf g)) (O.p (O.lf e)) ∨
    (¬ ToLeft (O.p (O.lf g)) (O.p (O.lf e)) (O.p (O.lf g)) (O.p (O.rg g)) ∧
      ToLeft (O.p (O.lf g)) (O.p (O.rg g)) (O.p (O.lf e)) (O.p (O.rg e))))

theorem open_lf (v : V) : openSegment ℝ (O.p (O.lf v)) (O.p (O.rg v)) =
    openSegment ℝ (O.p v) (O.p (O.σ v)) := by
  unfold lf rg; split_ifs
  · rfl
  · exact openSegment_symm _ _ _

theorem lf_lt {v : V} (h : (O.p v).1 ≠ (O.p (O.σ v)).1) : (O.p (O.lf v)).1 < (O.p (O.rg v)).1 := by
  unfold lf rg; split_ifs with h1
  · exact h1
  · exact lt_of_le_of_ne (not_lt.1 h1) h.symm

/-- an edge counts at `x` if it lies below `x` -/
theorem cr_lf (g : V) (x : Pt) : cr (O.p g) (O.p (O.σ g)) x ≠ 0 ↔
    (O.p (O.lf g)).1 < x.1 ∧ x.1 < (O.p (O.rg g)).1 ∧ 0 < ccw (O.p (O.lf g)) (O.p (O.rg g)) x := by
  unfold lf rg; split_ifs with h
  · exact cr_ne h.le
  · rw [cr_swap (O.p (O.σ g)) (O.p g) x, neg_ne_zero]; exact cr_ne (not_lt.1 h)

/-- **The points just above an edge near its left end, and the edges below them** -/
theorem below [Finite V] {e : V} (he : (O.p e).1 ≠ (O.p (O.σ e)).1) :
    ∃ m ∈ openSegment ℝ (O.p (O.lf e)) (O.p (O.rg e)),
      ∀ᶠ x in GmL (O.p (O.lf e)) (O.p (O.rg e)) m, ∀ g,
        (cr (O.p g) (O.p (O.σ g)) x ≠ 0 ↔ O.Und e g) := by
  have hab := O.lf_lt he
  -- close to the left end `a` nothing changes
  have h1 : ∀ᶠ y in 𝓝 (O.p (O.lf e)), (∀ c, (O.p (O.lf e)).1 < (O.p c).1 → y.1 < (O.p c).1) ∧
      ∀ g, (0 < ccw (O.p (O.lf g)) (O.p (O.rg g)) (O.p (O.lf e)) →
          0 < ccw (O.p (O.lf g)) (O.p (O.rg g)) y) ∧
        (ccw (O.p (O.lf g)) (O.p (O.rg g)) (O.p (O.lf e)) < 0 →
          ccw (O.p (O.lf g)) (O.p (O.rg g)) y < 0) := by
    refine (eventually_all.2 fun c => ?_).and (eventually_all.2 fun g => Eventually.and ?_ ?_)
    · by_cases h : (O.p (O.lf e)).1 < (O.p c).1
      · exact ((isOpen_lt continuous_fst continuous_const).eventually_mem h).mono fun y hy _ => hy
      · exact Eventually.of_forall fun y h' => (h h').elim
    · by_cases h : 0 < ccw (O.p (O.lf g)) (O.p (O.rg g)) (O.p (O.lf e))
      · exact ((isOpen_lt continuous_const (continuous_ccw _ _)).eventually_mem h).mono fun y hy _ => hy
      · exact Eventually.of_forall fun y h' => (h h').elim
    · by_cases h : ccw (O.p (O.lf g)) (O.p (O.rg g)) (O.p (O.lf e)) < 0
      · exact ((isOpen_lt (continuous_ccw _ _) continuous_const).eventually_mem h).mono fun y hy _ => hy
      · exact Eventually.of_forall fun y h' => (h h').elim
  obtain ⟨s, t, hs, ht, hst, hm⟩ := near_end (b := O.p (O.rg e)) h1
  obtain ⟨hm1, hm2⟩ := hm
  have hmo : s • O.p (O.lf e) + t • O.p (O.rg e) ∈ openSegment ℝ (O.p (O.lf e)) (O.p (O.rg e)) :=
    ⟨s, t, hs, ht, hst, rfl⟩
  have ham : (O.p (O.lf e)).1 < (s • O.p (O.lf e) + t • O.p (O.rg e)).1 := by
    change _ < s * (O.p (O.lf e)).1 + t * (O.p (O.rg e)).1
    have hs' : s = 1 - t := by linarith
    rw [hs']; nlinarith [mul_pos ht (sub_pos.2 hab)]
  have hcombo : ∀ g, ccw (O.p (O.lf g)) (O.p (O.rg g)) (s • O.p (O.lf e) + t • O.p (O.rg e)) =
      s * ccw (O.p (O.lf g)) (O.p (O.rg g)) (O.p (O.lf e)) +
      t * ccw (O.p (O.lf g)) (O.p (O.rg g)) (O.p (O.rg e)) := fun g => ccw_combo _ _ _ _ hst
  refine ⟨_, hmo, eventually_all.2 fun g => ?_⟩
  simp only [O.cr_lf]
  generalize s • O.p (O.lf e) + t • O.p (O.rg e) = m at *
  by_cases hr : (O.p (O.lf g)).1 ≤ (O.p (O.lf e)).1 ∧ (O.p (O.lf e)).1 < (O.p (O.rg g)).1
  swap
  · -- the edge `g` does not reach over the left end of `e`
    have hU : ¬ O.Und e g := fun ⟨_, h3, h4, _⟩ => hr ⟨not_lt.1 h3, h4⟩
    have hx : ∀ᶠ x in 𝓝 m, ¬ ((O.p (O.lf g)).1 < x.1 ∧ x.1 < (O.p (O.rg g)).1) := by
      rcases not_and_or.1 hr with h | h
      · have h5 := hm1 _ (not_le.1 h)
        exact ((isOpen_lt continuous_fst continuous_const).eventually_mem h5).mono
          fun x hx h6 => lt_asymm hx h6.1
      · have h5 := (not_lt.1 h).trans_lt ham
        exact ((isOpen_lt continuous_const continuous_fst).eventually_mem h5).mono
          fun x hx h6 => lt_asymm hx h6.2
    exact ((nhds_gm hx).filter_mono (gmL_le _ _ _)).mono fun x hx =>
      iff_of_false (fun h => hx ⟨h.1, h.2.1⟩) hU
  obtain ⟨h1', h2'⟩ := hr
  have hxr : ∀ᶠ x in 𝓝 m, (O.p (O.lf g)).1 < x.1 ∧ x.1 < (O.p (O.rg g)).1 :=
    ((isOpen_lt continuous_const continuous_fst).eventually_mem (h1'.trans_lt ham)).and
      ((isOpen_lt continuous_fst continuous_const).eventually_mem (hm1 _ h2'))
  by_cases hge : g = e
  · subst hge
    filter_upwards [(nhds_gm hxr).filter_mono (gmL_le _ _ _), gmL_left _ _ m] with x h3 h4
    exact iff_of_true ⟨h3.1, h3.2, h4⟩ ⟨hab, lt_irrefl _, hab, .inl rfl⟩
  -- `m` does not lie on the edge `g`
  have hne : ccw (O.p (O.lf g)) (O.p (O.rg g)) m ≠ 0 := by
    intro h0
    have h5 := mem_open (h1'.trans_lt ham) (hm1 _ h2') h0
    rw [O.open_lf] at h5 hmo
    exact Set.disjoint_left.1 (O.dis g e hge) hmo (openSegment_subset_segment _ _ _ h5)
  have hsign : ∀ᶠ x in 𝓝 m, (0 < ccw (O.p (O.lf g)) (O.p (O.rg g)) x ↔
      0 < ccw (O.p (O.lf g)) (O.p (O.rg g)) m) := by
    rcases hne.lt_or_gt with h | h
    · exact ((isOpen_lt (continuous_ccw _ _) continuous_const).eventually_mem h).mono
        fun x hx => iff_of_false (lt_asymm hx) (lt_asymm h)
    · exact ((isOpen_lt continuous_const (continuous_ccw _ _)).eventually_mem h).mono
        fun x hx => iff_of_true hx h
  have hU : O.Und e g ↔ 0 < ccw (O.p (O.lf g)) (O.p (O.rg g)) m := by
    have e1 := hcombo g
    -- the direction of `e` against the direction of `g`
    have e2 : ToLeft (O.p (O.lf g)) (O.p (O.rg g)) (O.p (O.lf e)) (O.p (O.rg e)) ↔
        ccw (O.p (O.lf g)) (O.p (O.rg g)) (O.p (O.lf e)) <
          ccw (O.p (O.lf g)) (O.p (O.rg g)) (O.p (O.rg e)) := by
      rw [← sub_pos]
      have : ccw (O.p (O.lf g)) (O.p (O.rg g)) (O.p (O.rg e)) -
          ccw (O.p (O.lf g)) (O.p (O.rg g)) (O.p (O.lf e)) =
          ((O.p (O.rg g)).1 - (O.p (O.lf g)).1) * ((O.p (O.rg e)).2 - (O.p (O.lf e)).2) -
          ((O.p (O.rg g)).2 - (O.p (O.lf g)).2) * ((O.p (O.rg e)).1 - (O.p (O.lf e)).1) := by
        simp only [ccw]; ring
      rw [this]; exact Iff.rfl
    have e3 : ToLeft (O.p (O.lf g)) (O.p (O.lf e)) (O.p (O.lf g)) (O.p (O.rg g)) ↔
        ccw (O.p (O.lf g)) (O.p (O.rg g)) (O.p (O.lf e)) < 0 := by
      rw [← neg_pos]
      have : - ccw (O.p (O.lf g)) (O.p (O.rg g)) (O.p (O.lf e)) =
          ccw (O.p (O.lf g)) (O.p (O.lf e)) (O.p (O.rg g)) := by simp only [ccw]; ring
      rw [this]; exact Iff.rfl
    have e4 : ToLeft (O.p (O.lf g)) (O.p (O.rg g)) (O.p (O.lf g)) (O.p (O.lf e)) ↔
        0 < ccw (O.p (O.lf g)) (O.p (O.rg g)) (O.p (O.lf e)) := Iff.rfl
    unfold Und
    rw [e2, e3, e4]
    have g1 := (hm2 g).1
    have g2 := (hm2 g).2
    generalize ccw (O.p (O.lf g)) (O.p (O.rg g)) (O.p (O.lf e)) = A at *
    generalize ccw (O.p (O.lf g)) (O.p (O.rg g)) (O.p (O.rg e)) = B at *
    constructor
    · rintro ⟨_, _, _, h | h | ⟨h, h'⟩⟩
      · exact (hge h).elim
      · exact g1 h
      · have h6 : 0 ≤ A := not_lt.1 h
        rw [e1]
        have h7 : 0 < B := h6.trans_lt h'
        linarith [mul_pos ht h7, mul_nonneg hs.le h6]
    · intro h
      refine ⟨h1'.trans_lt h2', not_lt.2 h1', h2', .inr ?_⟩
      rcases lt_trichotomy A 0 with h6 | h6 | h6
      · exact (lt_asymm h (g2 h6)).elim
      · refine .inr ⟨by rw [h6]; exact lt_irrefl _, ?_⟩
        rw [e1, h6, mul_zero, zero_add] at h
        rw [h6]; exact pos_of_mul_pos_right h ht.le
      · exact .inl h6
  filter_upwards [(nhds_gm hxr).filter_mono (gmL_le _ _ m),
    (nhds_gm hsign).filter_mono (gmL_le _ _ m)] with x h3 h4
  rw [hU, ← h4]
  exact ⟨fun h => h.2.2, fun h => ⟨h3.1, h3.2, h⟩⟩

/-- the two sides of an edge in the given direction, after some polygons have been reversed -/
theorem LeftOf.given {O : Loops V} {P : Set Pt} {s : V → Bool} {hs : ∀ v, s (O.σ v) = s v}
    (hl : (O.turn s hs).LeftOf P) (v : V) {m : Pt} (hm : m ∈ openSegment ℝ (O.p v) (O.p (O.σ v))) :
    (s v = true → (∀ᶠ y in GmL (O.p v) (O.p (O.σ v)) m, y ∈ P) ∧
      ∀ᶠ y in GmL (O.p (O.σ v)) (O.p v) m, y ∉ P) ∧
    (s v = false → (∀ᶠ y in GmL (O.p (O.σ v)) (O.p v) m, y ∈ P) ∧
      ∀ᶠ y in GmL (O.p v) (O.p (O.σ v)) m, y ∉ P) := by
  constructor
  · intro h
    have h1 := hl v m
    simp only [turn_p, turn_σ, h, ite_true] at h1
    exact h1 hm
  · intro h
    have h1 := hl (O.σ v) m
    simp only [turn_p, turn_σ, hs, h, Bool.false_eq_true, ite_false, Equiv.symm_apply_apply] at h1
    exact h1 (by rwa [openSegment_symm])

end

section
variable {V : Type*} [Fintype V] [DecidableEq V] (O : Loops V)

/-- the number of edges below a point, counted with the given directions -/
theorem wind_turn (s : V → Bool) (hs : ∀ v, s (O.σ v) = s v) (x : Pt) :
    wind O.p (ind ((O.turn s hs).W Finset.univ)) x =
      ((∑ v, (if s v then 1 else -1) * cr (O.p v) (O.p (O.σ v)) x : ℤ) : ℚ) := by
  have h1 : wind O.p (ind ((O.turn s hs).W Finset.univ)) x =
      ((∑ v, cr (O.p v) (O.p ((O.turn s hs).σ v)) x : ℤ) : ℚ) := by
    rw [wind_ind, Loops.W, Finset.sum_image fun a _ b _ e => (Prod.ext_iff.1 e).1, Int.cast_sum]
  rw [h1]
  congr 1
  have h2 : ∀ v, cr (O.p v) (O.p ((O.turn s hs).σ v)) x =
      (if s v then cr (O.p v) (O.p (O.σ v)) x else 0) +
        if s v then 0 else cr (O.p v) (O.p (O.σ.symm v)) x := by
    intro v; rw [turn_σ]; cases s v <;> simp
  have h3 : (∑ v, if s v then 0 else cr (O.p v) (O.p (O.σ.symm v)) x) =
      ∑ v, if s v then 0 else - cr (O.p v) (O.p (O.σ v)) x := by
    rw [← Equiv.sum_comp O.σ]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hs, Equiv.symm_apply_apply, cr_swap (O.p v) (O.p (O.σ v)) x]
  simp only [h2, Finset.sum_add_distrib]
  rw [h3, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  cases s v <;> simp

/-- modulo 2 every edge below the point counts 1, in both directions -/
theorem sum_mod_two (s : V → Bool) {x : Pt} {q : V → Prop} [DecidablePred q]
    (h : ∀ v, cr (O.p v) (O.p (O.σ v)) x ≠ 0 ↔ q v) :
    ((∑ v, (if s v then 1 else -1) * cr (O.p v) (O.p (O.σ v)) x : ℤ) : ZMod 2) =
      ((Finset.univ.filter q).card : ZMod 2) := by
  rw [Finset.card_filter, Int.cast_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases h2 : q v
  · have h3 := (h v).2 h2
    rw [ite_eq_left h2]
    rcases cr_val (O.p v) (O.p (O.σ v)) x with h1 | h1 | h1
    · exact (h3 h1).elim
    · rw [h1]; cases s v <;> decide
    · rw [h1]; cases s v <;> decide
  · have h3 : cr (O.p v) (O.p (O.σ v)) x = 0 := by by_contra h4; exact h2 ((h v).1 h4)
    rw [h3, ite_eq_right h2]; simp

open Classical in
/-- **On which side of the edge `e` is the region?**  An odd number of edges lies below the points just above
`e` exactly if the region is there; so this number says whether the polygon of `e` has to be reversed. -/
theorem side_iff {P : Set Pt} {s : V → Bool} {hs : ∀ v, s (O.σ v) = s v}
    (hl : (O.turn s hs).LeftOf P)
    (hw : ∀ᶠ x in Al, (x ∈ P → wind O.p (ind ((O.turn s hs).W Finset.univ)) x = 1) ∧
      (x ∉ P → wind O.p (ind ((O.turn s hs).W Finset.univ)) x = 0))
    {e : V} (he : (O.p e).1 ≠ (O.p (O.σ e)).1) :
    ((Finset.univ.filter (O.Und e)).card % 2 = 1 ↔ (O.p e).1 < (O.p (O.σ e)).1) ↔ s e = true := by
  obtain ⟨m, hm, hx⟩ := O.below he
  have hab := O.lf_lt he
  have n1 : (GmL (O.p (O.lf e)) (O.p (O.rg e)) m).NeBot := gmL_neBot
    (fun h => hab.ne (congrArg Prod.fst h)) (ccw_seg (openSegment_subset_segment _ _ _ hm)).ge
  have hm' := hm
  rw [O.open_lf] at hm'
  obtain ⟨g1, g2⟩ := LeftOf.given hl e hm'
  -- the region is above `e` if `e` runs to the right and is not reversed, or to the left and is reversed
  have hP : ∀ᶠ y in GmL (O.p (O.lf e)) (O.p (O.rg e)) m,
      (y ∈ P ↔ ((O.p e).1 < (O.p (O.σ e)).1 ↔ s e = true)) := by
    by_cases hD : (O.p e).1 < (O.p (O.σ e)).1
    · rw [show O.lf e = e from ite_eq_left hD, show O.rg e = O.σ e from ite_eq_left hD]
      cases h : s e
      · exact (g2 h).2.mono fun y hy => by simp [hy, hD]
      · exact (g1 h).1.mono fun y hy => by simp [hy, hD]
    · rw [show O.lf e = O.σ e from ite_eq_right hD, show O.rg e = e from ite_eq_right hD]
      cases h : s e
      · exact (g2 h).1.mono fun y hy => by simp [hy, hD]
      · exact (g1 h).2.mono fun y hy => by simp [hy, hD]
  obtain ⟨x, hx, hP, hw⟩ := (hx.and (hP.and (hw.filter_mono inf_le_right))).exists
  have h2 := O.sum_mod_two s hx
  have h3 := O.wind_turn s hs x
  have h4 : (Finset.univ.filter (O.Und e)).card % 2 = 1 ↔ x ∈ P := by
    by_cases hxP : x ∈ P
    · rw [hw.1 hxP] at h3
      have h5 : (∑ v, (if s v then 1 else -1) * cr (O.p v) (O.p (O.σ v)) x : ℤ) = 1 := by
        exact_mod_cast h3.symm
      rw [h5, Int.cast_one] at h2
      refine iff_of_true ?_ hxP
      have h6 : ((1 : ℕ) : ZMod 2) = ((Finset.univ.filter (O.Und e)).card : ZMod 2) := by
        rw [Nat.cast_one]; exact h2
      exact ((ZMod.natCast_eq_natCast_iff' _ _ _).1 h6).symm
    · rw [hw.2 hxP] at h3
      have h5 : (∑ v, (if s v then 1 else -1) * cr (O.p v) (O.p (O.σ v)) x : ℤ) = 0 := by
        exact_mod_cast h3.symm
      rw [h5, Int.cast_zero] at h2
      refine iff_of_false ?_ hxP
      have h6 : ((0 : ℕ) : ZMod 2) = ((Finset.univ.filter (O.Und e)).card : ZMod 2) := by
        rw [Nat.cast_zero]; exact h2
      have h7 := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h6
      omega
  rw [h4, hP]
  tauto

end

end Loops

end Corners
