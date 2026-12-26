module

public import Algorithm.Machine

/-!
# More checks of the words of `Algorithm/Machine.lean`

Not needed for the theorem.  A larger bound for the numbers does no harm (`Run.mono`); no number above
the bound ever appears (`Run.bounded`, `start_le`); corner `j` of polygon `i` has the number
`N₀ + … + Nᵢ₋₁ + j` (`corners_get`); `turn` has the meaning that is claimed (`toLeft_iff`); the statement
contains the theorem that such guards exist (`main_of_polynomial`).
-/

@[expose] public section

namespace Algorithm

theorem Run.mono {K : List (ℝ × ℝ)} {W W' : ℕ} (hW : W ≤ W') {p : Prog} {s s' : State} {t : ℕ}
    (h : Run K W p s s' t) : Run K W' p s s' t := by
  induction h with
  | const h => exact .const (h.trans hW)
  | add h => exact .add (h.trans hW)
  | sub => exact .sub
  | load => exact .load
  | store => exact .store
  | lessX_yes a b c d => exact .lessX_yes a b c (d.trans hW)
  | lessX_no a b c => exact .lessX_no a b c
  | lessY_yes a b c d => exact .lessY_yes a b c (d.trans hW)
  | lessY_no a b c => exact .lessY_no a b c
  | turn_yes a b c d e f => exact .turn_yes a b c d e (f.trans hW)
  | turn_no a b c d e => exact .turn_no a b c d e
  | seq _ _ a b => exact .seq a b
  | if_yes h _ a => exact .if_yes h a
  | if_no h _ a => exact .if_no h a
  | while_stop h => exact .while_stop h
  | while_go h _ _ a b => exact .while_go h a b

/-- Every run takes at least one step. -/
theorem Run.one_le {K : List (ℝ × ℝ)} {W : ℕ} {p : Prog} {s s' : State} {t : ℕ}
    (h : Run K W p s s' t) : 1 ≤ t := by
  induction h <;> omega

theorem State.bounded_setR {s : State} {W a v : ℕ} (hv : v ≤ W)
    (h : (∀ a, s.r a ≤ W) ∧ ∀ k, s.m k ≤ W) :
    (∀ b, (s.setR a v).r b ≤ W) ∧ ∀ k, (s.setR a v).m k ≤ W := by
  refine ⟨fun b => ?_, h.2⟩
  by_cases e : b = a
  · subst e; simpa [State.setR] using hv
  · simpa [State.setR, Function.update_of_ne e] using h.1 b

/-- No number above `W` ever appears, if there is none at the start. -/
theorem Run.bounded {K : List (ℝ × ℝ)} {W : ℕ} {p : Prog} {s s' : State} {t : ℕ}
    (h : Run K W p s s' t) (h0 : (∀ a, s.r a ≤ W) ∧ ∀ k, s.m k ≤ W) :
    (∀ a, s'.r a ≤ W) ∧ ∀ k, s'.m k ≤ W := by
  induction h with
  | const h => exact State.bounded_setR h h0
  | add h => exact State.bounded_setR h h0
  | sub => exact State.bounded_setR ((Nat.sub_le _ _).trans (h0.1 _)) h0
  | load => exact State.bounded_setR (h0.2 _) h0
  | @store s a b =>
    refine ⟨h0.1, fun k => ?_⟩
    by_cases e : k = s.r a
    · subst e; simpa [State.setM] using h0.1 b
    · simpa [State.setM, Function.update_of_ne e] using h0.2 k
  | lessX_yes _ _ _ d => exact State.bounded_setR d h0
  | lessX_no _ _ _ => exact State.bounded_setR (Nat.zero_le _) h0
  | lessY_yes _ _ _ d => exact State.bounded_setR d h0
  | lessY_no _ _ _ => exact State.bounded_setR (Nat.zero_le _) h0
  | turn_yes _ _ _ _ _ d => exact State.bounded_setR d h0
  | turn_no _ _ _ _ _ => exact State.bounded_setR (Nat.zero_le _) h0
  | seq _ _ a b => exact b (a h0)
  | if_yes _ _ a => exact a h0
  | if_no _ _ a => exact a h0
  | while_stop _ => exact h0
  | while_go _ _ _ a b => exact b (a h0)

variable {h : ℕ} (C : Fin (h + 1) → Corners.Polygon)

/-- There are at least as many corners as polygons. -/
theorem polygons_le : h + 1 ≤ ∑ i, (C i).N := by
  calc h + 1 = ∑ _i : Fin (h + 1), 1 := by simp
    _ ≤ _ := Finset.sum_le_sum fun i _ => Nat.one_le_iff_ne_zero.2 (NeZero.ne (C i).N)

/-- The numbers of the input are at most `n`. -/
theorem start_le (k : ℕ) : (start C).m k ≤ ∑ i, (C i).N := by
  simp only [start]
  rcases k with _ | k
  · simpa using polygons_le C
  · rw [List.getD_cons_succ, List.getD_eq_getElem?_getD, List.getElem?_map]
    rcases e : (List.finRange (h + 1))[k]? with _ | i
    · simp
    · simpa using Finset.single_le_sum (f := fun i => (C i).N) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)

/-- Corner `j` of `C i` has the number `N₀ + … + Nᵢ₋₁ + j`. -/
theorem corners_get (i : Fin (h + 1)) {j : ℕ} (hj : j < (C i).N) :
    (corners C)[(∑ i' with i' < i, (C i').N) + j]? = some ((C i).corner j) := by
  have key : ∀ (l : List (Fin (h + 1))) (a : ℕ) (ha : a < l.length), l[a] = i →
      (l.flatMap fun i => (List.range (C i).N).map fun j : ℕ => (C i).corner j)[
        ((l.take a).map fun i => (C i).N).sum + j]? = some ((C i).corner j) := by
    intro l
    induction l with
    | nil => intro a ha; simp at ha
    | cons b l ih =>
      intro a ha e
      rcases a with _ | a
      · simp only [List.getElem_cons_zero] at e
        subst e
        rw [List.flatMap_cons, List.getElem?_append_left (by simpa using hj)]
        simp [hj]
      · have h1 := ih a (by simpa using ha) (by simpa using e)
        rw [List.flatMap_cons, List.getElem?_append_right (by simp; omega)]
        rw [← h1]
        congr 1
        simp
        omega
  have h1 := key (List.finRange (h + 1)) i.1 (by simp [i.2]) (by simp)
  rw [corners, ← h1]
  congr 2
  rw [← List.sum_toFinset _ ((List.nodup_finRange _).sublist (List.take_sublist _ _))]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset, List.mem_take_iff_getElem,
    List.getElem_finRange]
  constructor
  · intro hx; exact ⟨x.1, by simpa using hx, by simp⟩
  · rintro ⟨a, ha, rfl⟩
    simp only [List.length_finRange, lt_inf_iff] at ha
    simpa [Fin.lt_def] using ha.1

/-! ## The question `turn` -/

/-- What `turn` means: if `p ≠ q`, the direction from `u` to `v` lies to the left of the direction from `p`
to `q` exactly if it is a combination of this direction and of the direction 90 degrees to the left of it,
with a positive amount of the latter. -/
theorem toLeft_iff {p q u v : ℝ × ℝ} (h : p ≠ q) : ToLeft p q u v ↔ ∃ a b : ℝ, 0 < b ∧
    v.1 - u.1 = a * (q.1 - p.1) - b * (q.2 - p.2) ∧ v.2 - u.2 = a * (q.2 - p.2) + b * (q.1 - p.1) := by
  have h0 : 0 < (q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2 := by
    rcases eq_or_ne p.1 q.1 with h1 | h1
    · have h2 : q.2 - p.2 ≠ 0 := fun e => h (Prod.ext h1 (by linarith))
      positivity
    · have h2 : q.1 - p.1 ≠ 0 := fun e => h1 (by linarith)
      positivity
  unfold ToLeft
  constructor
  · intro h1
    refine ⟨((q.1 - p.1) * (v.1 - u.1) + (q.2 - p.2) * (v.2 - u.2)) /
      ((q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2), ((q.1 - p.1) * (v.2 - u.2) - (q.2 - p.2) * (v.1 - u.1)) /
      ((q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2), div_pos h1 h0, ?_, ?_⟩ <;> field_simp <;> ring
  · rintro ⟨a, b, hb, h1, h2⟩
    rw [h1, h2]
    have := mul_pos hb h0
    linarith

/-- The answer to `turn` is no if one of the two directions is not a direction. -/
theorem not_toLeft_same (p u v : ℝ × ℝ) : ¬ ToLeft p p u v ∧ ¬ ToLeft u v p p := by
  simp [ToLeft]

/-- At most one of two directions lies to the left of the other. -/
theorem ToLeft.asymm {p q u v : ℝ × ℝ} (h : ToLeft p q u v) : ¬ ToLeft u v p q := by
  unfold ToLeft at *; linarith

/-- To reverse the second direction is the same as to exchange the two directions. -/
theorem toLeft_swap {p q u v : ℝ × ℝ} : ToLeft p q v u ↔ ToLeft u v p q := by
  unfold ToLeft; constructor <;> intro h <;> linarith

/-! ## The statement contains the theorem without the machine -/

/-- The main statement contains the theorem that the guards exist. -/
theorem main_of_polynomial (H : PolynomialStatement) : Corners.MainStatement := by
  classical
  obtain ⟨p, c, d, H⟩ := H
  intro h C P hP
  obtain ⟨s, t, -, -, h1, h2, h3⟩ := H h C P hP
  refine ⟨(Finset.range (s.m 0)).image fun k => (corners C).getD (s.m (k + 1)) (0, 0), ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hg
    have h4 : s.m (k + 1) < (corners C).length := by
      rw [length_corners]; exact h2 k (Finset.mem_range.1 hk)
    have h5 : (corners C).getD (s.m (k + 1)) (0, 0) ∈ corners C := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h4]; exact List.getElem_mem h4
    simp only [corners, List.mem_flatMap, List.mem_map] at h5
    obtain ⟨i, -, j, -, e⟩ := h5
    exact ⟨i, j, e.symm⟩
  · exact Finset.card_image_le.trans (by simpa using h1)
  · intro x hx
    obtain ⟨k, hk, g, hg, hs⟩ := h3 x hx
    refine ⟨g, Finset.mem_image.2 ⟨k, Finset.mem_range.2 hk, ?_⟩, hs⟩
    simp [List.getD_eq_getElem?_getD, hg]

end Algorithm
