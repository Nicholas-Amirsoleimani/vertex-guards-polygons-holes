module

public import Audit.OwnTheoremB

/-! # Tests of the definitions and of the theorem on examples

* `triangle_isRegion`, `flat_isRegion`, `ring_isRegion`, `island_isRegion`: a triangle, a square with an
  additional corner of 180 degrees, a square with a triangular hole, and the same with an island in the hole
  satisfy `Corners.IsRegion`. The sets are written out by inequalities.
* `curves_alone`: the polygons alone, without the inside, never do.
* `no_single_corner`, `ring_two_guards`: for the square with the triangular hole the theorem gives two guards,
  and one is not enough.

Only `ring_two_guards` and `triangle_one_guard` use the final theorem. -/

@[expose] public section

namespace Tests
open Own OwnB Set

/-! ## Tools: edges and crossings without the parameter `t` -/

theorem mem_iff {a b : ℝ × ℝ} (h : a ≠ b) (x : ℝ × ℝ) : x ∈ between a b ↔ D a b x = 0 ∧
    min a.1 b.1 ≤ x.1 ∧ x.1 ≤ max a.1 b.1 ∧ min a.2 b.2 ≤ x.2 ∧ x.2 ≤ max a.2 b.2 := by
  constructor
  · rintro ⟨t, t0, t1, rfl⟩
    have key : ∀ u v : ℝ, min u v ≤ (1 - t) * u + t * v ∧ (1 - t) * u + t * v ≤ max u v := by
      intro u v
      have h1 := min_le_left u v; have h2 := min_le_right u v
      have h3 := le_max_left u v; have h4 := le_max_right u v
      constructor <;> nlinarith
    exact ⟨by unfold D; ring, (key _ _).1, (key _ _).2, (key _ _).1, (key _ _).2⟩
  · rintro ⟨h0, h1, h2, h3, h4⟩
    rcases lt_trichotomy a.2 b.2 with k | k | k
    · rw [min_eq_left k.le] at h3; rw [max_eq_right k.le] at h4
      exact mem_of_D k h3 h4 h0
    · refine level_mem k ?_ h1 h2
      rw [← k, min_self] at h3; rw [← k, max_self] at h4; exact le_antisymm h4 h3
    · rw [min_eq_right k.le] at h3; rw [max_eq_left k.le] at h4
      rw [between_symm]
      exact mem_of_D k h3 h4 (by unfold D at *; linarith)

theorem crosses_iff (a b x : ℝ × ℝ) : Crosses a b x ↔
    (a.2 ≤ x.2 ∧ x.2 < b.2 ∧ 0 < D a b x) ∨ (b.2 ≤ x.2 ∧ x.2 < a.2 ∧ D a b x < 0) := by
  rcases lt_trichotomy a.2 b.2 with k | k | k
  · rw [crosses_up k]
    exact ⟨.inl, fun h => h.resolve_right fun h => by linarith [h.1, h.2.1]⟩
  · refine ⟨fun h => absurd h (not_crosses_level k x), ?_⟩
    rintro (h | h) <;> linarith [h.1, h.2.1]
  · rw [crosses_symm, crosses_up k]
    have : D b a x = - D a b x := by unfold D; ring
    rw [this, neg_pos]
    exact ⟨.inr, fun h => h.resolve_left fun h => by linarith [h.1, h.2.1]⟩

/-- two edges with a common corner `b` that is not flat meet only there -/
theorem corner {a b c x : ℝ × ℝ} (h : D a b c ≠ 0) (h1 : x ∈ between a b) (h2 : x ∈ between b c) : x = b := by
  obtain ⟨t, _, _, rfl⟩ := h1
  obtain ⟨s, _, _, e⟩ := h2
  have h3 : D a b ((1 - t) * a.1 + t * b.1, (1 - t) * a.2 + t * b.2) = 0 := by unfold D; ring
  have h4 : D a b ((1 - s) * b.1 + s * c.1, (1 - s) * b.2 + s * c.2) = s * D a b c := by unfold D; ring
  rw [← e, h3] at h4
  have : s = 0 := (mul_eq_zero.1 h4.symm).resolve_right h
  rw [e, this]; ext <;> simp

/-- a triangle with corners that do not lie on a line -/
def tri (a b c : ℝ × ℝ) (h : D a b c ≠ 0) : Poly 3 where
  v := ![a, b, c]
  three := le_rfl
  different := by
    have h1 : a ≠ b := by rintro rfl; exact h (by unfold D; ring)
    have h2 : b ≠ c := by rintro rfl; exact h (by unfold D; ring)
    have h3 : a ≠ c := by rintro rfl; exact h (by unfold D; ring)
    intro i j
    fin_cases i <;> fin_cases j <;> simp [h1, h2, h3, h1.symm, h2.symm, h3.symm]
  consecutive := by
    have h1 : D b c a ≠ 0 := by unfold D at *; intro e; exact h (by linarith)
    have h2 : D c a b ≠ 0 := by unfold D at *; intro e; exact h (by linarith)
    intro i x
    fin_cases i
    · exact corner h
    · exact corner h1
    · exact corner h2
  others := by
    intro i j h1 h2 h3
    exfalso; revert h1 h2 h3; revert i j; decide

theorem tri_on {a b c : ℝ × ℝ} (h : D a b c ≠ 0) (x : ℝ × ℝ) :
    (tri a b c h).On x ↔ x ∈ between a b ∨ x ∈ between b c ∨ x ∈ between c a := by
  unfold Poly.On
  rw [Fin.exists_fin_succ, Fin.exists_fin_two]; rfl

theorem tri_par {a b c : ℝ × ℝ} (h : D a b c ≠ 0) (x : ℝ × ℝ) :
    par (tri a b c h) x = OwnB.c a b x + OwnB.c b c x + OwnB.c c a x := by
  unfold par; rw [Fin.sum_univ_three]; rfl

/-! ## The polygons -/

/-- the triangle (0,0), (1,0), (0,1) -/
def T : Poly 3 := tri (0, 0) (1, 0) (0, 1) (by norm_num [D])

theorem T_inside (x : ℝ × ℝ) : Inside T x ↔ 0 < x.1 ∧ 0 < x.2 ∧ x.1 + x.2 < 1 := by
  rw [inside_iff, mem_ofPred_eq, T, tri_on, tri_par, mem_iff (by simp), mem_iff (by simp), mem_iff (by simp)]
  simp only [OwnB.c, crosses_iff, D]
  norm_num
  obtain ⟨x, y⟩ := x
  simp only
  split_ifs <;> grind

/-- the square with side 12 -/
def S : Poly 4 where
  v := ![(0, 0), (12, 0), (12, 12), (0, 12)]
  three := by norm_num
  different := by intro i j; fin_cases i <;> fin_cases j <;> simp
  consecutive := by
    intro i x
    fin_cases i
    · exact corner (a := (0, 0)) (b := (12, 0)) (c := (12, 12)) (by norm_num [D])
    · exact corner (a := (12, 0)) (b := (12, 12)) (c := (0, 12)) (by norm_num [D])
    · exact corner (a := (12, 12)) (b := (0, 12)) (c := (0, 0)) (by norm_num [D])
    · exact corner (a := (0, 12)) (b := (0, 0)) (c := (12, 0)) (by norm_num [D])
  others := by
    have h1 : ∀ x : ℝ × ℝ, x ∈ between ((0, 0) : ℝ × ℝ) (12, 0) → x ∉ between ((12, 12) : ℝ × ℝ) (0, 12) := by
      intro x; rw [mem_iff (by simp), mem_iff (by simp)]; norm_num; intros; linarith
    have h2 : ∀ x : ℝ × ℝ, x ∈ between ((12, 0) : ℝ × ℝ) (12, 12) → x ∉ between ((0, 12) : ℝ × ℝ) (0, 0) := by
      intro x; rw [mem_iff (by simp), mem_iff (by simp)]; norm_num; intros; linarith
    intro i j a b c x
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl a
      | exact absurd rfl b
      | exact absurd rfl c
      | exact h1 x
      | exact h2 x
      | exact fun k l => h1 x l k
      | exact fun k l => h2 x l k

theorem S_on (x : ℝ × ℝ) : S.On x ↔ x ∈ between (0, 0) (12, 0) ∨ x ∈ between (12, 0) (12, 12) ∨
    x ∈ between (12, 12) (0, 12) ∨ x ∈ between (0, 12) (0, 0) := by
  unfold Poly.On
  rw [Fin.exists_fin_succ, Fin.exists_fin_succ, Fin.exists_fin_two]; rfl

theorem S_par (x : ℝ × ℝ) : par S x = OwnB.c (0, 0) (12, 0) x + OwnB.c (12, 0) (12, 12) x +
    OwnB.c (12, 12) (0, 12) x + OwnB.c (0, 12) (0, 0) x := by
  unfold par; rw [Fin.sum_univ_four]; rfl

theorem S_inside (x : ℝ × ℝ) : Inside S x ↔ 0 < x.1 ∧ x.1 < 12 ∧ 0 < x.2 ∧ x.2 < 12 := by
  rw [inside_iff, mem_ofPred_eq, S_on, S_par, mem_iff (by simp), mem_iff (by simp), mem_iff (by simp),
    mem_iff (by simp)]
  simp only [OwnB.c, crosses_iff, D]
  norm_num
  obtain ⟨x, y⟩ := x
  simp only
  split_ifs <;> grind

theorem S_closed (x : ℝ × ℝ) : S.On x ∨ Inside S x ↔ 0 ≤ x.1 ∧ x.1 ≤ 12 ∧ 0 ≤ x.2 ∧ x.2 ≤ 12 := by
  rw [S_inside, S_on, mem_iff (by simp), mem_iff (by simp), mem_iff (by simp), mem_iff (by simp)]
  simp only [D]
  norm_num
  obtain ⟨x, y⟩ := x
  grind

/-- the hole: a triangle none of whose edges is horizontal or vertical -/
def H : Poly 3 := tri (3, 3) (9, 6) (6, 9) (by norm_num [D])

theorem H_on (x : ℝ × ℝ) : H.On x ↔ (x.1 - 2 * x.2 + 3 ≤ 0 ∧ x.1 + x.2 ≤ 15 ∧ 0 ≤ 2 * x.1 - x.2 - 3) ∧
    (x.1 - 2 * x.2 + 3 = 0 ∨ x.1 + x.2 = 15 ∨ 2 * x.1 - x.2 - 3 = 0) := by
  rw [H, tri_on, mem_iff (by simp), mem_iff (by simp), mem_iff (by simp)]
  simp only [D]
  norm_num
  obtain ⟨x, y⟩ := x
  grind

theorem H_inside (x : ℝ × ℝ) : Inside H x ↔ x.1 - 2 * x.2 + 3 < 0 ∧ x.1 + x.2 < 15 ∧ 0 < 2 * x.1 - x.2 - 3 := by
  rw [inside_iff, mem_ofPred_eq, H_on, H, tri_par]
  simp only [OwnB.c, crosses_iff, D]
  norm_num
  obtain ⟨x, y⟩ := x
  simp only
  split_ifs <;> grind

/-- the island: a smaller triangle inside the hole -/
def J : Poly 3 := tri (5, 5) (7, 6) (6, 7) (by norm_num [D])

theorem J_on (x : ℝ × ℝ) : J.On x ↔ (x.1 - 2 * x.2 + 5 ≤ 0 ∧ x.1 + x.2 ≤ 13 ∧ 0 ≤ 2 * x.1 - x.2 - 5) ∧
    (x.1 - 2 * x.2 + 5 = 0 ∨ x.1 + x.2 = 13 ∨ 2 * x.1 - x.2 - 5 = 0) := by
  rw [J, tri_on, mem_iff (by simp), mem_iff (by simp), mem_iff (by simp)]
  simp only [D]
  norm_num
  obtain ⟨x, y⟩ := x
  grind

theorem J_inside (x : ℝ × ℝ) : Inside J x ↔ x.1 - 2 * x.2 + 5 < 0 ∧ x.1 + x.2 < 13 ∧ 0 < 2 * x.1 - x.2 - 5 := by
  rw [inside_iff, mem_ofPred_eq, J_on, J, tri_par]
  simp only [OwnB.c, crosses_iff, D]
  norm_num
  obtain ⟨x, y⟩ := x
  simp only
  split_ifs <;> grind

/-- the square with side 2 and an additional corner of 180 degrees at (1, 0) -/
def F : Poly 5 where
  v := ![(0, 0), (1, 0), (2, 0), (2, 2), (0, 2)]
  three := by norm_num
  different := by intro i j; fin_cases i <;> fin_cases j <;> simp
  consecutive := by
    intro i x
    fin_cases i
    · change x ∈ between (0, 0) (1, 0) → x ∈ between (1, 0) (2, 0) → x = (1, 0)
      rw [mem_iff (by simp), mem_iff (by simp)]; norm_num [D]
      intros
      exact Prod.ext (by simp only; linarith) (by simp only; linarith)
    · exact corner (a := (1, 0)) (b := (2, 0)) (c := (2, 2)) (by norm_num [D])
    · exact corner (a := (2, 0)) (b := (2, 2)) (c := (0, 2)) (by norm_num [D])
    · exact corner (a := (2, 2)) (b := (0, 2)) (c := (0, 0)) (by norm_num [D])
    · exact corner (a := (0, 2)) (b := (0, 0)) (c := (1, 0)) (by norm_num [D])
  others := by
    have w : ∀ (a b c d : ℝ × ℝ), (∀ x, x ∈ between a b → x ∉ between c d) → ∀ x, x ∈ between c d → x ∉ between a b :=
      fun _ _ _ _ h x k l => h x l k
    have h1 : ∀ x : ℝ × ℝ, x ∈ between ((0, 0) : ℝ × ℝ) (1, 0) → x ∉ between ((2, 0) : ℝ × ℝ) (2, 2) := by
      intro x; rw [mem_iff (by simp), mem_iff (by simp)]; norm_num; intros; linarith
    have h2 : ∀ x : ℝ × ℝ, x ∈ between ((0, 0) : ℝ × ℝ) (1, 0) → x ∉ between ((2, 2) : ℝ × ℝ) (0, 2) := by
      intro x; rw [mem_iff (by simp), mem_iff (by simp)]; norm_num; intros; linarith
    have h3 : ∀ x : ℝ × ℝ, x ∈ between ((1, 0) : ℝ × ℝ) (2, 0) → x ∉ between ((2, 2) : ℝ × ℝ) (0, 2) := by
      intro x; rw [mem_iff (by simp), mem_iff (by simp)]; norm_num; intros; linarith
    have h4 : ∀ x : ℝ × ℝ, x ∈ between ((1, 0) : ℝ × ℝ) (2, 0) → x ∉ between ((0, 2) : ℝ × ℝ) (0, 0) := by
      intro x; rw [mem_iff (by simp), mem_iff (by simp)]; norm_num; intros; linarith
    have h5 : ∀ x : ℝ × ℝ, x ∈ between ((2, 0) : ℝ × ℝ) (2, 2) → x ∉ between ((0, 2) : ℝ × ℝ) (0, 0) := by
      intro x; rw [mem_iff (by simp), mem_iff (by simp)]; norm_num; intros; linarith
    intro i j a b c x
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl a
      | exact absurd rfl b
      | exact absurd rfl c
      | exact h1 x
      | exact h2 x
      | exact h3 x
      | exact h4 x
      | exact h5 x
      | exact w _ _ _ _ h1 x
      | exact w _ _ _ _ h2 x
      | exact w _ _ _ _ h3 x
      | exact w _ _ _ _ h4 x
      | exact w _ _ _ _ h5 x

theorem F_on (x : ℝ × ℝ) : F.On x ↔ (0 ≤ x.1 ∧ x.1 ≤ 2 ∧ 0 ≤ x.2 ∧ x.2 ≤ 2) ∧
    (x.1 = 0 ∨ x.1 = 2 ∨ x.2 = 0 ∨ x.2 = 2) := by
  have : F.On x ↔ x ∈ between (0, 0) (1, 0) ∨ x ∈ between (1, 0) (2, 0) ∨
      x ∈ between (2, 0) (2, 2) ∨ x ∈ between (2, 2) (0, 2) ∨ x ∈ between (0, 2) (0, 0) := by
    unfold Poly.On
    rw [Fin.exists_fin_succ, Fin.exists_fin_succ, Fin.exists_fin_succ, Fin.exists_fin_two]; rfl
  rw [this, mem_iff (by simp), mem_iff (by simp), mem_iff (by simp), mem_iff (by simp), mem_iff (by simp)]
  simp only [D]
  norm_num
  obtain ⟨x, y⟩ := x
  grind

theorem F_inside (x : ℝ × ℝ) : Inside F x ↔ 0 < x.1 ∧ x.1 < 2 ∧ 0 < x.2 ∧ x.2 < 2 := by
  have : par F x = OwnB.c (0, 0) (1, 0) x + OwnB.c (1, 0) (2, 0) x + OwnB.c (2, 0) (2, 2) x +
      OwnB.c (2, 2) (0, 2) x + OwnB.c (0, 2) (0, 0) x := by
    unfold par; rw [Fin.sum_univ_five]; rfl
  rw [inside_iff, mem_ofPred_eq, F_on, this]
  simp only [OwnB.c, crosses_iff, D]
  norm_num
  obtain ⟨x, y⟩ := x
  simp only
  split_ifs <;> grind

/-! ## The regions -/

/-- for each `Poly` a `Corners.Polygon` with the same number of corners, the same corners, and the same curve;
it exists by `Poly.toPkg` -/
noncomputable def pkg {n : ℕ} (p : Poly n) : Corners.Polygon := Classical.choose p.toPkg

theorem pkg_N {n : ℕ} (p : Poly n) : (pkg p).N = n := (Classical.choose_spec p.toPkg).1
theorem pkg_corner {n : ℕ} (p : Poly n) (j : ZMod (pkg p).N) : ∃ i, (pkg p).corner j = p.v i :=
  (Classical.choose_spec p.toPkg).2.1 j
theorem pkg_carrier {n : ℕ} (p : Poly n) : (pkg p).carrier = {x | p.On x} :=
  (Classical.choose_spec p.toPkg).2.2.2

/-- a polygon without holes as a `Room` -/
def solid {n : ℕ} (p : Poly n) : Room n 0 (fun k => k.elim0) where
  outer := p
  hole k := k.elim0
  hole_inside k := k.elim0
  holes_apart k := k.elim0

/-- every polygon together with its inside is a region with `h = 0` -/
theorem solid_isRegion {n : ℕ} (p : Poly n) :
    Corners.IsRegion (h := 0) (fun _ => pkg p) {x | p.On x ∨ Inside p x} := by
  have := (solid p).isRegion (fun _ => pkg p) (pkg_carrier p) fun k => k.elim0
  convert this using 1
  ext x
  exact ⟨fun h => ⟨h, fun k => k.elim0⟩, fun h => h.1⟩

/-- **A triangle**: `n = 3`, `h = 0` -/
theorem triangle_isRegion : (pkg T).N = 3 ∧
    Corners.IsRegion (h := 0) (fun _ => pkg T) {x | 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.1 + x.2 ≤ 1} := by
  refine ⟨pkg_N T, ?_⟩
  convert solid_isRegion T using 1
  ext ⟨x, y⟩
  rw [mem_ofPred_eq, mem_ofPred_eq, T_inside, T, tri_on, mem_iff (by simp), mem_iff (by simp), mem_iff (by simp)]
  simp only [D]
  norm_num
  grind

/-- **A corner of 180 degrees** is allowed and counts: the square with side 2 and an additional corner,
`n = 5`, `h = 0` -/
theorem flat_isRegion : (pkg F).N = 5 ∧
    Corners.IsRegion (h := 0) (fun _ => pkg F) {x | 0 ≤ x.1 ∧ x.1 ≤ 2 ∧ 0 ≤ x.2 ∧ x.2 ≤ 2} := by
  refine ⟨pkg_N F, ?_⟩
  convert solid_isRegion F using 1
  ext ⟨x, y⟩
  rw [mem_ofPred_eq, mem_ofPred_eq, F_inside, F_on]
  grind

/-- the square with the triangular hole as a `Room` -/
def SH : Room 4 1 (fun _ => 3) where
  outer := S
  hole _ := H
  hole_inside := by
    rintro _ ⟨x, y⟩ h
    rw [H_on] at h; rw [S_inside]
    simp only at *
    grind
  holes_apart := fun k l h => absurd (Subsingleton.elim k l) h

/-- the region of `SH`, written out by inequalities -/
def R : Set (ℝ × ℝ) := {x | (0 ≤ x.1 ∧ x.1 ≤ 12 ∧ 0 ≤ x.2 ∧ x.2 ≤ 12) ∧
  ¬ (x.1 - 2 * x.2 + 3 < 0 ∧ x.1 + x.2 < 15 ∧ 0 < 2 * x.1 - x.2 - 3)}

theorem SH_floor : SH.floor = R := by
  ext x
  have h1 := S_closed x
  have h2 := H_inside x
  exact ⟨fun h => ⟨h1.1 h.1, fun k => h.2 0 (h2.2 k)⟩, fun h => ⟨h1.2 h.1, fun _ k => h.2 (h2.1 k)⟩⟩

/-- **A square with a triangular hole**; no edge of the hole is horizontal or vertical: `n = 4 + 3`,
`h = 1` -/
theorem ring_isRegion : (pkg S).N = 4 ∧ (pkg H).N = 3 ∧ Corners.IsRegion (h := 1) ![pkg S, pkg H] R := by
  refine ⟨pkg_N S, pkg_N H, ?_⟩
  rw [← SH_floor]
  exact SH.isRegion _ (pkg_carrier S) fun k => by
    obtain rfl : k = 0 := Subsingleton.elim _ _
    exact pkg_carrier H

/-- the union of two regions that do not meet is a region, for every family `E` of pairwise disjoint polygons
whose curves are together the curves of the two regions -/
theorem union_isRegion {h h' k : ℕ} {C : Fin (h + 1) → Corners.Polygon} {C' : Fin (h' + 1) → Corners.Polygon}
    {E : Fin (k + 1) → Corners.Polygon} {P P' : Set (ℝ × ℝ)} (H : Corners.IsRegion C P) (H' : Corners.IsRegion C' P')
    (hP : Disjoint P P') (hE : ∀ i j, i ≠ j → Disjoint (E i).carrier (E j).carrier)
    (hU : (⋃ i, (E i).carrier) = (⋃ i, (C i).carrier) ∪ ⋃ i, (C' i).carrier) : Corners.IsRegion E (P ∪ P') := by
  have c := H.compact.isClosed
  have c' := H'.compact.isClosed
  have i1 : interior (P ∪ P') = interior P ∪ interior P' := by
    refine Set.Subset.antisymm ?_ (union_subset (interior_mono subset_union_left) (interior_mono subset_union_right))
    intro x hx
    rcases interior_subset hx with h | h
    · left
      have h1 : x ∈ interior (P ∪ P') ∩ P'ᶜ := ⟨hx, Set.disjoint_left.1 hP h⟩
      have h2 : interior (P ∪ P') ∩ P'ᶜ ⊆ P := fun y hy => (interior_subset hy.1).resolve_right hy.2
      exact interior_maximal h2 (isOpen_interior.inter c'.isOpen_compl) h1
    · right
      have h1 : x ∈ interior (P ∪ P') ∩ Pᶜ := ⟨hx, Set.disjoint_right.1 hP h⟩
      have h2 : interior (P ∪ P') ∩ Pᶜ ⊆ P' := fun y hy => (interior_subset hy.1).resolve_left hy.2
      exact interior_maximal h2 (isOpen_interior.inter c.isOpen_compl) h1
  refine ⟨hE, H.compact.union H'.compact, ?_, ?_⟩
  · rw [i1, closure_union, H.regular, H'.regular]
  · rw [hU, ← H.boundary, ← H'.boundary, (c.union c').frontier_eq, i1, c.frontier_eq, c'.frontier_eq]
    ext x
    have h1 : x ∈ P → x ∉ interior P' := fun h k => Set.disjoint_left.1 hP h (interior_subset k)
    have h2 : x ∈ P' → x ∉ interior P := fun h k => Set.disjoint_left.1 hP (interior_subset k) h
    simp only [mem_sdiff, mem_union]
    tauto

/-- the island -/
def I : Set (ℝ × ℝ) := {x | x.1 - 2 * x.2 + 5 ≤ 0 ∧ x.1 + x.2 ≤ 13 ∧ 0 ≤ 2 * x.1 - x.2 - 5}

/-- **An island in the hole**: square, hole, and island are three polygons, `n = 4 + 3 + 3`, and `h = 2` is
the number of polygons minus one, although there is only one hole. The region consists of two disjoint parts,
`R` and the island `I`. -/
theorem island_isRegion : Corners.IsRegion (h := 2) ![pkg S, pkg H, pkg J] (R ∪ I) ∧ Disjoint R I ∧ I.Nonempty := by
  have hd : Disjoint R I := by
    rw [Set.disjoint_left]
    rintro ⟨x, y⟩ h1 h2
    obtain ⟨a, b, c⟩ := h2
    exact h1.2 ⟨by simp only at *; linarith, by simp only at *; linarith, by simp only at *; linarith⟩
  have hI : Corners.IsRegion (h := 0) (fun _ => pkg J) I := by
    convert solid_isRegion J using 1
    ext ⟨x, y⟩
    change (x - 2 * y + 5 ≤ 0 ∧ x + y ≤ 13 ∧ 0 ≤ 2 * x - y - 5) ↔ (J.On (x, y) ∨ Inside J (x, y))
    rw [J_inside, J_on]
    grind
  have a01 : Disjoint (pkg S).carrier (pkg H).carrier := ring_isRegion.2.2.disjoint 0 1 (by decide)
  have sR : ∀ i, (![pkg S, pkg H] i).carrier ⊆ R := fun i => by
    have h1 := ring_isRegion.2.2
    refine (subset_iUnion (fun i => (![pkg S, pkg H] i).carrier) i).trans ?_
    rw [← h1.boundary]; exact h1.compact.isClosed.frontier_subset
  have sI : (pkg J).carrier ⊆ I := by
    refine (subset_iUnion (fun _ : Fin 1 => (pkg J).carrier) 0).trans ?_
    have := hI.boundary
    rw [← this]; exact hI.compact.isClosed.frontier_subset
  have a02 : Disjoint (pkg S).carrier (pkg J).carrier := hd.mono (sR 0) sI
  have a12 : Disjoint (pkg H).carrier (pkg J).carrier := hd.mono (sR 1) sI
  refine ⟨union_isRegion ring_isRegion.2.2 hI hd ?_ ?_, hd, (6, 6), by norm_num [I]⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | exact a01
      | exact a02
      | exact a12
      | exact a01.symm
      | exact a02.symm
      | exact a12.symm
  · ext x
    simp only [mem_union, mem_iUnion]
    rw [Fin.exists_fin_succ, Fin.exists_fin_two, Fin.exists_fin_two, Fin.exists_fin_one]
    exact or_assoc.symm

/-- **The curves alone are not a region**, for any polygons -/
theorem curves_alone {h : ℕ} (C : Fin (h + 1) → Corners.Polygon) : ¬ Corners.IsRegion C (⋃ i, (C i).carrier) := by
  intro H
  have h1 : interior (⋃ i, (C i).carrier) = ∅ := by
    have h2 := disjoint_interior_frontier (s := ⋃ i, (C i).carrier)
    rw [H.boundary] at h2
    exact disjoint_self.1 (h2.mono_right interior_subset)
  have h2 := H.regular
  rw [h1, closure_empty] at h2
  have h3 : (C 0).corner 0 ∈ ⋃ i, (C i).carrier :=
    mem_iUnion.2 ⟨0, mem_iUnion.2 ⟨0, left_mem_segment _ _ _⟩⟩
  rw [← h2] at h3; exact h3

/-- a segment through the point (6, 6) of the hole does not lie in `R` -/
theorem blocked {g x : ℝ × ℝ} (h : ((6, 6) : ℝ × ℝ) ∈ between g x) : ¬ segment ℝ g x ⊆ R := by
  intro hs
  rw [← between_eq] at hs
  exact (hs h).2 (by norm_num)

/-- **No single corner sees all of the square with the triangular hole.** -/
theorem no_single_corner : ¬ ∃ g, (∃ i j, g = (![pkg S, pkg H] i).corner j) ∧ ∀ x ∈ R, segment ℝ g x ⊆ R := by
  rintro ⟨g, ⟨i, j, rfl⟩, K⟩
  have o : ∀ j : Fin 4, ¬ ∀ x ∈ R, segment ℝ (S.v j) x ⊆ R := by
    intro j K
    fin_cases j
    · exact blocked (g := (0, 0)) (x := (12, 12)) ⟨1 / 2, by norm_num⟩ (K _ (by norm_num [R]))
    · exact blocked (g := (12, 0)) (x := (0, 12)) ⟨1 / 2, by norm_num⟩ (K _ (by norm_num [R]))
    · exact blocked (g := (12, 12)) (x := (0, 0)) ⟨1 / 2, by norm_num⟩ (K _ (by norm_num [R]))
    · exact blocked (g := (0, 12)) (x := (12, 0)) ⟨1 / 2, by norm_num⟩ (K _ (by norm_num [R]))
  have q : ∀ j : Fin 3, ¬ ∀ x ∈ R, segment ℝ (H.v j) x ⊆ R := by
    intro j K
    fin_cases j
    · exact blocked (g := (3, 3)) (x := (12, 12)) ⟨1 / 3, by norm_num⟩ (K _ (by norm_num [R]))
    · exact blocked (g := (9, 6)) (x := (0, 6)) ⟨1 / 3, by norm_num⟩ (K _ (by norm_num [R]))
    · exact blocked (g := (6, 9)) (x := (6, 0)) ⟨1 / 3, by norm_num⟩ (K _ (by norm_num [R]))
  revert j
  refine Fin.cases ?_ (fun k => ?_) i
  · intro j K
    obtain ⟨i, hi⟩ := pkg_corner S j
    exact o i (hi ▸ K)
  · obtain rfl : k = 0 := Subsingleton.elim _ _
    intro j K
    obtain ⟨i, hi⟩ := pkg_corner H j
    exact q i (hi ▸ K)

/-- for the square with the triangular hole the theorem gives at most `(7 + 1) / 3 = 2` guards, and by
`no_single_corner` one is not enough: here the bound is attained -/
theorem ring_two_guards : ∃ G : Finset (ℝ × ℝ), (∀ g ∈ G, ∃ i j, g = (![pkg S, pkg H] i).corner j) ∧ G.card = 2 ∧
    ∀ x ∈ R, ∃ g ∈ G, segment ℝ g x ⊆ R := by
  obtain ⟨G, h1, h2, h3⟩ := Corners.art_gallery_corner_guards 1 _ _ ring_isRegion.2.2
  have h4 : G.card ≤ 2 := by
    refine h2.trans_eq ?_
    rw [Fin.sum_univ_two]
    change ((pkg S).N + (pkg H).N + 1) / 3 = 2
    rw [pkg_N, pkg_N]
  refine ⟨G, h1, ?_, h3⟩
  by_contra h5
  have h6 : G.card ≤ 1 := by omega
  have h0 : ((0, 0) : ℝ × ℝ) ∈ R := by norm_num [R]
  obtain ⟨g, hg, _⟩ := h3 _ h0
  refine no_single_corner ⟨g, h1 g hg, fun x hx => ?_⟩
  obtain ⟨g', hg', h7⟩ := h3 x hx
  rwa [Finset.card_le_one.1 h6 g' hg' g hg] at h7

/-- for the triangle the theorem gives at most one guard -/
theorem triangle_one_guard : ∃ G : Finset (ℝ × ℝ), G.card ≤ 1 ∧
    ∀ x ∈ {x : ℝ × ℝ | 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.1 + x.2 ≤ 1}, ∃ g ∈ G,
      segment ℝ g x ⊆ {x : ℝ × ℝ | 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.1 + x.2 ≤ 1} := by
  obtain ⟨G, _, h2, h3⟩ := Corners.art_gallery_corner_guards 0 _ _ triangle_isRegion.2
  exact ⟨G, by simpa [pkg_N] using h2, h3⟩

end Tests
